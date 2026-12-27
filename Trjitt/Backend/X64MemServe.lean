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

theorem relAt_aim3 (l s tl : UInt32) (is : List Item) (o : Nat) :
    relAt (is.map (aimItem3 l s tl)) o = (relAt is o).map fun p => (p.1, aim3 l s tl p.2) := by
  induction is generalizing o with
  | nil => rfl
  | cons i is ih =>
    cases i with
    | ins b =>
      simp only [List.map_cons, aimItem3, relAt, ih]
      split <;> rfl
    | rel p x =>
      simp only [List.map_cons, aimItem3, relAt, ih]
      split
      · rfl
      · split <;> rfl

theorem itemsLen_aim3 (l s tl : UInt32) (is : List Item) :
    itemsLen (is.map (aimItem3 l s tl)) = itemsLen is := by
  unfold itemsLen
  rw [List.map_map]
  congr 2
  funext i
  cases i <;> rfl

theorem memItems_len (l s tl : UInt32) : itemsLen (memItems l s tl) = 1643 := by
  rw [← memItems_aim, itemsLen_aim3]
  decide +kernel

theorem gateItems_len : itemsLen (gateItems 1643) = 19 := by decide +kernel

theorem frontItems_len (l s tl : UInt32) : itemsLen (frontItems l s tl) = 1662 := by
  unfold frontItems
  rw [show itemsLen (gateItems 1643 ++ memItems l s tl) =
      itemsLen (gateItems 1643) + itemsLen (memItems l s tl) by simp [itemsLen],
    gateItems_len, memItems_len]

/-- What a syscall site calls: the gate, the routine and the trampoline from offset `F` on,
    the two region resolvers, and the `translateLoad` helper for lazy-read upgrades. -/
structure FrontAt (arch : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver arch.profile env sys) (cfg : AgaveConfig)
    (img : ByteArray) (off : UInt32 → Nat) (F bias : Nat)
    (refresh epi l s tl : UInt32) : Prop where
  items   : ItemsAt img off F (frontItems l s tl)
  tramp   : TrampAt img off (F + 1662) bias refresh epi
  inside  : ∀ w, off (if w = true then s else l) < img.size
  answers : ∀ w, ResolvesAt arch.profile ver env img (off (if w = true then s else l)) w
  tlIn    : off tl < img.size
  loads   : X64OpSimSlow.LoadsAt arch H cfg img (off tl)

/-- What stands around the label `T` a system call goes to: behind it a look at the meter, and 9 bytes in front of it the way out for a
    guest that cannot pay, which drops the return address first. -/
structure LookAt (img : ByteArray) (off : UInt32 → Nat) (T : Nat) (ooc : UInt32) : Prop where
  test : ItemsAt img off T [.ins (test64rr x64Cu x64Cu), .ins (jccRel8 .s (Int8.ofInt (-((14 : Nat) : Int))))]
  room : 9 ≤ T
  out  : ItemsAt img off (T - 9) [.ins (alu64ri32 .add rsp 8), .rel [0xE9#8] ooc]

section

variable {arch : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
  {H : HostCallContract ver arch.profile env sys} {cfg : AgaveConfig}
  {img : ByteArray} {off : UInt32 → Nat} {F bias : Nat}
  {refresh epi l s tl : UInt32}

theorem FrontAt.lt (h : FrontAt arch H cfg img off F bias refresh epi l s tl) :
    F + 1662 < img.size := by
  have := h.tramp.entry.1.1
  have hp : 0 < (Trjitt.Emit.X64Encoder.push64 rcx).length := by decide
  rw [List.length_map] at this
  omega

theorem FrontAt.lazyPlaced (h : FrontAt arch H cfg img off F bias refresh epi l s tl)
    {s0 : State} (hfit : img.size ≤ env.code.len) (hreach : env.code.len < 2 ^ 31)
    (hload : CodeBuf.LoadedX64 arch.profile.feat s0 env.code.base img) :
    LazyPlaced arch H cfg img (F + 19) (fun w => off (if w = true then s else l)) (off tl) s0 := by
  have hi := (itemsAt_append.mp h.items).2
  rw [gateItems_len] at hi
  have hl := h.lt
  refine ⟨⟨hfit, hreach, hload,
      fun {o bs} ho => insAt_sound hi (by rw [memItems_blank]; exact ho),
      h.inside, by omega, h.answers, ?_⟩,
    h.tlIn, h.loads, ?_⟩
  · intro o w ho
    have key : relAt (memItems l s tl) o = some ([0xE8#8], if w = true then s else l) := by
      rw [← memItems_aim, relAt_aim3]
      have k : ∀ p ∈ [(1129, true), (1162, false), (1195, false), (1228, false), (1261, true),
            (1407, true), (1616, false)],
          relAt (memItems 0 1 2) p.1 = some ([0xE8#8], if p.2 = true then 1 else 0) := by
        decide +kernel
      have k' : relAt (memItems 0 1 2) o = some ([0xE8#8], if w = true then 1 else 0) :=
        k (o, w) ho
      rw [k']
      cases w <;> rfl
    exact relAt_sound hi key
  · intro o ho
    have key : relAt (memItems l s tl) o = some ([0xE8#8], tl) := by
      rw [← memItems_aim, relAt_aim3]
      have k : ∀ p ∈ [1316, 1446, 1511],
          relAt (memItems 0 1 2) p = some ([0xE8#8], 2) := by
        decide +kernel
      rw [k o ho]
      rfl
    exact relAt_sound hi key

end

/-! ## The gate -/

section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {off : UInt32 → Nat}

open Trjitt.Backend.BitVecBridges

private theorem decode_cmpMemLeave (feat : Features) (fetch : Nat → Option Byte)
    (hf : FetchMatches fetch cmpMemLeave) :
    Decode.decode feat fetch =
      .ok ⟨.cmp, 64,
           [.mem ⟨none, some 2, none, 1, 0xC0, false, false, 64⟩,
            .imm 64 (Decode.sext 8 64 0xFE)],
           8, none, false, none, false, 0⟩ := by
  change FetchMatches fetch [0x48#8, 0x83#8, 0xBA#8, 0xC0#8, 0#8, 0#8, 0#8, 0xFE#8] at hf
  have hb0 := hf 0 (by decide)
  have hb1 := hf 1 (by decide)
  have hb2 := hf 2 (by decide)
  have hb3 := hf 3 (by decide)
  have hb4 := hf 4 (by decide)
  have hb5 := hf 5 (by decide)
  have hb6 := hf 6 (by decide)
  have hb7 := hf 7 (by decide)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (by decide) (by decide)
  have hle := readLE4_u32 fetch 3 (by omega) 0xC0 hb3 hb4 hb5 hb6
  trjitt_x86_decode
  all_goals rfl

variable {pk : BitVec 32} {df : Bool} {s : State} {e : Addr} {k : Nat}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

/-- Compare the host permission word in place, preserving the context pointer. -/
theorem step_cmpMemLeave (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩)
    (sp : HostSpan) (hc : BytesAt prof.feat s (Addr.add e k) cmpMemLeave)
    (hperm : X86SpanPerm prof.feat s sp .read) (hin : 0xC0 + 8 ≤ sp.len)
    (hea : g.get rdx = sp.base) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + 8), g, mem, vec,
        decide ((rd64 mem (Addr.add sp.base 0xC0)).toNat < memLeaveWord.toNat),
        rd64 mem (Addr.add sp.base 0xC0) == memLeaveWord⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_cmpMemLeave prof.feat f) ?_
  dsimp only [exec, Sem.cmp, alu, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get ⟨2, by decide⟩ + 0 * BitVec.ofNat 64 1 + BitVec.ofNat 64 0xC0 =
      Addr.add sp.base 0xC0 := by
    simpa [rdx, Addr.add] using congrArg (· + BitVec.ofNat 64 0xC0) hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      X64OpSimFault.checkAccess_rip_rf prof.feat s sp .read _ 0xC0 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip rfl, rfl, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp only [Rflags.arith, borrowSub, rd64, Bool.toNat_false, Nat.add_zero]
    rfl
  · simp only [Rflags.arith, rd64]
    rw [show (BitVec.ofBool false).setWidth 64 = 0#64 from rfl, BitVec.sub_zero]
    exact KY.sub_beq_zero _ _

/-- **The gate**: behind it if the host gave its leave, at the trampoline otherwise. -/
theorem gate_run {q F : Nat} {s0 s : State} {g : Gprs} {FF : List Fact} {w : BitVec 64} (z : RunIn prof a img (q + 24) s0)
    (h : CS a q (q + 24) true s0 F g FF s) (hsp : g.get rsp = a.stackBase.add (q + 16))
    (h1 : Fact.w64 (.stk (q + 32)) a.ctx ∈ FF) (h2 : Fact.w64 (.ctx 0xC0) w ∈ FF)
    (hg : ItemsAt img off F (gateItems 1643)) (hF : F + 1662 < img.size) :
    ExecReach prof s (CS a q (q + 24) true s0 (if w = memLeaveWord then F + 19 else F + 1662) (g.set rdx a.ctx) FF) := by
  obtain ⟨c1, c2, c3, -⟩ := hg
  have l1 : (mov64rm rdx rsp 16).length = 5 := by decide +kernel
  have l2 : cmpMemLeave.length = 8 := by decide +kernel
  refine ExecReach.trans (ExecReach.of_steps (h.load z rdx rsp 16 (.stk (q + 32)) a.ctx h1 (by
    rw [hsp]; exact addr_up (c := 16) (by decide +kernel) (by omega)) c1)) fun s1 t1 => ?_
  rw [l1] at t1 c2 c3
  rw [l2] at c3
  have e : Int32.ofInt ((1643 : Nat) : Int) = rel32Disp (F + 5 + 8 + 6) (F + 1662) :=
    congrArg Int32.ofInt (by omega)
  rw [e] at c3
  have t2 := t1.flagJcc z cmpMemLeave .ne (F + 1662)
    (decide (w.toNat < memLeaveWord.toNat)) (w == memLeaveWord) rfl hF
    (fun mem _ _ _ is => by
      have hv : rd64 s1.proc.mm.mem (Addr.add a.ctx 0xC0) = w := (t1.held _ h2).2
      rw [is.mem] at hv
      have t := step_cmpMemLeave is a.ctxSpan (t1.code z c2) (t1.env z).ctxR
        (show 0xC0 + 8 ≤ 0x918 by decide) (gprs_get_set_self _ _ _)
      change rd64 mem (Addr.add a.ctxSpan.base 0xC0) = w at hv
      rw [hv, ← l2] at t
      exact t) (by rw [l2]; exact c3)
  refine ExecReach.of_steps (t2.mono fun _ t => ?_)
  rw [l2] at t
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
def arrivedGprs (a : X64Abi) (g : Gprs) (q : Nat) (refund : Int) (hash pc32 : UInt32) : Gprs :=
  { g with
    rax := hash.toBitVec.setWidth 64, rcx := pc32.toBitVec.setWidth 64
    r15 := g.r15 + (Int32.ofInt refund).toBitVec.signExtend 64
    rsp := a.stackBase.add (q + 16) }

theorem arrived_get {g : Gprs} {q : Nat} {refund : Int} {hash pc32 : UInt32} {r : X64Reg} (h1 : ¬ r = rax) (h2 : ¬ r = rcx) (h3 : ¬ r = rsp)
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

private theorem layoutOf_of_flat {HL HL' : HostLayout} (hHL : LayoutOf a HL)
    (hf : HL'.flatPtr = HL.flatPtr) : LayoutOf a HL' :=
  ⟨by rw [hf]; exact hHL.1, by rw [hf]; exact hHL.2.1,
    by rw [hf]; exact hHL.2.2.1, by rw [hf]; exact hHL.2.2.2⟩

private theorem syscallDone_rebased {HL HL' : HostLayout} {kR : Nat} {o : StepOutcome}
    {s0 sBase s : State} {g : HostSide} {q : Nat}
    (hwf : AbiWf a) (hp1 : q + 24 + 264 ≤ a.stackDepth)
    (hsvBase : HL'.Servable arch.profile.feat (oracleEnv a) st.vm.mem sBase)
    (hsp0 : s0.cpu.gpr.get rsp = a.stackBase.add (q + 24))
    (hspB : sBase.cpu.gpr.get rsp = a.stackBase.add (q + 24))
    (hkeep : ∀ x : Addr, a.stackBase.toNat + (q + 24) ≤ x.toNat →
      x.toNat < a.stackBase.toNat + (a.stackDepth + 8) → ¬ tblW a x →
      sBase.proc.mm.mem.readByte x = s0.proc.mm.mem.readByte x)
    (hd : SyscallDone arch a img ver cfg bias ret thunk HL' st kR o sBase s g) :
    SyscallDone arch a img ver cfg bias ret thunk HL st kR o s0 s g := by
  unfold SyscallDone at hd ⊢
  cases o with
  | halt ec vm' => exact hd
  | cont vm' =>
    obtain ⟨d1, HL'', d2, d3, d4, d5, d6, d7, d8, d9⟩ := hd
    refine ⟨d1, HL'', d2, d3, d4, d5, fun _ => d6 hsvBase, d7, d8, fun d hd' => ?_⟩
    rw [d9 d hd', hspB, hsp0, addr_add_add]
    exact keep_word hwf hkeep (q + 24 + d) (by omega) (by omega) (Or.inl (by omega))

private theorem between_rebased {HL HL' : HostLayout} {q kS : Nat} {refund : Int} {s0 s4 s0' : State}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hHL : LayoutOf a HL)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 24)) (hp1 : q + 24 + 264 ≤ a.stackDepth)
    (hw04 : Wrote (Zone a q (q + 24) true) s0 s4)
    (hReb : Rebased arch.profile ver cfg (oracleEnv a) img HL st.vm.mem (q + 16)
      (a.stackDepth - 264) s4 HL' s0') :
    let sBase : State := { s0' with cpu := s0.cpu, thread := s0.thread }
    LayoutOf a HL' ∧
      HostEnv arch.profile a img sBase ∧
      GuestMapped ver arch.profile.feat (oracleEnv a) HL' st.vm.mem sBase ∧
      HL'.Servable arch.profile.feat (oracleEnv a) st.vm.mem sBase ∧
      TrampOk arch.profile.feat (oracleEnv a) sBase.proc.mm.mem ∧
      (∀ x : Addr, a.stackBase.toNat + (q + 24) ≤ x.toNat →
        x.toNat < a.stackBase.toNat + (a.stackDepth + 8) → ¬ tblW a x →
        sBase.proc.mm.mem.readByte x = s0.proc.mm.mem.readByte x) ∧
      Between arch.profile a img ver cfg st.vm bias ret thunk kS st (refund + 1) sBase := by
  intro sBase
  have hst := hwf.stack_lt
  have hD := hwf.stackRoom
  have hfb := X64Abi.frameBase_toNat hwf
  have henv0 := h.env himg
  have hpk0' : s0'.cpu.pkru = s0.cpu.pkru := by rw [hReb.cpu]; exact hw04.pkru
  have hpkB : sBase.cpu.pkru = s0'.cpu.pkru := hpk0'.symm
  have hHL' : LayoutOf a HL' := layoutOf_of_flat hHL hReb.flat
  have hgmB : GuestMapped ver arch.profile.feat (oracleEnv a) HL' st.vm.mem sBase :=
    hReb.probe.mapped.frame hReb.probe.env_ok hpkB (fun _ _ _ _ => rfl) (fun _ _ => rfl)
  have hsvB : HL'.Servable arch.profile.feat (oracleEnv a) st.vm.mem sBase :=
    hReb.ready.serv.frame hpkB (fun _ _ _ _ => rfl) (fun _ => rfl) rfl
  have htrB : TrampOk arch.profile.feat (oracleEnv a) sBase.proc.mm.mem := hReb.ready.tramp
  have hloadB : CodeBuf.LoadedX64 arch.profile.feat sBase a.codeBase img := fun i hi => by
    obtain ⟨c1, c2, c3⟩ := hReb.loaded i hi
    exact ⟨c1, by rw [hpkB]; exact c2, c3⟩
  have hcodeRB : X86SpanPerm arch.profile.feat sBase a.codeSpan .read :=
    spanPerm_frame hpkB (fun _ _ _ _ => rfl) hReb.ready.codeR
  have henvOkB : X64HostOracle.EnvOk arch.profile.feat (oracleEnv a) sBase :=
    X64OpSimMem.envOk_of_sameMem hReb.probe.env_ok rfl hpkB
  have heB : HostEnv arch.profile a img sBase :=
    { imgFits := himg
      loaded := hloadB
      noAlias := henvOkB.noalias
      ctxR := henvOkB.ctx_read, ctxW := henvOkB.ctx_write
      stackR := henvOkB.stack_read, stackW := henvOkB.stack_write
      tf := henv0.tf, ac := henv0.ac, shstk := henv0.shstk }
  have hkeep : ∀ x : Addr, a.stackBase.toNat + (q + 24) ≤ x.toNat →
      x.toNat < a.stackBase.toNat + (a.stackDepth + 8) → ¬ tblW a x →
      sBase.proc.mm.mem.readByte x = s0.proc.mm.mem.readByte x := fun x q1 q2 q3 => by
    have hnt : ¬ TableBytes (oracleEnv a) (a.stackDepth - 264) x := fun ht => q3 (by
      unfold TableBytes at ht
      have hb0 : (oracleEnv a).stack.base = a.stackBase := rfl
      rw [hb0] at ht
      unfold tblW
      rw [hfb]
      exact ⟨by show _ ≤ x.toNat; omega, by show x.toNat < _; omega⟩)
    have h1 := hReb.frames x (by show a.stackBase.toNat + (q + 16) ≤ x.toNat; omega)
      (by show x.toNat < a.stackBase.toNat + (a.stackDepth + 8); omega) hnt
    have h2 := hw04.frame.read x (by
      have hcs := hwf.ctx_stack_nat
      unfold Zone
      omega)
    exact h1.trans h2
  have hi : X64HostInv arch.profile.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
    (st.vm.getReg 10) s0 := h.rel.2
  have htabB : WinTables a ver cfg sBase.proc.mm.mem := fun j hj => hReb.probe.tables j hj
  obtain ⟨p1, p2, p3⟩ := hostParts_of_mapped hHL' heB hgmB
  have kw := keep_word hwf hkeep
  have hs := h.saved
  have hsvF : SavedFrame a sBase.proc.mm.mem :=
    ⟨(kw _ (by omega) (by omega) (by omega)).trans hs.r15,
      (kw _ (by omega) (by omega) (by omega)).trans hs.r14,
      (kw _ (by omega) (by omega) (by omega)).trans hs.r13,
      (kw _ (by omega) (by omega) (by omega)).trans hs.r12,
      (kw _ (by omega) (by omega) (by omega)).trans hs.rbp,
      (kw _ (by omega) (by omega) (by omega)).trans hs.rbx,
      (kw _ (by omega) (by omega) (by omega)).trans hs.ret⟩
  have hd0 := h.depth
  have hroom' := hroom
  unfold StackRoom at hroom'
  have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ hd0
  have hinvB : X64HostInv arch.profile.feat (a.site st.vm bias ret thunk) st.vm.mem st.vm.frames
      (st.vm.getReg 10) sBase := by
    refine ⟨hi.top, ?_, p1, p2, p3, heB.ac, heB.shstk, heB.noAlias⟩
    have hf := hi.frames
    rw [hsp] at hf ⊢
    have hf' : FramesMapped (a.site vmE bias ret thunk) sBase.proc.mm.mem st.vm.frames
        (a.stackBase.add (q + 24)) (st.vm.getReg 10) := by
      refine hf.congr (show 112 * st.vm.frames.size ≤ a.frameBase.toNat by omega)
        (show a.frameBase.toNat + 56 ≤ 2 ^ 64 by omega) fun x h1 h2 => ?_
      rw [addr_add_toNat _ _ (by omega)] at h1
      have h2' : x.toNat < a.frameBase.toNat + 56 := h2
      refine hkeep x h1 (by omega) fun ht => ?_
      unfold tblW at ht
      omega
    exact hf'.rearena (A := a.arena st.vm.mem) rfl rfl
  exact ⟨hHL', heB, hgmB, hsvB, htrB, hkeep,
    ⟨⟨h.rel.1, hinvB⟩, h.rip, hloadB, hsvF, htabB, h.depth, h.df, hcodeRB, rfl⟩⟩

private theorem rebased_stk_holds {HL HL' : HostLayout} {q : Nat} {s4 s0' : State}
    {FF : List Fact} (hwf : AbiWf a) (hp1 : q + 24 + 264 ≤ a.stackDepth)
    (facts4 : Held a s4.proc.mm.mem FF)
    (hReb : Rebased arch.profile ver cfg (oracleEnv a) img HL st.vm.mem (q + 16)
      (a.stackDepth - 264) s4 HL' s0')
    (o : Nat) (v : BitVec 64) (o1 : q + 16 ≤ o) (o2 : o + 8 ≤ a.stackDepth - 264 + 56)
    (hmemF : Fact.w64 (.stk o) v ∈ FF) :
    (Fact.w64 (.stk o) v).loc.Fits a 8 ∧ Fact.Holds a s0'.proc.mm.mem (.w64 (.stk o) v) := by
  have hstk := hwf.stack_lt
  obtain ⟨f1, f2⟩ := facts4 _ hmemF
  refine ⟨f1, (load64_congr fun i hi => ?_).trans f2⟩
  show s0'.proc.mm.mem.readByte ((a.stackBase.add o).add i) =
    s4.proc.mm.mem.readByte ((a.stackBase.add o).add i)
  have e : ((a.stackBase.add o).add i).toNat = a.stackBase.toNat + (o + i) := by
    rw [addr_add_add, addr_add_toNat _ _ (by omega)]
  exact hReb.frames ((a.stackBase.add o).add i)
    (by show a.stackBase.toNat + (q + 16) ≤ ((a.stackBase.add o).add i).toNat; rw [e]; omega)
    (by show ((a.stackBase.add o).add i).toNat < a.stackBase.toNat + (a.stackDepth + 8); rw [e]; omega)
    (by
      unfold TableBytes
      show ¬ (a.stackBase.toNat + (a.stackDepth - 264) + 56 ≤ ((a.stackBase.add o).add i).toNat ∧
        ((a.stackBase.add o).add i).toNat < a.stackBase.toNat + (a.stackDepth - 264) + 216)
      rw [e]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- **A system call from the gate on.** `s0` is the call site and `s3` the gate's first instruction. -/
theorem front_run {H : HostCallContract ver arch.profile (oracleEnv a) sys}
    {HL : HostLayout} {q F kS kR : Nat} {refund : Int} {s0 s3 : State} {T X w : BitVec 64}
    {hash pc32 refresh epi l s tl : UInt32}
    {bR bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund.natAbs < 2 ^ 31) (hbias : bias < 2 ^ 31) (hpc : st.vm.pc = pc32.toNat)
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
    (FR : FrontAt arch H cfg img off F bias refresh epi l s tl)
    (hkR : kR < img.size)
    (hrf : off refresh < img.size) (hepi : off epi < img.size)
    (hemR : EmittedAt bR (emitRet (emitX64InitRegionTables ver cfg bR rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img (off refresh))
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    arch.OReachSide H s3 (.of st.vm)
      (SyscallDone arch a img ver cfg bias ret thunk HL st kR (sys hash (syscallVm st)) s0) := by
  have henv := h.env himg
  have z : RunIn arch.profile a img (q + 24) s0 := ⟨hwf, henv, by omega⟩
  have hstk := hwf.stack_lt
  -- the trampoline from any `(HLBase, sBase)` at `F + 1662`
  have goBase : ∀ {vmEB : VmState} {HLBase : HostLayout} {sBase sM : State} {gM : Gprs}
      {TB XB : BitVec 64},
      Between arch.profile a img ver cfg vmEB bias ret thunk kS st (refund + 1) sBase →
      sBase.cpu = s0.cpu →
      LayoutOf a HLBase →
      GuestMapped ver arch.profile.feat (oracleEnv a) HLBase st.vm.mem sBase →
      HLBase.Servable arch.profile.feat (oracleEnv a) st.vm.mem sBase →
      TrampOk arch.profile.feat (oracleEnv a) sBase.proc.mm.mem →
      TB = load64 sBase.proc.mm.mem (a.ctx.add 0xB0) →
      XB ≠ BitVec.allOnes 64 →
      HostEnv arch.profile a img sM → Wrote (SysW a q) sBase sM →
      sM.cpu.rflags.df = sBase.cpu.rflags.df → sM.cpu.gpr = gM →
      sM.cpu.rip = a.codeBase.add (F + 1662) →
      (∀ r : X64Reg, r ∉ [rdx] → gM.get r = (arrivedGprs a s0.cpu.gpr q refund hash pc32).get r) →
      Held a sM.proc.mm.mem (frameWords a q kR st TB XB) →
      arch.OReachSide H sM (.of st.vm)
        (SyscallDone arch a img ver cfg bias ret thunk HLBase st kR (sys hash (syscallVm st)) sBase) := by
    intro vmEB HLBase sBase sM gM TB XB hB hcpuB hHLB hgmB hsvB htrB hTB hXB hEM hWM hdfM hgM hripM hkeepM hheldM
    have hTB1 : (oracleEnv a).tramp sBase.proc.mm.mem = TB := hTB.symm
    have hneB : ¬ TB = 0#64 := by rw [← hTB1]; exact htrB.ne
    have hcanB : Addr.canonical arch.profile.feat.la57 TB = true := by rw [← hTB1]; exact htrB.canon
    have zM : RunIn arch.profile a img (q + 24) sM := ⟨hwf, hEM, by omega⟩
    have c := CS.start (lo := q) (c := true) zM hripM hheldM
    rw [hgM] at c
    refine X64Arch.OReachSide.trans ((oreach_of_execReach H
      (tramp_run (hash := hash) (pcv := pc32.toBitVec.setWidth 64) zM c
        (hkeepM rax (by decide)) (hkeepM rcx (by decide)) (hkeepM rsp (by decide))
        FR.tramp hneB hcanB hXB)) _) ?_
    rintro s1 _ ⟨t, rfl⟩
    have S := SysAt.of_cs zM t
    refine syscall_host (X := XB) (gC := _) hwf hroom himg hrefund hbias hpc hkeeps hB hHLB hgmB
      hsvB htrB (by rw [hcpuB]; exact hsp) hp1 hTB
      ⟨S.env, hWM.trans S.wrote, S.gpr, S.rip, S.df.trans hdfM, ?_⟩
      rfl rfl FR.tramp hkR hrf hepi hemR hemE
    rw [hcpuB]
    have e : gM.r15 = s0.cpu.gpr.r15 + (Int32.ofInt refund).toBitVec.signExtend 64 :=
      hkeepM r15 (by decide)
    have k := S.held
    rw [e, callbackFacts_congr (g := s0.cpu.gpr) (g' := gM) fun r hr => ?_] at k
    · exact k
    · rw [hkeepM r (fun hm => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; simp [hm]))]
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
    have A : Arrived a hash st q (F + 19) kR s0 s4 := {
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
        exact h.paid hrefund
      rsp := g4 rsp (by decide) }
    have E := probeEntry_of_arrival hwf hroom himg hkR h hgm hsp A
    have hE4 := h4.env z
    have LP := FR.lazyPlaced (s0 := s4) himg hwf.codeReach hE4.loaded
    have hi0 : X64HostInv arch.profile.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
      (st.vm.getReg 10) s0 := h.rel.2
    have hroom' := hroom
    unfold StackRoom at hroom'
    have hm_dep : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ h.depth
    have h240 : 240 ≤ q + 16 := by
      obtain ⟨P, hsp', hp1', hp2', -⟩ := h.sp hroom
      have := congrArg BitVec.toNat (hsp'.symm.trans hsp)
      rw [addr_add_toNat _ _ (by omega), addr_add_toNat _ _ (by omega)] at this
      omega
    have halign8 : ((oracleEnv a).stack.base.toNat + (q + 16 - 8)) % 16 = 0 := by
      have hfb := X64Abi.frameBase_toNat hwf
      have h1 := framesMapped_aligned hi0.frames
        (show 112 * st.vm.frames.size ≤ a.frameBase.toNat by omega)
      have h2 : (a.site vmE bias ret thunk).entryRsp.toNat = a.frameBase.toNat := rfl
      rw [hsp, h2, hfb, addr_add_toNat _ _ (by omega)] at h1
      have := hwf.stackAligned
      show (a.stackBase.toNat + (q + 16 - 8)) % 16 = 0
      omega
    have htr4 : TrampOk arch.profile.feat (oracleEnv a) s4.proc.mm.mem := by
      have e : (oracleEnv a).tramp s4.proc.mm.mem = (oracleEnv a).tramp s0.proc.mm.mem :=
        (facts4 (.w64 (.ctx 0xB0) T) (by unfold callerHeader; kmem)).2.trans hT
      exact TrampOk.of_eq e htr
    have R4 : LazyReady arch.profile (oracleEnv a) HL (syscallVm st).mem (q + 16) s4 :=
      { room240 := h240
        align := halign8
        serv := hsv.frame h4.wrote.pkru h4.wrote.frame.check (fun _ => rfl) rfl
        tramp := htr4
        codeR := h4.wrote.perm h.codeR }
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
    refine X64Arch.OReachSide.trans ((mem_run (c := c) (vm := syscallVm st) (hash := hash)
      hcv hgap LP E R4 (by rw [h4.rip]; rfl) A.rax (hreg ⟨1, by decide⟩) (hreg ⟨2, by decide⟩)
      (hreg ⟨3, by decide⟩) (hreg ⟨4, by decide⟩) A.cu hcu0) (.of st.vm)) ?_
    rintro s5 _ ⟨⟨HL', s0', hReb, h5 | h5⟩, rfl⟩
    · obtain ⟨hHL', heB, hgmB, hsvB, htrB, hkeepB, hBetB⟩ :=
        between_rebased hwf hroom himg h hHL hsp hp1 h4.wrote hReb
      let sBase : State := { s0' with cpu := s0.cpu, thread := s0.thread }
      obtain ⟨g', mem, vec, cf, zf, is, kg, fr⟩ := h5
      have fr5 : MemFrame (FastW (oracleEnv a) (q + 16)) s0'.proc.mm.mem s5.proc.mm.mem := by
        rw [is.mem]; exact fr
      have hpk0' : s0'.cpu.pkru = sBase.cpu.pkru := by rw [hReb.cpu]; exact h4.wrote.pkru
      have wB5 : Wrote (SysW a q) sBase s5 :=
        ⟨is.pkru.trans hpk0', fr5.mono fun _ => fastW_sysW⟩
      have hs : q + 16 ≤ (oracleEnv a).stack.len := by show q + 16 ≤ a.stackDepth + 8; omega
      have hXB : load64 sBase.proc.mm.mem (a.ctx.add 0x108) ≠ BitVec.allOnes 64 := by
        intro hx
        have hp' : load64 sBase.proc.mm.mem (a.ctx.add 0x108) = HL'.extPtr := hgmB.ext_ptr
        have hc := hgmB.owned_canon _ .table
        unfold HostSpan.canonicalLa48 la48UserLimit at hc
        dsimp only at hc
        rw [← hp', hx] at hc
        have : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
        omega
      have hheld0' : Held a sBase.proc.mm.mem
          (frameWords a q kR st (load64 sBase.proc.mm.mem (a.ctx.add 0xB0))
            (load64 sBase.proc.mm.mem (a.ctx.add 0x108))) := by
        intro f hf
        unfold frameWords callerHeader at hf
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact rebased_stk_holds hwf hp1 facts4 hReb _ _ (by omega) (by omega) (by unfold callerHeader; kmem)
        · exact rebased_stk_holds hwf hp1 facts4 hReb _ _ (by omega) (by omega) (by unfold callerHeader; kmem)
        · exact rebased_stk_holds hwf hp1 facts4 hReb _ _ (by omega) (by omega) (by unfold callerHeader; kmem)
        · exact rebased_stk_holds hwf hp1 facts4 hReb _ _ (by omega) (by omega) (by unfold callerHeader; kmem)
        · exact rebased_stk_holds hwf hp1 facts4 hReb _ _ (by omega) (by omega) (by unfold callerHeader; kmem)
        · exact ⟨show 0xB0 + 8 ≤ 2328 by decide, rfl⟩
        · exact ⟨show 0x108 + 8 ≤ 2328 by decide, rfl⟩
      refine (goBase (HLBase := HL') (sBase := sBase) (gM := g') hBetB rfl hHL' hgmB hsvB htrB
        rfl hXB
        { imgFits := himg
          loaded := loaded_of_frame (hi := q + 16) hReb.probe.env_ok hs himg is.pkru fr5 hReb.loaded
          noAlias := fr5.noalias
          ctxR := wB5.perm heB.ctxR, ctxW := wB5.perm heB.ctxW
          stackR := wB5.perm heB.stackR, stackW := wB5.perm heB.stackW
          tf := is.tf, ac := is.ac, shstk := is.shstk }
        wB5 (is.df.trans (by rw [hReb.cpu]; exact h4.df)) is.gpr
        (is.rip.trans (congrArg a.codeBase.add (by omega)))
        (fun r hr => (kg r hr).trans (by rw [hReb.cpu]; exact g4 r hr))
        (frameWords_kept hwf hp1 fr5 hheld0')).mono fun s g hd =>
          syscallDone_rebased hwf hp1 hsvB hsp hsp hkeepB hd
    · obtain ⟨hHL', heB, hgmB, hsvB, htrB, hkeepB, hBetB⟩ :=
        between_rebased hwf hroom himg h hHL hsp hp1 h4.wrote hReb
      let sBase : State := { s0' with cpu := s0.cpu, thread := s0.thread }
      have zB : RunIn arch.profile a img (q + 24) sBase := ⟨hwf, heB, by omega⟩
      have hpk0' : s0'.cpu.pkru = s0.cpu.pkru := by rw [hReb.cpu]; exact h4.wrote.pkru
      have he0' : HostEnv arch.profile a img s0' :=
        { imgFits := himg
          loaded := hReb.loaded
          noAlias := hReb.probe.env_ok.noalias
          ctxR := hReb.probe.env_ok.ctx_read, ctxW := hReb.probe.env_ok.ctx_write
          stackR := hReb.probe.env_ok.stack_read, stackW := hReb.probe.env_ok.stack_write
          tf := hReb.probe.tf, ac := hReb.probe.ac, shstk := hReb.probe.shstk }
      have z0' : RunIn arch.profile a img (q + 24) s0' := ⟨hwf, he0', by omega⟩
      have hheldA' : Held a s0'.proc.mm.mem
          (.w64 (.stk (q + 16)) (a.codeBase.add kR) ::
            callerHeader (q + 24) a.ctx (BitVec.ofNat 64 st.vm.frames.size)
              (st.vm.getReg 10).toBitVec a.frameBase) := by
        intro f hf
        unfold callerHeader at hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl
        · exact rebased_stk_holds hwf hp1 facts4 hReb _ _ (by omega) (by omega) (by unfold callerHeader; kmem)
        · exact rebased_stk_holds hwf hp1 facts4 hReb _ _ (by omega) (by omega) (by unfold callerHeader; kmem)
        · exact rebased_stk_holds hwf hp1 facts4 hReb _ _ (by omega) (by omega) (by unfold callerHeader; kmem)
        · exact rebased_stk_holds hwf hp1 facts4 hReb _ _ (by omega) (by omega) (by unfold callerHeader; kmem)
        · exact rebased_stk_holds hwf hp1 facts4 hReb _ _ (by omega) (by omega) (by unfold callerHeader; kmem)
      have cs0' : CS a q (q + 24) true sBase (F + 19) s0'.cpu.gpr
          (.w64 (.stk (q + 16)) (a.codeBase.add kR) ::
            callerHeader (q + 24) a.ctx (BitVec.ofNat 64 st.vm.frames.size)
              (st.vm.getReg 10).toBitVec a.frameBase) s0' :=
        ⟨s0'.proc.mm.mem, s0'.cpu.vec, s0'.cpu.rflags.cf, s0'.cpu.rflags.zf,
          ⟨by rw [hReb.cpu]; exact h4.rip, rfl, rfl, rfl, rfl, rfl,
            hReb.probe.tf, hReb.probe.ac,
            (by rw [hReb.cpu]; exact h4.df), hpk0', hReb.probe.shstk⟩,
          MemFrame.refl heB.noAlias, fun f hf => hheldA' f hf⟩
      have A' : Arrived a hash st q (F + 19) kR sBase s0' :=
        { cs := ⟨_, cs0'⟩
          keep := by rw [hReb.cpu]; exact A.keep
          rax := by rw [hReb.cpu]; exact A.rax
          cu := by rw [hReb.cpu]; exact A.cu
          rsp := by rw [hReb.cpu]; exact A.rsp }
      exact X64Arch.OReachSide.refl (syscallDone_rebased hwf hp1 hsvB hsp hsp hkeepB
        (served_done hwf hroom himg hkeeps hBetB hHL' hgmB htrB hsp hp1 A'
          (hsys hash h5.1 (syscallVm st)) h5))
  · rw [ite_eq_right hon] at h4
    exact goBase h rfl hHL hgm hsv htr hT hX (h4.env z) (h4.wrote.mono fun _ => zone_sysW)
      h4.df h4.gpr h4.rip (fun r hr => by rw [← h4.gpr]; exact g4 r hr)
      (fun f hf => facts4 f (frameWords_sub f hf))

/-- The frame and the context at a syscall site. -/
theorem site_words {HL : HostLayout} {kS : Nat} {n : Int} {s0 : State} (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st n s0)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem s0) :
    ∃ q, s0.cpu.gpr.get rsp = a.stackBase.add (q + 24) ∧ q + 24 + 264 ≤ a.stackDepth ∧
      load64 s0.proc.mm.mem (a.ctx.add 0x108) ≠ BitVec.allOnes 64 ∧
      Held a s0.proc.mm.mem (callerHeader (q + 24) a.ctx (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase ++
        [.w64 (.ctx 0xB0) (load64 s0.proc.mm.mem (a.ctx.add 0xB0)), .w64 (.ctx 0x108) (load64 s0.proc.mm.mem (a.ctx.add 0x108)),
         .w64 (.ctx 0xC0) (load64 s0.proc.mm.mem (a.ctx.add 0xC0))]) := by
  obtain ⟨P, hsp, hp1, hp2, hH⟩ := h.sp hroom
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
    {HL : HostLayout} {kS k3 : Nat} {refund : Int} {s0 : State} {hash pc32 tramp ooc refresh epi l s tl : UInt32}
    {bR bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund.natAbs < 2 ^ 31) (hbias : bias < 2 ^ 31) (hpc : st.vm.pc = pc32.toNat)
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
    (LK : LookAt img off (off tramp) ooc) (FR : FrontAt arch H cfg img off (off tramp + 5) bias refresh epi l s tl)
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
    (by have := FR.lt; omega) hcall)) _) ?_
  rintro s3' _ ⟨h3', rfl⟩
  -- the guest can pay
  have hT := LK.test
  simp only [ItemsAt] at hT
  obtain ⟨t1, t2, -⟩ := hT
  have e3 : (test64rr x64Cu x64Cu).length = 3 := rfl
  have hmsb : (s0.cpu.gpr.r15 + (Int32.ofInt refund).toBitVec.signExtend 64).msb = false := by
    rw [h.paid hrefund, BitVec.msb_eq_toInt]
    have h1 : 0 < st.vm.cu.toInt := Int64.lt_iff_toInt_lt.mp (Int64.not_le.mp hcu)
    have h2 := st.vm.cu.toInt_lt
    have e1 : (1 : Int64).toInt = 1 := by decide
    have e2 : (st.vm.cu - 1).toBitVec.toInt = st.vm.cu.toInt - 1 := by
      show (st.vm.cu - 1).toInt = _
      rw [Int64.toInt_sub, e1, Int.bmod_eq_of_le (by omega) (by omega)]
    rw [e2]; exact decide_eq_false (by omega)
  refine X64Arch.OReachSide.trans ((oreach_of_execReach H (ExecReach.of_steps (h3'.testJs8_back z x64Cu 14 (by decide)
    (by rw [e3]; have := LK.room; omega) (by rw [e3]; have := FR.lt; omega) t1 t2))) _) ?_
  rintro s3 _ ⟨h3, rfl⟩
  rw [e3] at h3
  replace h3 := h3.cast (k' := off tramp + 5) (ite_eq_right fun e => Bool.false_ne_true (hmsb.symm.trans e)) rfl fun _ hf => hf
  exact front_run hwf hroom himg hrefund hbias hpc hkeeps hgap hmem hcu h hHL hgm hsv htr hsp hp1 rfl rfl hX h3 FR hkR hrf hepi hemR hemE

/-- **`callSyscall`, the whole call over the oracle machine.** From between slots at a syscall
    site the call ends as the handler `sys` answers it: a memory call may be answered by the image itself, if the host gave its
    leave; every other one reaches the callback, and one contract step answers. The run
    returns to the call site, between slots again, or unwinds to the C caller with the
    handler's exit code. -/
theorem callSyscall_done {H : HostCallContract ver arch.profile (oracleEnv a) sys}
    {HL : HostLayout} {kS : Nat} {refund : Int} {s0 : State} {hash pc32 tramp ooc refresh epi l s tl : UInt32}
    {bR bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund.natAbs < 2 ^ 31) (hbias : bias < 2 ^ 31) (hpc : st.vm.pc = pc32.toNat)
    (hkeeps : SyscallKeeps sys) (hgap : cfg.enableStackFrameGaps = false) (hmem : a.answers = true → AnswersMem sys cfg)
    (hcu : ¬ st.vm.cu ≤ 0)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hHL : LayoutOf a HL)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem s0)
    (hsv : HL.Servable arch.profile.feat (oracleEnv a) st.vm.mem s0)
    (htr : TrampOk arch.profile.feat (oracleEnv a) s0.proc.mm.mem)
    (hsite : ItemsAt img off kS (sysSiteItems hash pc32 refund tramp))
    (LK : LookAt img off (off tramp) ooc) (FR : FrontAt arch H cfg img off (off tramp + 5) bias refresh epi l s tl)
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
  refine syscall_from hwf hroom himg hrefund hbias hpc hkeeps hgap hmem hcu h hHL hgm hsv htr (fun {q FF} z hH => ?_) c4 LK FR hkR hrf hepi hemR hemE
  have h0 := CS.start (lo := q) (c := true) z h.rip hH
  kruns h0.optAdd z _ x64Cu _ (optRefund_zero refund) c1 => s1 h1
  krun h1.mov32ri z rax hash c2 => s2 h2
  krun h2.mov32ri z rcx pc32 c3 => s3 h3
  exact ExecReach.refl h3

end

#trjitt_verify_axioms step_cmpMemLeave
#trjitt_verify_axioms gate_run
#trjitt_verify_axioms front_run
#trjitt_verify_axioms syscall_from
#trjitt_verify_axioms callSyscall_done

end Trjitt.Backend.X64OpSimCall
