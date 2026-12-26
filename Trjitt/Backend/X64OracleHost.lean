import Trjitt.Backend.X64ServingHost
import Trjitt.Backend.X64Adequacy
import Trjitt.Ir.TargetIrWf

/-!
# A host for every register-only syscall handler (`Trjitt.Backend.X64OracleHost`)

`registerHost` is a `HostCallContract` for any `RegisterSyscalls` handler, including handlers that
continue. Its syscall callback writes `ctx.regs`, `ctx.cu` and `ctx.exit_code` and returns. It
serves every store fault it has the memory for (`registerHost_serves`), like `servingHost`.

A contract for an arbitrary handler does not exist. No exit code reports `.halt .ok`, a handler
may answer with a guest memory no host layout maps, and it may read state no host can see, such as
the guest pc. `VerifiedTarget` therefore quantifies over hosts and not over handlers alone.
-/

namespace Trjitt.Backend.X64HostOracle

open ZellicX86 Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64ServingHost (CanServe serve_fault)
open Trjitt.Backend.X64StoreFault (ServesFaults)
open Trjitt.Backend.X64Adequacy (load64 load64_of_bytes ofBytesLE_toBytesLE_32)

/-! ## 1. The answering callback -/

/-- Byte `j` of the first 100 bytes of the context: `regs`, `cu`, `exit_code`. -/
def answerByte (vm : VmState) (code : BitVec 32) (j : Nat) : Byte :=
  if j < 88 then ((vm.regs[j / 8]!).toBitVec >>> (8 * (j % 8))).setWidth 8
  else if j < 96 then (vm.cu.toBitVec >>> (8 * (j - 88))).setWidth 8
  else (code >>> (8 * (j - 96))).setWidth 8

def answerBytes (vm : VmState) (code : BitVec 32) : List Byte :=
  (List.range 100).map (answerByte vm code)

theorem answerBytes_length (vm : VmState) (code : BitVec 32) :
    (answerBytes vm code).length = 100 := by simp [answerBytes]

theorem answerBytes_getElem (vm : VmState) (code : BitVec 32) {j : Nat}
    (h : j < (answerBytes vm code).length) : (answerBytes vm code)[j] = answerByte vm code j := by
  simp [answerBytes]

attribute [irreducible] answerBytes

/-- The state after a callback that stores the registers and meter of `vm` and `code` in the
    context, and returns. -/
def answerState (env : HostEnv) (vm : VmState) (code : BitVec 32) (s : State) : State :=
  (s.withMem (writeBytes s.proc.mm.mem env.ctx (answerBytes vm code))).modCpu
    fun c => { c with
      rip := rd64 s.proc.mm.mem s.cpu.gpr.rsp
      gpr := { c.gpr with rsp := c.gpr.rsp + 8 }
      rflags := { c.rflags with tf := false, ac := false, df := false } }

variable {feat : Features} {env : HostEnv} {vm : VmState} {code : BitVec 32} {s : State}

theorem answerState_mem : (answerState env vm code s).proc.mm.mem =
    writeBytes s.proc.mm.mem env.ctx (answerBytes vm code) := rfl

theorem answerState_check (henv : EnvOk feat env s) (feat' : Features) (pkru : BitVec 32)
    (acc : Access) (a : Addr) :
    (answerState env vm code s).proc.mm.mem.check feat' pkru acc a =
      s.proc.mm.mem.check feat' pkru acc a := by
  rw [answerState_mem]
  exact x86_writeBytes_preserves_check _ _ _ _ _ _ _ henv.noalias

theorem ctx_add_toNat (henv : EnvOk feat env s) {i : Nat} (hi : i ≤ 0x918) :
    (env.ctx.add i).toNat = env.ctx.toNat + i :=
  span_add_toNat (sp := env.ctxSpan) henv.ctx_canon hi

theorem answerState_readByte (henv : EnvOk feat env s) (a : Addr)
    (ha : ¬ (env.ctx.toNat ≤ a.toNat ∧ a.toNat < env.ctx.toNat + 0x64)) :
    (answerState env vm code s).proc.mm.mem.readByte a = s.proc.mm.mem.readByte a := by
  rw [answerState_mem]
  apply x86_readByte_writeBytes_other _ _ _ _ henv.noalias
  intro i hi heq
  rw [answerBytes_length] at hi
  rw [heq, ctx_add_toNat henv (by omega)] at ha
  omega

theorem answerState_hit (henv : EnvOk feat env s) {j : Nat} (hj : j < 100) :
    (answerState env vm code s).proc.mm.mem.readByte (env.ctx.add j) = answerByte vm code j := by
  have hcan := henv.ctx_canon
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcan
  dsimp only at hcan
  have hmap : (s.proc.mm.mem.map (pageOf (env.ctx.add j))).isSome = true :=
    x86_mapped_of_check_none (henv.ctx_write j (by show j < 0x918; omega)).2
  rw [answerState_mem, x86_readByte_writeBytes_hit _ _ _ j (by rw [answerBytes_length]; exact hj)
    henv.noalias (by rw [answerBytes_length]; omega) hmap, answerBytes_getElem]

theorem answerState_reg (henv : EnvOk feat env s) {i : Nat} (hi : i < 11) :
    env.field64 (answerState env vm code s).proc.mm.mem (8 * i) = (vm.regs[i]!).toBitVec := by
  show load64 _ _ = _
  apply load64_of_bytes
  intro j hj
  have hd : (8 * i + j) / 8 = i := by omega
  have hm : (8 * i + j) % 8 = j := by omega
  rw [addr_add_add, answerState_hit henv (by omega), answerByte, ite_eq_left (by omega), hd, hm]

theorem answerState_cu (henv : EnvOk feat env s) :
    env.cu (answerState env vm code s).proc.mm.mem = vm.cu.toBitVec := by
  show load64 _ _ = _
  apply load64_of_bytes
  intro j hj
  have hm : 0x58 + j - 88 = j := by omega
  rw [addr_add_add, answerState_hit henv (by omega), answerByte, ite_eq_right (by omega),
    ite_eq_left (by omega), hm]

theorem answerState_exitCode (henv : EnvOk feat env s) :
    env.exitCode (answerState env vm code s).proc.mm.mem = code := by
  show ofBytesLE 32 (readBytes _ (env.ctx.add 0x60) 4) = code
  have hb : readBytes (answerState env vm code s).proc.mm.mem (env.ctx.add 0x60) 4 =
      toBytesLE code 4 := by
    apply List.ext_getElem
    · simp [readBytes, byteAddrs, toBytesLE]
    · intro j h1 h2
      have hj : j < 4 := by simpa [readBytes, byteAddrs] using h1
      simp only [readBytes, byteAddrs, toBytesLE, List.getElem_map, List.getElem_range]
      have hm : 0x60 + j - 96 = j := by omega
      rw [addr_add_add, answerState_hit henv (by omega), answerByte, ite_eq_right (by omega),
        ite_eq_right (by omega), hm]
  rw [hb, ofBytesLE_toBytesLE_32]

theorem answerState_holds (henv : EnvOk feat env s) :
    CtxHolds env vm (answerState env vm code s).proc.mm.mem :=
  ⟨fun _ hi => answerState_reg henv hi, answerState_cu henv⟩

theorem answerState_field64 (henv : EnvOk feat env s) {off : Nat} (h1 : 0x64 ≤ off)
    (h2 : off + 8 ≤ 0x918) :
    env.field64 (answerState env vm code s).proc.mm.mem off = env.field64 s.proc.mm.mem off := by
  unfold HostEnv.field64
  apply rd64_congr
  intro k hk
  rw [addr_add_add]
  apply answerState_readByte henv
  rw [ctx_add_toNat henv (by omega)]
  omega

theorem answerState_faultKind (henv : EnvOk feat env s) :
    env.faultKind (answerState env vm code s).proc.mm.mem = env.faultKind s.proc.mm.mem := by
  show rd32 _ _ = rd32 _ _
  apply rd32_congr
  intro k hk
  rw [addr_add_add]
  apply answerState_readByte henv
  rw [ctx_add_toNat henv (by omega)]
  omega

theorem answerState_envOk (henv : EnvOk feat env s) : EnvOk feat env (answerState env vm code s) :=
  { ctx_canon := henv.ctx_canon
    stack_canon := henv.stack_canon
    code_canon := henv.code_canon
    ctx_stack := henv.ctx_stack
    ctx_code := henv.ctx_code
    stack_code := henv.stack_code
    ctx_read := spanPerm_frame (s := s) (s' := answerState env vm code s) rfl
      (answerState_check henv) henv.ctx_read
    ctx_write := spanPerm_frame (s := s) (s' := answerState env vm code s) rfl
      (answerState_check henv) henv.ctx_write
    stack_read := spanPerm_frame (s := s) (s' := answerState env vm code s) rfl
      (answerState_check henv) henv.stack_read
    stack_write := spanPerm_frame (s := s) (s' := answerState env vm code s) rfl
      (answerState_check henv) henv.stack_write
    noalias := by
      rw [answerState_mem]
      exact x86_writeBytes_preserves_noAlias _ _ _ henv.noalias }

theorem answerState_sysv (henv : EnvOk feat env s) (habi : CallAbi env s) :
    SysVReturn feat env s (answerState env vm code s) := by
  have hcc := henv.ctx_code
  have hcs := henv.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcc hcs
  dsimp only at hcc hcs
  refine
    { rip := rfl, rsp := rfl, rbx := rfl, rbp := rfl, r12 := rfl, r13 := rfl, r14 := rfl,
      r15 := rfl, tf := rfl, ac := rfl, df := rfl, pkru := rfl, shstk := rfl
      code := ?_
      frames := ?_
      env_ok := fun _ => answerState_envOk henv
      tramp := fun h => by
        have e : env.tramp (answerState env vm code s).proc.mm.mem = env.tramp s.proc.mm.mem :=
          answerState_field64 henv (by decide) (by decide)
        exact ⟨by rw [e]; exact h.ne, by rw [e]; exact h.canon, by rw [e]; exact h.out⟩ }
  · intro i hi
    have hnat := span_add_toNat henv.code_canon (Nat.le_of_lt hi)
    exact ⟨answerState_readByte henv _ (by rw [hnat]; omega),
      fun feat' pkru acc => answerState_check henv feat' pkru acc _⟩
  · intro a h1 h2
    have := habi.ret_slot
    exact answerState_readByte henv a (by omega)

theorem answerState_mapped {ver : Version} {L : HostLayout} {m : GuestMem}
    (henv : EnvOk feat env s) (hm : GuestMapped ver feat env L m s) :
    GuestMapped ver feat env L m (answerState env vm code s) :=
  hm.frame henv rfl (answerState_check henv) (fun a ha => by
    have h := (mappedBytes_not_scratch hm henv ha).1
    exact answerState_readByte henv a (by omega))

/-! ## 2. The host -/

theorem exitCode_toUInt32_ne_zero {c : ExitCode} (h : c ≠ .ok) : c.toUInt32.toBitVec ≠ 0 := by
  cases c <;> first | exact absurd rfl h | decide

/-- Two guests held by the same context agree on `r0..r10` and the meter. -/
theorem CtxHolds.agree {vm1 vm2 : VmState} {mem : ZellicX86.Memory} (h1 : CtxHolds env vm1 mem)
    (h2 : CtxHolds env vm2 mem) :
    (∀ i, i < 11 → vm1.regs[i]! = vm2.regs[i]!) ∧ vm1.cu = vm2.cu :=
  ⟨fun i hi => UInt64.toBitVec_inj.mp ((h1.1 i hi).symm.trans (h2.1 i hi)),
    Int64.toBitVec_inj.mp (h1.2.symm.trans h2.2)⟩

theorem CtxHolds.of_agree {vm1 vm2 : VmState} {mem : ZellicX86.Memory} (h : CtxHolds env vm1 mem)
    (hr : ∀ i, i < 11 → vm1.regs[i]! = vm2.regs[i]!) (hc : vm1.cu = vm2.cu) :
    CtxHolds env vm2 mem :=
  ⟨fun i hi => by rw [← hr i hi]; exact h.1 i hi, by rw [← hc]; exact h.2⟩

/-- **A host for every register-only handler.** It answers each guest syscall in the context,
    serves every store fault the guest accepts and it has spare memory for, refuses the other
    faults, and returns from every call. -/
def registerHost (ver : Version) (prof : Profile) (env : HostEnv) {sys : SyscallHandler}
    (hsys : RegisterSyscalls sys) : HostCallContract ver prof env sys where
  call := fun s g t g' => specCall ver prof env sys s g t g' ∧
    (CanServe ver prof.feat env s → env.exitCode t.proc.mm.mem = 0)
  canServe := CanServe ver prof.feat env
  sysv := fun h => h.1.1
  fault_sound := fun h he => h.1.2.1 _ _ _ _ _ he
  load_sound := fun h he => h.1.2.2.1 _ _ _ _ _ he
  load_live := fun _ he ok => (he.missed (he.mapped.ext_ok.loadHit ok)).elim
  fault_live := fun h _ _ hc => h.2 hc
  sys_sound := fun h he => h.1.2.2.2 _ _ _ he rfl
  returns := by
    intro s g h
    by_cases hserve : CanServe ver prof.feat env s
    · obtain ⟨L, m, vaddr, width, cu, he, hs, hok⟩ := hserve
      obtain ⟨t, h1, h2, h3⟩ := serve_fault he hs hok
      refine ⟨t, g, ⟨h1, fun L' m' vaddr' width' cu' he' => ⟨h3 L' m' vaddr' width' cu' he', rfl⟩,
        fun _ _ _ _ _ he' => absurd (he'.kind.symm.trans he.kind) (by decide),
        fun L' vm hash he' _ => ?_⟩, fun _ => h2⟩
      exact absurd (he'.kind.symm.trans he.kind) (by decide)
    rcases h with (⟨L0, m0, va0, w0, cu0, he0⟩ | ⟨L0, m0, va0, w0, cu0, he0⟩) | ⟨L0, vm0, hash0, he0, hg⟩
    · -- a store fault: refuse it
      have henv := he0.env_ok
      have hexit := refuseState_exitCode henv
      refine ⟨refuseState env s, g, ⟨refuseState_sysv henv he0.abi, ?_,
        fun _ _ _ _ _ he => ⟨refuseState_loadResult he, rfl⟩, ?_⟩, fun h => absurd h hserve⟩
      · intro L m vaddr width cu he
        refine ⟨⟨(refuseState_field64 henv 0x58 (by decide)).trans he.cu,
          fun i hi => refuseState_field64 henv (8 * i) (by omega), L, rfl,
          refuseState_mapped henv he.mapped,
          fun h => h.frame rfl (refuseState_check henv) (fun _ => rfl) rfl, fun h0 => ?_, fun _ => rfl⟩, rfl⟩
        rw [hexit] at h0
        exact absurd h0 (by decide)
      · intro L vm hash he _
        exact absurd (he0.kind.symm.trans he.kind) (by decide)
    · -- a load fault: refuse it
      have henv := he0.env_ok
      refine ⟨refuseState env s, g, ⟨refuseState_sysv henv he0.abi,
        fun _ _ _ _ _ he => absurd (he0.kind.symm.trans he.kind) (by decide),
        fun _ _ _ _ _ he => ⟨refuseState_loadResult he, rfl⟩,
        fun _ _ _ he _ => absurd (he0.kind.symm.trans he.kind) (by decide)⟩,
        fun h => absurd h hserve⟩
    · have henv := he0.env_ok
      have nofault : ∀ {L m vaddr width cu} {P : Prop},
          FaultEntry ver prof.feat env L m vaddr width cu s → P := fun he =>
        absurd (he0.kind.symm.trans he.kind) (by decide)
      have noload : ∀ {L m vaddr width cu} {P : Prop},
          LoadFaultEntry ver prof.feat env L m vaddr width cu s → P := fun he =>
        absurd (he0.kind.symm.trans he.kind) (by decide)
      -- every guest this entry state may stand for gets the same answer
      have same : ∀ {L vm hash}, SyscallEntry ver prof.feat env L vm hash s →
          SameAnswer (sys hash0 vm0) (sys hash vm) := fun he => by
        obtain ⟨hr, hc⟩ := he0.holds.agree he.holds
        rw [← UInt32.toBitVec_inj.mp (he0.id.symm.trans he.id)]
        exact hsys.visible hash0 vm0 _ hr hc
      cases ho : sys hash0 vm0 with
      | cont vm' =>
        refine ⟨answerState env vm' 0 s, g, ⟨answerState_sysv henv he0.abi,
          fun _ _ _ _ _ he => nofault he, fun _ _ _ _ _ he => noload he,
          fun L vm hash he hg' => ?_⟩, fun h => absurd h hserve⟩
        have hs := same he
        have hq := hsys.quiet hash vm
        rw [ho] at hs
        cases hv : sys hash vm with
        | halt c vm2 => rw [hv] at hs; exact hs.elim
        | cont vm2 =>
          rw [hv] at hs hq
          refine ⟨?_, fun vm3 h3 => ?_⟩
          · unfold SyscallResult
            rw [hv]
            refine ⟨answerState_exitCode henv, (answerState_holds henv).of_agree hs.1 hs.2,
              .inl ((answerState_faultKind henv).trans he.kind), L, ?_, ?_, rfl, fun _ => ⟨rfl, rfl, ?_⟩⟩
            · rw [hq.1]; exact answerState_mapped henv he.mapped
            · rw [hq.1]
              exact fun h => h.frame rfl (answerState_check henv) (fun _ => rfl) rfl
            · intro rid; rw [hq.1]; exact ⟨rfl, rfl⟩
          · rw [hv] at h3
            injection h3 with h3
            subst h3
            rw [hg']
            unfold HostSide.of
            rw [hq.2.1, hq.2.2]
      | halt c vm' =>
        refine ⟨answerState env vm' c.toUInt32.toBitVec s, g, ⟨answerState_sysv henv he0.abi,
          fun _ _ _ _ _ he => nofault he, fun _ _ _ _ _ he => noload he,
          fun L vm hash he _ => ?_⟩, fun h => absurd h hserve⟩
        have hs := same he
        have hq := hsys.quiet hash vm
        rw [ho] at hs
        cases hv : sys hash vm with
        | cont vm2 => rw [hv] at hs; exact hs.elim
        | halt c2 vm2 =>
          rw [hv] at hs hq
          obtain ⟨rfl, hr, hc⟩ := hs
          refine ⟨?_, fun vm3 h3 => by rw [hv] at h3; cases h3⟩
          unfold SyscallResult
          rw [hv]
          have hx := answerState_exitCode (vm := vm') (code := c.toUInt32.toBitVec) henv
          refine ⟨by rw [hx]; exact exitCode_toUInt32_ne_zero hq.1, fun _ => hx,
            (answerState_holds henv).of_agree hr hc, L, ?_⟩
          rw [hq.2]
          exact answerState_mapped henv he.mapped

theorem registerHost_serves (ver : Version) (prof : Profile) (env : HostEnv) {sys : SyscallHandler}
    (hsys : RegisterSyscalls sys) : ServesFaults (registerHost ver prof env hsys) :=
  fun he hs hok => ⟨_, _, _, _, _, he, hs, hok⟩

#trjitt_verify_axioms answerState_holds
#trjitt_verify_axioms registerHost
#trjitt_verify_axioms registerHost_serves

end Trjitt.Backend.X64HostOracle
