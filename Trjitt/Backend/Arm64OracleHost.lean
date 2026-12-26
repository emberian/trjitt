import Trjitt.Backend.Arm64ServingHost
import Trjitt.Ir.TargetIrWf

/-!
# ARM64 hosts for register-only handlers

`registerHost` is a `HostCallContract` for every handler that computes on registers and the meter. It
answers each guest syscall in the context, serves the store faults it can and refuses the rest, and it
returns from every call. So the syscall theorems speak about calls that exist, including those after
which the guest continues.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.LnsymSim
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Adequacy (writeWords writeWords_program r_writeWords read_writeWords contextWord)
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout HostSide SideResult GuestStoreOk)

variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L : HostLayout} {m : GuestMem} {s : ArmState}

/-- The callback's state after it wrote `vm`'s registers, its meter and `code` to the context. -/
def answerState (env : HostEnv) (vm : VmState) (code : BitVec 32) (s : ArmState) : ArmState :=
  w .PC (r (.GPR 30#5) s) (write_mem_bytes 4 (env.ctx + BitVec.ofNat 64 0x60) code (writeWords env.ctx (contextWord vm) 12 s))

theorem writeWords_other (a : BitVec 64) (f : Nat → BitVec 64) (k : Nat) (s : ArmState) (hfit : a.toNat + 8 * k ≤ 2 ^ 64)
    {x : BitVec 64} (hx : x.toNat < a.toNat ∨ a.toNat + 8 * k ≤ x.toNat) : (writeWords a f k s).mem x = s.mem x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ha : (a + BitVec.ofNat 64 (8 * k)).toNat = a.toNat + 8 * k := add_toNat (by omega)
    exact (mem_write_other (n := 8) _ x _ _ (by omega) (by omega)).trans (ih (by omega) (by omega))

section
variable {vm : VmState} {code : BitVec 32} (hw : EnvWf env)
include hw

theorem ctx_fits : env.ctx.toNat + 0x918 < 2 ^ 47 := by
  have := hw.ctx_canon
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at this
  exact this

theorem answer_mem {x : BitVec 64} (hx : x.toNat < env.ctx.toNat ∨ env.ctx.toNat + 0x64 ≤ x.toNat) :
    (answerState env vm code s).mem x = s.mem x := by
  have hc := ctx_fits hw
  have h60 := hw.ctx_add (i := 0x60) (by omega)
  unfold answerState
  rw [ArmState.mem_w_eq_mem]
  exact (mem_write4_other _ _ _ _ (by omega) (by omega)).trans (writeWords_other _ _ _ _ (by omega) (by omega))

theorem answer_exit : env.exitCode (answerState env vm code s) = code := by
  have hc := ctx_fits hw
  have h60 := hw.ctx_add (i := 0x60) (by omega)
  refine Eq.trans (read_congr (by decide) (s := write_mem_bytes 4 (env.ctx + BitVec.ofNat 64 0x60) code (writeWords env.ctx (contextWord vm) 12 s)) fun i _ => ?_)
    (read4_write4_same _ _ _ (by omega))
  unfold answerState
  rw [ArmState.mem_w_eq_mem]

theorem answer_word {k : Nat} (hk : k < 12) : env.field64 (answerState env vm code s) (8 * k) = contextWord vm k := by
  have hc := ctx_fits hw
  have h60 := hw.ctx_add (i := 0x60) (by omega)
  refine Eq.trans (read_congr (by decide) (s := writeWords env.ctx (contextWord vm) 12 s) fun i hi => ?_)
    (read_writeWords env.ctx (contextWord vm) 12 k s hk (by omega))
  unfold answerState
  rw [ArmState.mem_w_eq_mem]
  refine mem_write4_other _ _ _ _ (by omega) ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hw.ctx_add (by omega)]
  omega

theorem answer_holds : CtxHolds env vm (answerState env vm code s) := by
  refine ⟨fun i hi => (answer_word hw (by omega)).trans ?_, (answer_word hw (k := 11) (by decide)).trans rfl⟩
  have key : ∀ k : Fin 11, k.val.toUInt8.toNat = k.val := by decide
  unfold contextWord VmState.getReg
  rw [ite_eq_left hi, key ⟨i, hi⟩]

theorem answer_mapped (hm : GuestMapped ver env L m s) : GuestMapped ver env L m (answerState env vm code s) := by
  refine hm.frame (fun sp hsp a h1 h2 => answer_mem hw ?_) (fun i hi => answer_mem hw ?_)
  · have hd := (hm.owned_sep sp hsp).1
    unfold HostSpan.disjoint HostEnv.ctxSpan at hd
    dsimp only at hd
    omega
  · rw [hw.ctx_add (by omega)]; omega

theorem answer_aapcs (habi : CallAbi env s) : AapcsReturn env s (answerState env vm code s) where
  pc := by rw [answerState, r_of_w_same]
  sp := by rw [answerState, r_of_w_different (by decide), r_of_write_mem_bytes, r_writeWords]
  saved := fun i _ _ => by rw [answerState, r_of_w_different (by simp), r_of_write_mem_bytes, r_writeWords]
  err := by rw [answerState, r_of_w_different (by decide), r_of_write_mem_bytes, r_writeWords, habi.err]
  program := by simp [answerState, w_program, write_mem_bytes_program, writeWords_program]
  frames := fun a h1 h2 => by
    have hd := hw.ctx_stack
    have hs := habi.sp_in
    unfold HostSpan.disjoint HostEnv.ctxSpan at hd
    dsimp only at hd
    exact answer_mem hw (by omega)
  ready := fun h => h.congr hw (fun x hx => answer_mem hw (by have := hw.ready_apart hx; omega))

end

theorem exitCode_ne_zero {c : ExitCode} (h : c ≠ .ok) : c.toUInt32.toBitVec ≠ 0 := by
  cases c <;> first | exact absurd rfl h | decide

/-- Two guests held by the same context agree on `r0..r10` and the meter. -/
theorem holds_agree {vm1 vm2 : VmState} (h1 : CtxHolds env vm1 s) (h2 : CtxHolds env vm2 s) :
    (∀ i, i < 11 → vm1.regs[i]! = vm2.regs[i]!) ∧ vm1.cu = vm2.cu :=
  ⟨fun i hi => UInt64.toBitVec_inj.mp ((h1.1 i hi).symm.trans (h2.1 i hi)), Int64.toBitVec_inj.mp (h1.2.symm.trans h2.2)⟩

theorem holds_of_agree {vm1 vm2 : VmState} (h : CtxHolds env vm1 s) (hr : ∀ i, i < 11 → vm1.regs[i]! = vm2.regs[i]!)
    (hc : vm1.cu = vm2.cu) : CtxHolds env vm2 s :=
  ⟨fun i hi => by rw [← hr i hi]; exact h.1 i hi, by rw [← hc]; exact h.2⟩

/-- What one call of such a host does: a fault is served or refused, a syscall gets the handler's answer. -/
abbrev RegisterCall (ver : Version) (env : HostEnv) (sys : SyscallHandler) (s : ArmState) (g : HostSide) (t : ArmState) (g' : HostSide) : Prop :=
  AapcsReturn env s t ∧
    (∀ L m v width cu, FaultEntry ver env L m v width cu s → FaultResult ver env L m v width cu s t ∧ g' = g) ∧
    (∀ L m v width cu, LoadFaultEntry ver env L m v width cu s → LoadFaultResult ver env L m v width cu s t ∧ g' = g) ∧
    (∀ L vm hash, SyscallEntry ver env L vm hash s → g = .of vm → SyscallResult ver env sys L vm hash t ∧ SideResult sys vm hash g') ∧
    (CanTake ver env s → env.exitCode t = 0)

theorem registerCall_returns (hw : EnvWf env) (hsys : RegisterSyscalls sys) : ∀ {s : ArmState} {g : HostSide},
    (((∃ L m vaddr width cu, FaultEntry ver env L m vaddr width cu s) ∨
      (∃ L m vaddr width cu, LoadFaultEntry ver env L m vaddr width cu s)) ∨
     (∃ L vm hash, SyscallEntry ver env L vm hash s ∧ g = .of vm)) → ∃ t g', RegisterCall ver env sys s g t g' := by
  intro s g h
  -- a state is a store fault, a load fault, or a syscall
  have splitFS : ∀ {L m v width cu L' vm hash} {P : Prop}, FaultEntry ver env L m v width cu s →
      SyscallEntry ver env L' vm hash s → P := fun h1 h2 => absurd (h1.kind.symm.trans h2.kind) (by decide)
  have splitFL : ∀ {L m v width cu L' m' v' width' cu'} {P : Prop}, FaultEntry ver env L m v width cu s →
      LoadFaultEntry ver env L' m' v' width' cu' s → P := fun h1 h2 => absurd (h1.kind.symm.trans h2.kind) (by decide)
  have splitLS : ∀ {L m v width cu L' vm hash} {P : Prop}, LoadFaultEntry ver env L m v width cu s →
      SyscallEntry ver env L' vm hash s → P := fun h1 h2 => absurd (h1.kind.symm.trans h2.kind) (by decide)
  by_cases hc : CanTake ver env s
  · obtain ⟨t, ht⟩ := id hc
    obtain ⟨_, _, _, _, _, he⟩ := ht.fault
    exact ⟨t, g, ht.aapcs hw, fun _ _ _ _ _ he' => ⟨(ht.result hw he').1, rfl⟩,
      fun _ _ _ _ _ hl' => splitFL he hl', fun _ _ _ he' _ => splitFS he he', fun _ => (ht.result hw he).2⟩
  rcases h with (⟨L0, m0, v0, w0, cu0, he0⟩ | ⟨L0, m0, v0, w0, cu0, hl0⟩) | ⟨L0, vm0, hash0, he0, hg⟩
  · refine ⟨refuseState env s, g, refuse_aapcs hw he0.abi, fun L m v width cu he => ?_,
      fun _ _ _ _ _ hl => splitFL he0 hl, fun _ _ _ he' _ => splitFS he0 he', fun h => absurd h hc⟩
    refine ⟨⟨(refuse_field64 hw _ (by decide)).trans he.cu, fun x _ h => refuse_mem hw s (.inl (by omega)), L, rfl, refuse_mapped hw he.mapped, fun h0 => ?_, fun _ => rfl⟩, rfl⟩
    rw [refuse_exit hw] at h0
    exact absurd h0 (by decide)
  · refine ⟨refuseState env s, g, refuse_aapcs hw hl0.abi, fun _ _ _ _ _ he => splitFL he hl0,
      fun L m v width cu hl => ?_, fun _ _ _ he' _ => splitLS hl0 he', fun h => absurd h hc⟩
    refine ⟨⟨(refuse_field64 hw _ (by decide)).trans hl.cu, fun x _ h => refuse_mem hw s (.inl (by omega)), L, rfl, refuse_mapped hw hl.mapped, fun h0 => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩, rfl⟩
    rw [refuse_exit hw] at h0
    exact absurd h0 (by decide)
  · -- every guest this entry state may stand for gets the same answer
    have same : ∀ {L vm hash}, SyscallEntry ver env L vm hash s → SameAnswer (sys hash0 vm0) (sys hash vm) := fun he => by
      obtain ⟨hr, hcu⟩ := holds_agree he0.holds he.holds
      rw [← UInt32.toBitVec_inj.mp (he0.id.symm.trans he.id)]
      exact hsys.visible hash0 vm0 _ hr hcu
    cases ho : sys hash0 vm0 with
    | cont vm' =>
      refine ⟨answerState env vm' 0 s, g, answer_aapcs hw he0.abi, fun _ _ _ _ _ he => splitFS he he0,
        fun _ _ _ _ _ hl => splitLS hl he0, fun L vm hash he hg' => ?_,
        fun h => absurd h hc⟩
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
          refine ⟨answer_exit hw, holds_of_agree (answer_holds hw) hs.1 hs.2, L, ?_, rfl, fun _ => ⟨rfl, rfl, fun _ => ?_⟩⟩
          · rw [hq.1]; exact answer_mapped hw he.mapped
          · rw [hq.1]; exact ⟨rfl, rfl, rfl⟩
        · rw [hv] at h3
          injection h3 with h3
          subst h3
          rw [hg']
          unfold HostSide.of
          rw [hq.2.1, hq.2.2]
    | halt c vm' =>
      refine ⟨answerState env vm' c.toUInt32.toBitVec s, g, answer_aapcs hw he0.abi, fun _ _ _ _ _ he => splitFS he he0,
        fun _ _ _ _ _ hl => splitLS hl he0, fun L vm hash he _ => ?_, fun h => absurd h hc⟩
      have hs := same he
      have hq := hsys.quiet hash vm
      rw [ho] at hs
      cases hv : sys hash vm with
      | cont vm2 => rw [hv] at hs; exact hs.elim
      | halt c2 vm2 =>
        rw [hv] at hs hq
        obtain ⟨rfl, hr, hcu⟩ := hs
        refine ⟨?_, fun vm3 h3 => by rw [hv] at h3; cases h3⟩
        unfold SyscallResult
        rw [hv]
        have hx : env.exitCode (answerState env vm' c.toUInt32.toBitVec s) = c.toUInt32.toBitVec := answer_exit hw
        refine ⟨by rw [hx]; exact exitCode_ne_zero hq.1, fun _ => hx, holds_of_agree (answer_holds hw) hr hcu, L, ?_⟩
        rw [hq.2]
        exact answer_mapped hw he.mapped

/-- A store the guest accepts can be served. -/
theorem takes_served : ∀ (L : HostLayout) (m : GuestMem) (v : UInt64) (width : Nat) (cu : BitVec 64) (u : ArmState), FaultEntry ver env L m v width cu u →
    ∀ L m v width cu, FaultEntry ver env L m v width cu u → GuestStoreOk m v width → CanTake ver env u :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ he hok => canTake_of_ok he hok

/-- **A host for every register-only handler.** -/
def registerHost (ver : Version) (env : HostEnv) (hw : EnvWf env) (hsys : RegisterSyscalls sys)
    (hmem : env.answers = true → MemSyscalls.BuiltinMem sys := by exact fun h => (Bool.false_ne_true h).elim) : HostCallContract ver env sys where
  call := RegisterCall ver env sys
  mem := hmem
  canServe s := ∀ L m v width cu, FaultEntry ver env L m v width cu s → GuestStoreOk m v width → CanTake ver env s
  aapcs h := h.1
  fault_sound h he := h.2.1 _ _ _ _ _ he
  load_sound h he := h.2.2.1 _ _ _ _ _ he
  load_live := fun _ he ok => (he.missed (he.mapped.ext_ok.loadHit ok)).elim
  fault_live h he hok hs := h.2.2.2.2 (hs _ _ _ _ _ he hok)
  sys_sound h he := h.2.2.2.1 _ _ _ he rfl
  returns := registerCall_returns hw hsys

/-- It keeps the promise the store slots ask for. -/
theorem registerHost_serves (ver : Version) (env : HostEnv) (hw : EnvWf env) (hsys : RegisterSyscalls sys)
    (hmem : env.answers = true → MemSyscalls.BuiltinMem sys := by exact fun h => (Bool.false_ne_true h).elim) : ServesFaults (registerHost ver env hw hsys hmem) := takes_served

/-- A handler that continues: it charges one unit, and ends a run that has none. -/
def chargeOne : SyscallHandler := fun _ vm => if vm.cu.toInt < 1 then .halt .outOfCompute { vm with cu := 0 } else .cont { vm with cu := vm.cu - 1 }

theorem chargeOne_goes {hash : UInt32} {vm vm' : VmState} (h : chargeOne hash vm = .cont vm') : 1 ≤ vm.cu.toInt ∧ vm' = { vm with cu := vm.cu - 1 } := by
  unfold chargeOne at h
  split at h <;> cases h
  exact ⟨by omega, rfl⟩

/-- The hosts are not only for handlers that halt, and the handlers are ones the backend admits. -/
theorem chargeOne_admitted : RegisterSyscalls chargeOne ∧ TargetSyscallWf chargeOne := by
  refine ⟨⟨fun _ vm => ?_, fun _ _ _ h hc => ?_⟩, ⟨?_, fun h => ?_, fun _ h => ?_, fun _ h => ?_, fun h => ?_, fun {hash st st'} h hu => ?_⟩⟩
  · unfold chargeOne
    split <;> rename_i h <;> split at h <;> cases h <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨by decide, rfl⟩
  · unfold chargeOne; rw [hc]; split
    · exact ⟨rfl, h, rfl⟩
    · exact ⟨h, rfl⟩
  · intro hash vm vm' hr h
    obtain ⟨-, rfl⟩ := chargeOne_goes h
    exact ⟨hr, rfl, rfl⟩
  · obtain ⟨-, rfl⟩ := chargeOne_goes h; rfl
  · unfold chargeOne at h; split at h <;> cases h; rfl
  · obtain ⟨-, rfl⟩ := chargeOne_goes h; rfl
  · obtain ⟨-, rfl⟩ := chargeOne_goes h; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨h1, rfl⟩ := chargeOne_goes h
    have e : (st.cu - 1).toInt = st.cu.toInt - 1 := by
      rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl]
      have := hu.2
      exact Int.bmod_eq_of_le (by omega) (by omega)
    exact ⟨by show 0 ≤ (st.cu - 1).toInt; omega, by show (st.cu - 1).toInt < 2 ^ 62; have := hu.2; omega⟩

#trjitt_verify_axioms answer_holds
#trjitt_verify_axioms answer_mapped
#trjitt_verify_axioms answer_aapcs
#trjitt_verify_axioms registerHost
#trjitt_verify_axioms registerHost_serves
#trjitt_verify_axioms chargeOne_admitted

end Trjitt.Backend.Arm64SlowMem
