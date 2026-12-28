import Trjitt.Backend.Arm64CallRegSim
import Trjitt.Backend.Arm64SyscallSim

/-!
# Tables read from the ARM64 image

Compiled code reads its fault table and its pc table from the image, as data. `StubHere` and `PcHere`
state what the image holds, once, about `env.image`. `HostReady` says that memory still holds the image,
and every slot, host call and store keeps `HostReady`, so the two give the facts the trap path and the
resolver ask for at any state of a run.

`syscall_ends` and `callReg_ends` are the two traps of the new slots with nothing left about memory but
`HostReady`.
-/

namespace Trjitt.Backend.Arm64Call
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.Arm64ColdStepper (emitArm64FaultTableHelper emitArm64CompactIdxJump)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu)

/-! ## Reading the image -/

/-- `M` holds the image. -/
def ImageIn (env : HostEnv) (M : Memory) : Prop :=
  ∀ x : BitVec 64, env.code.base.toNat ≤ x.toNat → x.toNat < env.code.base.toNat + env.code.len → M x = env.image x

theorem readBytes_congr {n : Nat} {a : BitVec 64} {M M' : Memory} (hn : n < 2 ^ 64)
    (h : ∀ i, i < n → M (a + BitVec.ofNat 64 i) = M' (a + BitVec.ofNat 64 i)) :
    Memory.read_bytes n a M = Memory.read_bytes n a M' := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Memory.getLsbD_read_bytes (by omega), Memory.getLsbD_read_bytes (by omega), h _ (by omega)]

theorem ImageIn.read {env : HostEnv} {M : Memory} (h : ImageIn env M) {n : Nat} {a : BitVec 64} (hn : n < 2 ^ 64)
    (hc : env.code.base.toNat + env.code.len ≤ 2 ^ 64) (h1 : env.code.base.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ env.code.base.toNat + env.code.len) : Memory.read_bytes n a M = Memory.read_bytes n a env.image :=
  readBytes_congr hn fun i hi => h _ (by rw [add_nat (by omega)]; omega) (by rw [add_nat (by omega)]; omega)

theorem EnvWf.code_fits {env : HostEnv} (h : EnvWf env) : env.code.base.toNat + env.code.len ≤ 2 ^ 64 := by
  have := h.code_canon
  unfold HostSpan.canonicalLa48 la48UserLimit at this
  omega

/-- Scratch writes on the native stack do not touch the image. -/
theorem ImageIn.scratch {env : HostEnv} {s : ArmState} (hwf : EnvWf env) (h : HostReady env s) {lo hi : Nat}
    (hlo : env.stack.base.toNat ≤ lo) (hhi : hi ≤ env.stack.base.toNat + env.stack.len) {M : Memory}
    (hM : ∀ a : BitVec 64, a.toNat < lo ∨ hi ≤ a.toNat → M a = s.mem a) : ImageIn env M := fun x h1 h2 => by
  have := (hwf.ready_apart (.inr ⟨h1, h2⟩)).1
  exact (hM x (by omega)).trans (h.image x h1 h2)

/-! ## The pc table -/

/-- The image's pc table at word `jt` has the word `entry tgt` for each of its `n` slots. -/
def PcHere (env : HostEnv) (base : BitVec 64) (jt n : Nat) (entry : Nat → BitVec 32) : Prop :=
  ∀ tgt, tgt < n → PcEntry env.image base jt tgt (entry tgt) ∧
    env.code.base.toNat ≤ (wordAddr base jt + BitVec.ofNat 64 (4 * tgt)).toNat ∧
    (wordAddr base jt + BitVec.ofNat 64 (4 * tgt)).toNat + 4 ≤ env.code.base.toNat + env.code.len

theorem PcHere.at {env : HostEnv} {base : BitVec 64} {jt n : Nat} {entry : Nat → BitVec 32} (h : PcHere env base jt n entry)
    (hwf : EnvWf env) {M : Memory} (hM : ImageIn env M) : ∀ tgt, tgt < n → PcEntry M base jt tgt (entry tgt) := fun tgt ht => by
  obtain ⟨h1, h2, h3⟩ := h tgt ht
  exact (hM.read (by decide) (EnvWf.code_fits hwf) h2 h3).trans h1

/-! ## The fault table -/

/-- What the image holds for one fault: `StubAt`, with the table entry in the image. -/
structure StubHere (base : BitVec 64) (cb : CodeBuf) (offs : Array UInt32) (env : HostEnv) (q iCom : Nat)
    (haltPc refund : Nat) (code : ExitCode) (aux : BitVec 8) : Prop where
  stub : ∃ (bs bh : CodeBuf) (idx helper ft ep : UInt32) (jh jt : Nat),
    CodeBufFixupsWf bs ∧ bs.bytes.size = 4 * q ∧ CodeBufExtends (emitArm64CompactIdxJump bs idx helper) cb ∧
    Link cb offs helper q (measureMovImm64Words idx.toUInt64 + 1) jh 25 ∧
    CodeBufFixupsWf bh ∧ bh.bytes.size = 4 * jh ∧ CodeBufExtends (emitArm64FaultTableHelper bh ft ep) cb ∧
    BranchSite bh cb offs ft jh jt 18 ∧ Link cb offs ep jh 22 iCom 25 ∧
    EntryAt env.image (wordAddr base jt + BitVec.ofNat 64 (8 * idx.toNat)) (BitVec.ofNat 32 haltPc)
      (BitVec.ofNat 16 refund) (BitVec.ofNat 8 code.toUInt32.toNat) aux ∧
    env.code.base.toNat ≤ (wordAddr base jt + BitVec.ofNat 64 (8 * idx.toNat)).toNat ∧
    (wordAddr base jt + BitVec.ofNat 64 (8 * idx.toNat)).toNat + 8 ≤ env.code.base.toNat + env.code.len

/-- **At any memory that holds the image.** -/
theorem StubHere.at {base : BitVec 64} {cb : CodeBuf} {offs : Array UInt32} {env : HostEnv} {q iCom haltPc refund : Nat}
    {code : ExitCode} {aux : BitVec 8} (h : StubHere base cb offs env q iCom haltPc refund code aux) (hwf : EnvWf env)
    {M : Memory} (hM : ImageIn env M) : StubAt base cb offs env.ctx M q iCom haltPc refund code aux := by
  obtain ⟨bs, bh, idx, helper, ft, ep, jh, jt, w1, p1, x1, L1, w2, p2, x2, site, L2, ⟨e1, e2, e3, e4⟩, h1, h2⟩ := h.stub
  have hf := EnvWf.code_fits hwf
  have hd := hwf.ctx_code
  unfold HostSpan.disjoint HostEnv.ctxSpan at hd
  dsimp only at hd
  generalize hA : wordAddr base jt + BitVec.ofNat 64 (8 * idx.toNat) = A at *
  have a4 : (A + 4#64).toNat = A.toNat + 4 := add_nat (i := 4) (by omega)
  have a6 : (A + 6#64).toNat = A.toNat + 6 := add_nat (i := 6) (by omega)
  have a7 : (A + 7#64).toNat = A.toNat + 7 := add_nat (i := 7) (by omega)
  refine ⟨⟨bs, bh, idx, helper, ft, ep, jh, jt, w1, p1, x1, L1, w2, p2, x2, site, L2, ?_, by rw [hA]; omega, by rw [hA]; omega⟩⟩
  rw [hA]
  exact ⟨(hM.read (by decide) hf (by omega) (by omega)).trans e1, (hM.read (by decide) hf (by omega) (by omega)).trans e2,
    (hM.read (by decide) hf (by omega) (by omega)).trans e3, (hM.read (by decide) hf (by omega) (by omega)).trans e4⟩

/-! ## The new slots' traps, up to the C caller -/

section
variable {base : BitVec 64} {cb bCom : CodeBuf} {offs : Array UInt32} {iCom n q : Nat} {s : ArmState}
  {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {arena : NativeArena} {env : HostEnv}
  {fixed calls : Bool} {fb sp ra : BitVec 64} {ret : Stk}

local notation "img" => applyArm64Fixups cb offs

theorem MemInv.ready {ver : Version} (I : MemInv ver arena env fixed calls fb ret st s) : HostReady env s := by
  obtain ⟨_, _, h⟩ := I.mapped
  exact h.ready

/-- **A syscall whose handler halts returns to the C caller** with the handler's registers and meter, and with
    its exit code, or for `syscallAbort` some nonzero one. -/
theorem syscall_ends (H : HostCallContract ir.version env sys) {hash : UInt32} {next : Nat} {code : ExitCode} {vm' : VmState}
    (O : SyscallOutcome H base img ir arena fixed calls fb ret st s hash next q) (hs : sys hash (syscallVm st) = .halt code vm')
    (E : Epilogue bCom cb iCom) (S : StubHere base cb offs env q iCom st.vm.pc 0 .syscallAbort 0#8) (hwf : EnvWf env)
    (hpc32 : st.vm.pc < 2 ^ 32) (hfb : fb.toNat + 192 ≤ env.stack.base.toNat + env.stack.len) (C : Caller env.ctx sp ra fb s.mem) :
    stepPackedIr ir sys st = .halt code { vm' with pc := st.vm.pc } ∧
    ∃ k t g' ec, StepN (oracleMachine H) k (s, .of st.vm) (t, g') ∧
      HaltWord env.ctx sp ra ec { vm' with pc := st.vm.pc } t ∧ ec ≠ 0 ∧
      (code ≠ .syscallAbort → haltRel env.ctx sp ra code { vm' with pc := st.vm.pc } t) := by
  unfold SyscallOutcome at O
  rw [hs] at O
  obtain ⟨hg, k, t, g', hk, hb, hat, hx, hf, hec, hcode, hr, above⟩ := O
  have Ct : Caller env.ctx sp ra fb t.mem := by
    refine { C with link := ?_ }
    rw [← read_state, read_congr (s := s) (by decide) (fun k hk => above _ ?_ ?_), read_state]
    · exact C.link
    all_goals
      have := C.fbHi
      rw [show (176#64 : BitVec 64) = BitVec.ofNat 64 176 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, add_nat (by omega)]
      omega
  obtain ⟨k', u, hk', hh⟩ := syscall_halt E hb hat hx hf hpc32 (S.at hwf hr.image) Ct
  refine ⟨hg, _, u, g', _, hk.trans (stepN_oracle H g' hk'), hh, hec, fun hc => ?_⟩
  have e : read_mem_bytes 4 (env.ctx + 96#64) t = code.toUInt32.toBitVec := hcode hc
  rw [e] at hh
  exact hh

/-- **A `callx` that traps returns to the C caller.** -/
theorem callReg_ends {ver : Version} {code : ExitCode} {vm' : VmState} {aux : BitVec 8} (E : Epilogue bCom cb iCom)
    (T : CallTrap base img ir sys st s code vm' n q) (S : StubHere base cb offs env q iCom vm'.pc n code aux)
    (hcode : code ≠ .syscallAbort) (hn : n < 65536) (hpc : vm'.pc < 2 ^ 32)
    (I : MemInv ver arena env fixed calls fb ret st s) (C : Caller env.ctx sp ra fb s.mem) :
    stepPackedIr ir sys st = .halt code vm' ∧ ∃ k t, StepN arm64HostMachine k s t ∧ haltRel env.ctx sp ra code vm' t := by
  have hsr := I.stackRoom
  have htp := I.site.top
  exact callReg_halt E T (fun M hM => S.at I.site.wf (ImageIn.scratch I.site.wf (MemInv.ready I) (by omega) (by omega) hM))
    hcode hn hpc (I.inv.ctx.1.trans I.site.ctx) I.inv.fp hsr.2 C

/-- The pc table as `callReg_slot` asks for it. -/
theorem pcTable_ready {ver : Version} {jt N : Nat} {entry : Nat → BitVec 32} (h : PcHere env base jt N entry)
    (I : MemInv ver arena env fixed calls fb ret st s) : ∀ tgt, tgt < N → ∀ M : Memory,
      (∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 64 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat → M a = s.mem a) →
      PcEntry M base jt tgt (entry tgt) := fun tgt ht M hM => by
  have hsr := I.stackRoom
  have htp := I.site.top
  exact h.at I.site.wf (ImageIn.scratch I.site.wf (MemInv.ready I) (by omega) (by omega) hM) tgt ht

end

#trjitt_verify_axioms ImageIn.read
#trjitt_verify_axioms PcHere.at
#trjitt_verify_axioms StubHere.at
#trjitt_verify_axioms syscall_ends
#trjitt_verify_axioms callReg_ends
#trjitt_verify_axioms pcTable_ready

end Trjitt.Backend.Arm64Call
