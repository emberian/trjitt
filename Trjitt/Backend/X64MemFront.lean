import Trjitt.Backend.X64MemHandler

/-!
# The routine as one step of the handler

`mem_run`: called with a hash and the registers of a guest state, the routine either refuses, or
it has done what the handler does: the handler continues, and the host holds its guest state.
-/

namespace Trjitt.Backend.X64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec Trjitt.Emit.MemAndCallSim Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Stepper Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64MemFill
open Trjitt.SvmSyscalls

section
variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout}
  {s0 s : State} {hp top J : Nat} {img : ByteArray} {res : Bool → Nat} {k : Nat} {g : Gprs}

/-- The hashes the routine answers. -/
def memHashes : List UInt32 := [SYS_SOL_MEMCPY, SYS_SOL_MEMCMP, SYS_SOL_MEMSET, SYS_SOL_MEMMOVE]

/-- Where the code of a hash starts. -/
def startAt (hash : UInt32) : Nat :=
  if hash = SYS_SOL_MEMCPY then 48 else if hash = SYS_SOL_MEMCMP then 539 else if hash = SYS_SOL_MEMSET then 904
  else if hash = SYS_SOL_MEMMOVE then 48 else 1643

theorem hash_test (hash v : UInt32) : (((hash.toBitVec.setWidth 64).setWidth 32) == (Int32.ofUInt32 v).toBitVec) = decide (hash = v) := by
  rw [show (hash.toBitVec.setWidth 64).setWidth 32 = hash.toBitVec by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := hash.toBitVec.isLt; omega]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => UInt32.eq_of_toBitVec_eq h, fun h => by rw [h]; rfl⟩

/-- Memory and registers as at entry. -/
abbrev Still (s0 : State) : ZellicX86.Memory → VecRegs → Prop := fun mem _ => mem = s0.proc.mm.mem

theorem still_code (P : Placed prof ver env img J res s0) : Code prof s0 (Addr.add env.code.base J) (Still s0) := by
  intro s k g o bs h hi
  obtain ⟨mem, vec, cf, zf, is, hm⟩ := h
  rw [addr_add_add]
  refine bytesAt_of_sliceAt_x64 (fun i hi' => ?_) (P.code hi)
  obtain ⟨h1, h2, h3⟩ := P.loaded i hi'
  exact ⟨h1, by rw [is.mem, is.pkru, hm]; exact h2, by rw [is.mem, hm]; exact h3⟩

/-- `cmp eax, v; jcc kt`. -/
theorem At.hash (C : Code prof s0 (Addr.add env.code.base J) (Still s0)) {hash : UInt32} (v : UInt32) (cc : X64Cond) (kt : Nat)
    (hax : g.get rax = hash.toBitVec.setWidth 64) (h : At s0 (Addr.add env.code.base J) (Still s0) k g s)
    (c : Ins k (alu32ri32 .cmp rax (Int32.ofUInt32 v))) (hl : (alu32ri32 .cmp rax (Int32.ofUInt32 v)).length = 6)
    (cj : Ins (k + 6) (jccRel32 cc (toward (k + 12) kt)))
    (hd : BitVec.ofNat 64 (k + 12) + (toward (k + 12) kt).toBitVec.signExtend 64 = BitVec.ofNat 64 kt) (hcan : Addr.canonical prof.feat.la57 ((Addr.add env.code.base J).add kt) = true) (hcc : ccTracked cc = true) :
    ExecSteps prof 2 s (At s0 (Addr.add env.code.base J) (Still s0)
      (if ccVal cc (decide (((g.get rax).setWidth 32).toNat < (Int32.ofUInt32 v).toBitVec.toNat)) (decide (hash = v)) then kt else k + 12) g) :=
  h.brTo C cc kt (k1 := k + 6) (fun mem vec cf zf is _ => by
    have t := K.cmp32ri is rax (Int32.ofUInt32 v) _ (C h c) rfl
    rw [hl] at t
    have e := hash_test hash v
    rw [← hax] at e
    rw [e] at t
    exact t) cj hd hcan hcc

theorem place_canon (P : Placed prof ver env img J res s0) (hc : env.code.canonicalLa48) {o : Nat} (h : J + o < img.size) :
    Addr.canonical prof.feat.la57 ((Addr.add env.code.base J).add o) = true := by
  rw [addr_add_add]
  exact HostSpan.canonicalLa48_implies_x86_canonical hc prof.feat.la57 (Nat.lt_of_lt_of_le h P.fits)

/-- **The dispatch**: the routine is at the code of the hash, or behind its last instruction. -/
theorem dispatch_run (P : Placed prof ver env img J res s0) (hc : env.code.canonicalLa48) {hash : UInt32}
    (hax : s0.cpu.gpr.get rax = hash.toBitVec.setWidth 64) (h0 : At s0 (Addr.add env.code.base J) (Still s0) 0 s0.cpu.gpr s0) :
    ExecReach prof s0 (At s0 (Addr.add env.code.base J) (Still s0) (startAt hash) s0.cpu.gpr) := by
  have C : Code prof s0 (Addr.add env.code.base J) (Still s0) := still_code P
  have can : ∀ {o}, o ≤ 1643 → Addr.canonical prof.feat.la57 ((Addr.add env.code.base J).add o) = true := fun h =>
    place_canon P hc (by have := P.after; omega)
  unfold startAt
  refine ExecReach.trans (ExecReach.of_steps (At.hash C SYS_SOL_MEMCPY .e 48 hax h0 (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (can (by omega)) rfl)) fun s1 h1 => ?_
  by_cases c1 : hash = SYS_SOL_MEMCPY
  · simp only [ccVal, c1, decide_true, ↓reduceIte] at h1 ⊢; exact ExecReach.refl h1
  simp only [ccVal, c1, decide_false, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
  refine ExecReach.trans (ExecReach.of_steps (At.hash C SYS_SOL_MEMCMP .e 539 hax h1 (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (can (by omega)) rfl)) fun s2 h2 => ?_
  by_cases c2 : hash = SYS_SOL_MEMCMP
  · simp only [ccVal, c2, decide_true, ↓reduceIte] at h2 ⊢; exact ExecReach.refl h2
  simp only [ccVal, c2, decide_false, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
  refine ExecReach.trans (ExecReach.of_steps (At.hash C SYS_SOL_MEMSET .e 904 hax h2 (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (can (by omega)) rfl)) fun s3 h3 => ?_
  by_cases c3 : hash = SYS_SOL_MEMSET
  · simp only [ccVal, c3, decide_true, ↓reduceIte] at h3 ⊢; exact ExecReach.refl h3
  simp only [ccVal, c3, decide_false, Bool.false_eq_true, ↓reduceIte] at h3 ⊢
  refine ExecReach.trans (ExecReach.of_steps (At.hash C SYS_SOL_MEMMOVE .ne 1643 hax h3 (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (can (by omega)) rfl)) fun s4 h4 => ?_
  by_cases c4 : hash = SYS_SOL_MEMMOVE
  · simp only [ccVal, c4, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4 ⊢; exact ExecReach.refl h4
  · simp only [ccVal, c4, decide_false, Bool.not_false, ↓reduceIte] at h4 ⊢; exact ExecReach.refl h4

/-- The routine did the handler's work. -/
def Served (prof : Profile) (ver : Version) (env : HostEnv) (HL : HostLayout) (c : SyscallCfg) (hash : UInt32) (vm : VmState) (s0 : State) (hp : Nat) (s' : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  hash ∈ memHashes ∧ ∃ m' sC D n va, solanaBuiltinSyscallHandler c hash vm = .cont (answer vm m') ∧ GuestMapped ver prof.feat env HL m' s' ∧
    EnvOk prof.feat env sC ∧ GuestMapped ver prof.feat env HL vm.mem sC ∧ Trjitt.Backend.X64OpSimMem.WinPtr HL vm.mem va n true D ∧
    Answered env s0 hp sC D n (fun i => s'.proc.mm.mem.readByte (D.add i)) s' ∧
    m'.extRegions.size = vm.mem.extRegions.size ∧
    ∀ i, i < vm.mem.extRegions.size → (m'.extRegions[i]!).data.size = (vm.mem.extRegions[i]!).data.size

theorem mem_run {arch : X64Arch} {sys : SyscallHandler}
    {H : HostCallContract ver arch.profile env sys} {tl : Nat}
    {c : SyscallCfg} {vm : VmState} {hash : UInt32}
    (hc : c.vm = cfg) (hg : cfg.enableStackFrameGaps = false)
    (LP : LazyPlaced arch H cfg img J res tl s0)
    (hE : ProbeEntry ver cfg arch.profile.feat env HL vm.mem s0 hp top)
    (hR : LazyReady arch.profile env HL vm.mem hp s0)
    (hrip : s0.cpu.rip = Addr.add env.code.base J) (hax : s0.cpu.gpr.get rax = hash.toBitVec.setWidth 64)
    (h1 : s0.cpu.gpr.get rdi = (vm.getReg 1).toBitVec) (h2 : s0.cpu.gpr.get rsi = (vm.getReg 2).toBitVec)
    (h3 : s0.cpu.gpr.get r8 = (vm.getReg 3).toBitVec) (h4 : s0.cpu.gpr.get r9 = (vm.getReg 4).toBitVec)
    (h15 : s0.cpu.gpr.get r15 = vm.cu.toBitVec) (hcu : 0 ≤ vm.cu.toInt) :
    X64Arch.OReach arch H s0 (fun s' => ∃ HL' s0',
      Rebased arch.profile ver cfg env img HL vm.mem hp top s0 HL' s0' ∧
      (Refused env J s0' hp s' ∨ Served arch.profile ver env HL' c hash vm s0' hp s')) := by
  have P := LP.toPlaced
  have R0 := Rebased.refl hE hR P.loaded
  have lift := fun {t : State} {Q : State → Prop} (h : ExecReach arch.profile t Q) =>
    X64OpSimSlow.oreach_of_exec (a := arch) (H := H) h
  have h0 : At s0 (Addr.add env.code.base J) (Still s0) 0 s0.cpu.gpr s0 :=
    ⟨_, _, _, _, ⟨by rw [addr_add_zero]; exact hrip, rfl, rfl, rfl, rfl, rfl, hE.tf, hE.ac, rfl, rfl, hE.shstk⟩, rfl⟩
  refine X64Arch.OReach.trans (lift (dispatch_run P hE.env_ok.code_canon hax h0)) fun s1 a1 => ?_
  obtain ⟨mem, vec, cf, zf, is, hm⟩ := a1
  subst hm
  have h3' : s0.cpu.gpr.get r8 = BitVec.ofNat 64 (vm.getReg 3).toNat := h3.trans (ofNat_toNat _).symm
  have hn := (vm.getReg 3).toNat_lt
  unfold startAt at is
  by_cases c1 : hash = SYS_SOL_MEMCPY
  · subst c1
    simp only [↓reduceIte] at is
    refine (copy_whole LP hE hR h1 h2 h3' hn ⟨vec, cf, zf, is⟩).mono ?_
    rintro s' ⟨HL', s0', hReb, h⟩
    refine ⟨HL', s0', hReb, h.imp id fun h => ?_⟩
    have h15' : s0'.cpu.gpr.get r15 = vm.cu.toBitVec := by rw [hReb.cpu]; exact h15
    obtain ⟨m', q1, q2, sC, D, q3, q4, q5, ⟨va, q6⟩, q7, q8⟩ := copied_sys hc hg (.inl rfl) hcu h15' rfl h
    exact ⟨by decide, m', sC, D, _, va, q1, q2, q3, q5, q6, q4, q7, q8⟩
  simp only [c1, ↓reduceIte] at is
  by_cases c2 : hash = SYS_SOL_MEMCMP
  · subst c2
    simp only [↓reduceIte] at is
    refine (cmp_whole LP hE hR h1 h2 h4 h3' hn ⟨vec, cf, zf, is⟩).mono ?_
    rintro s' ⟨HL', s0', hReb, h⟩
    refine ⟨HL', s0', hReb, h.imp id fun h => ?_⟩
    have h15' : s0'.cpu.gpr.get r15 = vm.cu.toBitVec := by rw [hReb.cpu]; exact h15
    obtain ⟨m', q1, q2, sC, D, q3, q4, q5, ⟨va, q6⟩, q7, q8⟩ := differed_sys hc hg hcu h15' rfl h
    exact ⟨by decide, m', sC, D, _, va, q1, q2, q3, q5, q6, q4, q7, q8⟩
  simp only [c2, ↓reduceIte] at is
  by_cases c3 : hash = SYS_SOL_MEMSET
  · subst c3
    simp only [↓reduceIte] at is
    refine (lift (set_whole P hE h1 h2 h3' hn ⟨vec, cf, zf, is⟩)).mono fun s' h =>
      ⟨HL, s0, R0, h.imp id fun h => ?_⟩
    obtain ⟨m', q1, q2, sC, D, q3, q4, q5, ⟨va, q6⟩, q7, q8⟩ := set_sys hc hg hcu h15 rfl h
    exact ⟨by decide, m', sC, D, _, va, q1, q2, q3, q5, q6, q4, q7, q8⟩
  simp only [c3, ↓reduceIte] at is
  by_cases c4 : hash = SYS_SOL_MEMMOVE
  · subst c4
    simp only [↓reduceIte] at is
    refine (copy_whole LP hE hR h1 h2 h3' hn ⟨vec, cf, zf, is⟩).mono ?_
    rintro s' ⟨HL', s0', hReb, h⟩
    refine ⟨HL', s0', hReb, h.imp id fun h => ?_⟩
    have h15' : s0'.cpu.gpr.get r15 = vm.cu.toBitVec := by rw [hReb.cpu]; exact h15
    obtain ⟨m', q1, q2, sC, D, q3, q4, q5, ⟨va, q6⟩, q7, q8⟩ := copied_sys hc hg (.inr rfl) hcu h15' rfl h
    exact ⟨by decide, m', sC, D, _, va, q1, q2, q3, q5, q6, q4, q7, q8⟩
  · simp only [c4, ↓reduceIte] at is
    rw [addr_add_add] at is
    exact X64Arch.OReach.refl ⟨HL, s0, R0,
      .inl ⟨_, _, _, _, _, is, Keep.refl _ _, MemFrame.refl hE.env_ok.noalias⟩⟩

end

#trjitt_verify_axioms mem_run

end Trjitt.Backend.X64MemRoutine
