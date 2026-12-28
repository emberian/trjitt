import Trjitt.Backend.X64MemLook
import Trjitt.Backend.X64MemSet
import Trjitt.Backend.X64MemCmp

/-!
# How the routine starts and ends

`enter_run`: from the first instruction of a call's code, the registers a refusal needs are saved
and the length and the meter are in range, or the routine refuses. `refuse_run`: a refusal puts
back every guest register, the hash and the pc, and stands at the trampoline. `leave_run`: an
answer charges the base charge, clears `r0` and returns to the call site.
-/

namespace Trjitt.Backend.X64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64CallKit

section
variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout} {m : GuestMem}
  {s0 s : State} {hp top J n : Nat} {img : ByteArray} {res : Bool → Nat} {x c b : BitVec 64} {k : Nat} {g : Gprs}

/-- The routine refused: it stands at the trampoline with every register but `rdx` as at entry. -/
def Refused (env : HostEnv) (J : Nat) (s0 : State) (hp : Nat) (s' : State) : Prop :=
  ∃ g' mem vec cf zf, Is s0.cpu.pkru s0.cpu.rflags.df s' ⟨Addr.add env.code.base (J + 1643), g', mem, vec, cf, zf⟩ ∧
    Keep [rdx] s0.cpu.gpr g' ∧ MemFrame (FastW env hp) s0.proc.mm.mem mem

theorem At.clear {e : Addr} {M : ZellicX86.Memory → VecRegs → Prop} (C : Code prof s0 e M) (h : At s0 e M k g s) (r : X64Reg)
    (ci : Ins k (alu32rr .xor r r)) : ExecSteps prof 1 s (At s0 e M (k + (alu32rr .xor r r).length) (g.set r 0)) :=
  h.reg fun _ _ _ _ is _ => (K.xor32rr is r r _ (C h ci) rfl).mono fun _ h' => ⟨_, _, by rw [xor_self_zext] at h'; exact h'⟩

/-- The code of `enter` at `k`. -/
structure EnterAt (k : Nat) : Prop where
  i1 : Ins k (push64 rax)
  i2 : Ins (k + 1) (movqXmmFromGprBytes 1 rcx)
  i3 : Ins (k + 6) (movqXmmFromGprBytes 2 rbx)
  i4 : Ins (k + 11) (mov64rm rcx rsp 64)
  i5 : Ins (k + 16) (alu64ri32 .cmp r15 memUnits)
  j5 : Ins (k + 20) (jccRel32 .b (toward (k + 26) 1288))
  d5 : BitVec.ofNat 64 (k + 26) + (toward (k + 26) 1288).toBitVec.signExtend 64 = BitVec.ofNat 64 1288
  i6 : Ins (k + 26) (alu64ri32 .cmp r8 memLimit)
  j6 : Ins (k + 33) (jccRel32 .ae (toward (k + 39) 1288))
  d6 : BitVec.ofNat 64 (k + 39) + (toward (k + 39) 1288).toBitVec.signExtend 64 = BitVec.ofNat 64 1288

/-- The registers of a run that has entered: those of the entry but `rax`, `rcx`, `rdx`, `rbx`, with the hash pushed. -/
def Entered (env : HostEnv) (s0 : State) (hp : Nat) (g : Gprs) : Prop :=
  Keep [rax, rcx, rdx, rbx, rsp] s0.cpu.gpr g ∧ g.get rsp = Addr.add env.stack.base (hp - 8)

/-- What the routine keeps while it looks, from its own entry. -/
abbrev Looks (env : HostEnv) (s0 : State) (hp : Nat) : ZellicX86.Memory → VecRegs → Prop :=
  Looking env s0 hp (s0.cpu.gpr.get rax) (s0.cpu.gpr.get rcx) (s0.cpu.gpr.get rbx)

theorem enter_run (P : Placed prof ver env img J res s0) (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top) (L : EnterAt k)
    (h0 : ∃ vec cf zf, Is s0.cpu.pkru s0.cpu.rflags.df s ⟨Addr.add (Addr.add env.code.base J) k, s0.cpu.gpr, s0.proc.mm.mem, vec, cf, zf⟩) :
    ExecReach prof s (fun s' => ∃ g', Entered env s0 hp g' ∧
      ((At s0 (Addr.add env.code.base J) (Looks env s0 hp) (k + 39) g' s' ∧ g'.get rcx = Addr.add env.stack.base top ∧
          10 ≤ (s0.cpu.gpr.get r15).toNat ∧ (s0.cpu.gpr.get r8).toNat < 2750) ∨
        At s0 (Addr.add env.code.base J) (Looks env s0 hp) 1288 g' s')) := by
  obtain ⟨vec, cf, zf, is0⟩ := h0
  have henv := hE.env_ok
  have hbel := hE.below
  have htop := hE.topIn
  have hroom := hE.room
  have bytes : ∀ {s1 : State} {o bs}, s1.cpu.pkru = s0.cpu.pkru → MemFrame (FastW env hp) s0.proc.mm.mem s1.proc.mm.mem → Ins o bs →
      BytesAt prof.feat s1 (Addr.add (Addr.add env.code.base J) o) bs := fun hpk hf hi => by
    rw [addr_add_add]
    exact bytesAt_of_sliceAt_x64 (loaded_of_frame (hi := hp) henv (by omega) P.fits hpk hf P.loaded) (P.code hi)
  have fr0 : MemFrame (FastW env hp) s0.proc.mm.mem s.proc.mm.mem := by rw [is0.mem]; exact MemFrame.refl henv.noalias
  have hw : X86SpanPerm prof.feat s env.stack .write := by
    intro i hi
    obtain ⟨h1, h2⟩ := henv.stack_write i hi
    exact ⟨h1, by rw [is0.mem, is0.pkru]; exact h2⟩
  refine ExecReach.trans (ExecReach.of_steps (K.push64 is0 rax (k + 1) env.stack (hp - 8) (bytes is0.pkru fr0 L.i1) hw (by omega)
    (by rw [show hp - 8 + 8 = hp by omega]; exact hE.rsp) rfl)) fun s1 is1 => ?_
  have fr1 : MemFrame (FastW env hp) s0.proc.mm.mem s1.proc.mm.mem := by
    rw [is1.mem]
    exact (MemFrame.refl henv.noalias).wr64 _ _ fun i hi => Or.inl (stackBelow_push henv (by omega) (by omega) i hi)
  have hx : rd64 s1.proc.mm.mem (Addr.add env.stack.base (hp - 8)) = s0.cpu.gpr.get rax := by
    rw [is1.mem]
    have hcan := henv.stack_canon
    have := span_add_toNat henv.stack_canon (i := hp - 8) (by omega)
    unfold HostSpan.canonicalLa48 la48UserLimit at hcan
    have hm := mapped_of_spanPerm hw (o := hp - 8) (n := 8) (by omega)
    rw [is0.mem] at hm
    exact rd64_wr64_same henv.noalias (by rw [this]; omega) hm
  refine ExecReach.trans (ExecReach.of_steps (K.movqXmmFromGpr is1 1 rcx (k + 6) (bytes is1.pkru fr1 L.i2) rfl)) fun s2 is2 => ?_
  have em2 : s2.proc.mm.mem = s1.proc.mm.mem := is2.mem.trans is1.mem.symm
  refine ExecReach.trans (ExecReach.of_steps (K.movqXmmFromGpr is2 2 rbx (k + 11) (bytes is2.pkru (by rw [em2]; exact fr1) L.i3) rfl)) fun s3 is3 => ?_
  have h3 : At s0 (Addr.add env.code.base J) (Looks env s0 hp) (k + 11) (s0.cpu.gpr.set rsp (Addr.add env.stack.base (hp - 8))) s3 := by
    refine ⟨_, _, _, _, is3, by have := fr1; rw [is1.mem] at this; exact this, by have := hx; rw [is1.mem] at this; exact this, ?_, ?_⟩
    · rw [zmm_ne _ _ _ (by decide)]
      exact (zmm_lo _ 1 _).trans (gprs_get_set_ne _ (by decide) _)
    · exact (zmm_lo _ 2 _).trans (gprs_get_set_ne _ (by decide) _)
  have C : Code prof s0 (Addr.add env.code.base J) (Looks env s0 hp) := placed_code P hE
  refine ExecReach.trans (ExecReach.of_steps (h3.loadStk P hE rcx rsp 64 (hp + 56) _ (by omega) (by omega)
    (by rw [gprs_get_set_self]; exact addr_up (c := 64) (by decide +kernel) (by omega)) hE.entry L.i4)) fun s4 h4 => ?_
  replace h4 := h4.cast (k' := k + 16) (by rw [show (mov64rm rcx rsp 64).length = 5 from rfl]) rfl
  have K4 : Entered env s0 hp ((s0.cpu.gpr.set rsp (Addr.add env.stack.base (hp - 8))).set rcx (Addr.add env.stack.base top)) := by
    refine ⟨keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp), ?_⟩
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]
  have c4 := gprs_get_set_self (s0.cpu.gpr.set rsp (Addr.add env.stack.base (hp - 8))) rcx (Addr.add env.stack.base top)
  generalize (s0.cpu.gpr.set rsp (Addr.add env.stack.base (hp - 8))).set rcx (Addr.add env.stack.base top) = g4 at h4 K4 c4
  have lo : ∀ r : X64Reg, r ∉ [rax, rcx, rdx, rbx, rsp] → g4.get r = s0.cpu.gpr.get r := K4.1
  have t5 := h4.cmpri C r15 memUnits .b 1288 L.i5 L.j5 L.d5 (by decide +kernel) rfl
  refine ExecReach.trans (ExecReach.of_steps t5) fun s5 h5 => ?_
  rw [lo r15 (by decide), show (memUnits.toBitVec.signExtend 64).toNat = 10 by decide +kernel] at h5
  by_cases u : (s0.cpu.gpr.get r15).toNat < 10
  · simp only [ccVal, u, decide_true, ↓reduceIte] at h5
    exact ExecReach.refl ⟨g4, K4, .inr h5⟩
  simp only [ccVal, u, decide_false, Bool.false_eq_true, ↓reduceIte] at h5
  have t6 := At.cmpri C (k := k + 26) h5 r8 memLimit .ae 1288 L.i6 L.j6 L.d6 (by decide +kernel) rfl
  refine ExecReach.trans (ExecReach.of_steps t6) fun s6 h6 => ?_
  rw [lo r8 (by decide), show (memLimit.toBitVec.signExtend 64).toNat = 2750 by decide +kernel] at h6
  by_cases w : (s0.cpu.gpr.get r8).toNat < 2750
  · simp only [ccVal, w, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h6
    exact ExecReach.refl ⟨g4, K4, .inl ⟨h6, c4, by omega, w⟩⟩
  · simp only [ccVal, w, decide_false, Bool.not_false, ↓reduceIte] at h6
    exact ExecReach.refl ⟨g4, K4, .inr h6⟩

theorem refuse_run (P : Placed prof ver env img J res s0) (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (hg : Entered env s0 hp g) (h0 : At s0 (Addr.add env.code.base J) (Looks env s0 hp) 1288 g s) :
    ExecReach prof s (Refused env J s0 hp) := by
  have C : Code prof s0 (Addr.add env.code.base J) (Looks env s0 hp) := placed_code P hE
  have hbel := hE.below
  have htop := hE.topIn
  have hroom := hE.room
  refine ExecReach.trans (ExecReach.of_steps (h0.reg (k' := 1293) (g' := g.set rcx (s0.cpu.gpr.get rcx)) fun mem vec cf zf is hM => ?_)) fun s1 h1 => ?_
  · refine (K.movqGprFromXmm is rcx 1 1293 (C h0 (by decide +kernel)) rfl).mono fun _ h' => ⟨cf, zf, ?_⟩
    rw [show ((vec.zmm (xmmOf (1 : Fin 16).val)).setWidth 64) = s0.cpu.gpr.get rcx from hM.2.2.1] at h'
    exact h'
  refine ExecReach.trans (ExecReach.of_steps (h1.reg (k' := 1298) (g' := (g.set rcx (s0.cpu.gpr.get rcx)).set rbx (s0.cpu.gpr.get rbx)) fun mem vec cf zf is hM => ?_)) fun s2 h2 => ?_
  · refine (K.movqGprFromXmm is rbx 2 1298 (C h1 (by decide +kernel)) rfl).mono fun _ h' => ⟨cf, zf, ?_⟩
    rw [show ((vec.zmm (xmmOf (2 : Fin 16).val)).setWidth 64) = s0.cpu.gpr.get rbx from hM.2.2.2] at h'
    exact h'
  have p := at_perm h2 hE.env_ok.stack_read
  have cd := C h2 (o := 1298) (bs := pop64 rax) (by decide +kernel)
  obtain ⟨mem, vec, cf, zf, is, fr, hx, -, -⟩ := h2
  have hsp : ((g.set rcx (s0.cpu.gpr.get rcx)).set rbx (s0.cpu.gpr.get rbx)).get rsp = Addr.add env.stack.base (hp - 8) := by
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]; exact hg.2
  refine ExecReach.trans (ExecReach.of_steps (K.pop64 is rax 1299 env.stack (hp - 8) cd p (by omega) hsp rfl)) fun s3 is3 => ?_
  rw [hx, show hp - 8 + 8 = hp by omega] at is3
  have cj : BytesAt prof.feat s3 (Addr.add (Addr.add env.code.base J) 1299)
      (jmpRel32 (toward 1304 1643)) := by
    rw [addr_add_add]
    exact bytesAt_of_sliceAt_x64
      (loaded_of_frame (hi := hp) hE.env_ok (by omega) P.fits is3.pkru (by rw [is3.mem]; exact fr) P.loaded)
      (P.code (by decide +kernel))
  have hcan9 : Addr.canonical prof.feat.la57 (Addr.add (Addr.add env.code.base J) 1643) = true := by
    rw [addr_add_add]
    exact HostSpan.canonicalLa48_implies_x86_canonical hE.env_ok.code_canon prof.feat.la57
      (Nat.lt_of_lt_of_le P.after P.fits)
  refine ExecReach.of_steps ((K.jmp32 is3 _ 1304 1643 cj (disp_exact _ (by decide +kernel))
    hcan9 rfl).mono fun s4 is4 => ?_)
  rw [addr_add_add] at is4
  refine ⟨_, mem, vec, cf, zf, is4, fun r hr => ?_, fr⟩
  by_cases e1 : r = rax
  · subst e1; exact gprs_get_set_self _ _ _
  rw [gprs_get_set_ne _ (Ne.symm e1)]
  by_cases e2 : r = rsp
  · subst e2; exact (gprs_get_set_self _ _ _).trans hE.rsp.symm
  rw [gprs_get_set_ne _ (Ne.symm e2)]
  by_cases e3 : r = rbx
  · subst e3; exact gprs_get_set_self _ _ _
  rw [gprs_get_set_ne _ (Ne.symm e3)]
  by_cases e4 : r = rcx
  · subst e4; exact gprs_get_set_self _ _ _
  rw [gprs_get_set_ne _ (Ne.symm e4)]
  exact hg.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hr ⊢; exact ⟨e1, e4, hr, e3, e2⟩)

end

#trjitt_verify_axioms enter_run
#trjitt_verify_axioms refuse_run

end Trjitt.Backend.X64MemRoutine
