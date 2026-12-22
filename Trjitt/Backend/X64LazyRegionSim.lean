import Trjitt.AxiomGate
import Trjitt.Backend.X64LazyResolverMissProofs

/-!
# Cross-region dispatch of the lazy x86-64 image

A block that leaves its fragment enters the shared resolver with the target pc in EDX. If the
two-level table already publishes the target, the resolver jumps to it; otherwise it calls the
host, which compiles and publishes the fragment, and then jumps to the address the host returns.
This file composes the two paths: under an explicit contract for the host callback, the
resolver always delivers control to a published entry with every guest register, the meter,
the frame pointer and the stack pointer exactly as they were on entry. An on-demand fragment is
therefore entered in the same machine state as a fragment that was compiled up front.
-/

namespace Trjitt.Backend.X64Lazy

open BitVec
open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs
open Trjitt.Backend.IndexedWinGuard
open X64IsaLemmas X64Emit X64EmitOps

/-- The registers the resolver hands back untouched besides the ten guest registers. -/
def DispatchKept (r : X64Reg) : Prop :=
  r = rbx ∨ r = rbp ∨ r = r12 ∨ r = r13 ∨ r = r14 ∨ r = r15 ∨ r = rsp

/-- What the generated code requires of the host resolver `callback`. Entered the way the miss
    path enters it (return address and the eight saved registers on the stack, callee-saved
    registers as they were at the miss label `s0`), it runs to the return address with the
    stack and callee-saved registers restored and a nonzero canonical entry point in RAX. -/
def HostResolverContract (prof : Profile) (code sp : HostSpan) (buf : ByteArray)
    (spOff retOff : Nat) (callback : UInt64) : Prop :=
  ∀ s0 sc : State,
    sc.cpu.rip = callback.toBitVec →
    StackCtx prof.feat sc code sp buf (spOff - 72) →
    ZellicX86.ofBytesLE 64 (readBytes sc.proc.mm.mem (Addr.add sp.base (spOff - 72)) 8) =
      Addr.add code.base retOff →
    (∀ (i : Nat) (hi : i < missRegs.length),
      ZellicX86.ofBytesLE 64
        (readBytes sc.proc.mm.mem (Addr.add sp.base (spOff - 8 * (i + 1))) 8) =
        s0.cpu.gpr.get (missRegs[i]'hi)) →
    (∀ r : X64Reg, r = rbx ∨ r = rbp ∨ r = r12 ∨ r = r13 ∨ r = r14 ∨ r = r15 →
      sc.cpu.gpr.get r = s0.cpu.gpr.get r) →
    ExecReach prof sc (fun t => ∃ e : BitVec 64,
      LazyResolveReturn prof.feat s0 t code sp buf spOff retOff e ∧ e ≠ 0#64 ∧
      Addr.canonical prof.feat.la57 e = true)

theorem dispatchKept_ne_rax {r : X64Reg} (h : DispatchKept r) : r ≠ rax := by
  rcases h with h | h | h | h | h | h | h <;> subst h <;> decide

theorem dispatchKept_ne_rcx {r : X64Reg} (h : DispatchKept r) : r ≠ rcx := by
  rcases h with h | h | h | h | h | h | h <;> subst h <;> decide

/-- From the miss label: call the host, come back, restore, and enter the returned fragment. -/
theorem resolver_miss_enter (prof : Profile) (vm : VmState) (s s1 : State) (code sp : HostSpan)
    (buf : ByteArray) (bm : CodeBuf) (owner callback : UInt64) (failed : UInt32)
    (missOff jccLen failedOff spOff : Nat) (vc va : BitVec 64)
    (hctx : StackCtx prof.feat s code sp buf spOff) (hsp : 72 ≤ spOff)
    (hM : ResolverMissLoaded buf code.base prof.feat bm owner callback false failed missOff
      jccLen failedOff)
    (hcb : Addr.canonical prof.feat.la57 callback.toBitVec = true)
    (hhost : HostResolverContract prof code sp buf spOff (missOff + 41) callback)
    (hrel : X64SimRel vm s)
    (h1 : RegStep s s1 (Addr.add code.base missOff) ((s.cpu.gpr.set rcx vc).set rax va)) :
    ExecReach prof s1 (fun s' => ∃ e : BitVec 64, e ≠ 0#64 ∧ s'.cpu.rip = e ∧
      X64SimRel vm s' ∧ ∀ r : X64Reg, DispatchKept r → s'.cpu.gpr.get r = s.cpu.gpr.get r) := by
  have hkeep1 : ∀ r : X64Reg, r ≠ rax → r ≠ rcx → s1.cpu.gpr.get r = s.cpu.gpr.get r := by
    intro r hra hrc
    rw [h1.gpr, gprs_get_set_ne _ (Ne.symm hra), gprs_get_set_ne _ (Ne.symm hrc)]
  have hrsp1 : s1.cpu.gpr.get rsp = Addr.add sp.base spOff := by
    rw [hkeep1 rsp (by decide) (by decide)]; exact hctx.rspAt
  have hctx1 : StackCtx prof.feat s1 code sp buf spOff :=
    hctx.regStep h1 (by rw [← h1.gpr]; exact hrsp1) hctx.spHi
  refine (ExecReach.of_steps (resolver_miss_call prof s1 code sp buf bm owner callback false
    failed missOff jccLen failedOff spOff hctx1 hsp hM h1.rip hcb)).trans ?_
  rintro sc ⟨hripc, hgprc, hctxc, _, hret, hsaved⟩
  have hcallee : ∀ r : X64Reg, r = rbx ∨ r = rbp ∨ r = r12 ∨ r = r13 ∨ r = r14 ∨ r = r15 →
      sc.cpu.gpr.get r = s1.cpu.gpr.get r := by
    intro r hr
    rw [hgprc]
    rcases hr with h | h | h | h | h | h <;> subst h <;>
      rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide),
        gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide),
        gprs_get_set_ne _ (by decide)]
  refine (hhost s1 sc hripc hctxc hret hsaved hcallee).trans ?_
  rintro t ⟨e, hR, he, hcan⟩
  refine (ExecReach.of_steps (resolver_return_enter prof s1 t code sp buf bm owner callback
    false failed missOff jccLen failedOff spOff e (by omega) hctx.spHi hrsp1 hM hR he
    hcan)).mono ?_
  rintro t' ⟨g, hstep, _, hg⟩
  refine ⟨e, he, hstep.rip, ⟨hstep.tf, hrel.2.1, fun i => ?_⟩, fun r hr => ?_⟩
  · rw [hstep.gpr, hg _ (hostReg_ne_rax i), hkeep1 _ (hostReg_ne_rax i) (hostReg_ne_rcx i)]
    exact hrel.2.2 i
  · rw [hstep.gpr, hg _ (dispatchKept_ne_rax hr),
      hkeep1 _ (dispatchKept_ne_rax hr) (dispatchKept_ne_rcx hr)]

/-- **Cross-region dispatch preserves the simulation relation.** Enter the resolver with the
    target pc in EDX. Whether the table already publishes that pc or the host has to compile it
    now, control reaches a nonzero entry point with the guest registers still matching `vm` and
    the meter, frame pointer, stack pointer and callee-saved registers unchanged. When the
    entry was already published, it is that entry and no memory was written. -/
theorem lazy_dispatch_sound (prof : Profile) (vm : VmState) (s : State) (code sp : HostSpan)
    (buf : ByteArray) (b bm : CodeBuf) (table owner callback : UInt64) (miss failed : UInt32)
    (off j1 j2 missOff jccLen failedOff spOff : Nat) (l1 l2 : HostSpan) (pc : UInt32)
    (l2ptr entry : BitVec 64)
    (hctx : StackCtx prof.feat s code sp buf spOff) (hsp : 72 ≤ spOff)
    (hF : ResolverFastLoaded buf code.base prof.feat b table miss off j1 j2 missOff)
    (hM : ResolverMissLoaded buf code.base prof.feat bm owner callback false failed missOff
      jccLen failedOff)
    (hrip : s.cpu.rip = Addr.add code.base off)
    (hedx : s.cpu.gpr.get rdx = pc.toBitVec.setWidth 64)
    (hT : LazyTableAt prof.feat s table l1 l2 pc l2ptr entry)
    (hpub : l2ptr ≠ 0#64 → entry ≠ 0#64 → Addr.canonical prof.feat.la57 entry = true)
    (hcb : Addr.canonical prof.feat.la57 callback.toBitVec = true)
    (hhost : HostResolverContract prof code sp buf spOff (missOff + 41) callback)
    (hrel : X64SimRel vm s) :
    ExecReach prof s (fun s' => ∃ e : BitVec 64, e ≠ 0#64 ∧ s'.cpu.rip = e ∧
      X64SimRel vm s' ∧
      (∀ r : X64Reg, DispatchKept r → s'.cpu.gpr.get r = s.cpu.gpr.get r) ∧
      (l2ptr ≠ 0#64 → entry ≠ 0#64 → e = entry ∧ s'.proc = s.proc)) := by
  by_cases h2 : l2ptr = 0#64
  · subst h2
    refine (ExecReach.of_steps (resolver_fast_miss1 prof s buf code.base b table miss off j1 j2
      missOff l1 l2 pc entry hctx.loaded hF hctx.tf hctx.ac hrip hedx hT)).trans ?_
    intro s1 h1
    refine (resolver_miss_enter prof vm s s1 code sp buf bm owner callback failed missOff jccLen
      failedOff spOff _ _ hctx hsp hM hcb hhost hrel h1).mono ?_
    rintro s' ⟨e, he, hr, hsim, hk⟩
    exact ⟨e, he, hr, hsim, hk, fun h => absurd rfl h⟩
  · by_cases he0 : entry = 0#64
    · subst he0
      refine (ExecReach.of_steps (resolver_fast_miss2 prof s buf code.base b table miss off j1 j2
        missOff l1 l2 pc l2ptr hctx.loaded hF hctx.tf hctx.ac hrip hedx hT h2)).trans ?_
      intro s1 h1
      refine (resolver_miss_enter prof vm s s1 code sp buf bm owner callback failed missOff
        jccLen failedOff spOff _ _ hctx hsp hM hcb hhost hrel h1).mono ?_
      rintro s' ⟨e, he, hr, hsim, hk⟩
      exact ⟨e, he, hr, hsim, hk, fun _ h => absurd rfl h⟩
    · refine (ExecReach.of_steps (resolver_fast_hit prof s buf code.base b table miss off j1 j2
        missOff l1 l2 pc l2ptr entry hctx.loaded hF hctx.tf hctx.ac hrip hedx hT h2 he0
        (hpub h2 he0))).mono ?_
      intro s' h
      refine ⟨entry, he0, h.rip, regStep_simRel_of_rax_rcx h hrel, fun r hr => ?_,
        fun _ _ => ⟨rfl, h.proc⟩⟩
      rw [h.gpr, gprs_get_set_ne _ (Ne.symm (dispatchKept_ne_rax hr)),
        gprs_get_set_ne _ (Ne.symm (dispatchKept_ne_rcx hr))]

#trjitt_verify_axioms resolver_miss_enter
#trjitt_verify_axioms lazy_dispatch_sound

end Trjitt.Backend.X64Lazy
