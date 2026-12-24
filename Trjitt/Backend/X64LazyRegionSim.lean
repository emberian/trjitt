import Trjitt.AxiomGate
import Trjitt.Backend.X64LazyResolverMissProofs
import Trjitt.Backend.X64VerifiedTarget
import Trjitt.Backend.SlotSimSpec

/-!
# Cross-region dispatch of the lazy x86-64 image

A block that leaves its fragment enters the shared resolver with the target pc in EDX. If the
two-level table already publishes the target, the resolver jumps to it; otherwise it calls the
host, which compiles and publishes the fragment, and then jumps to the address the host returns.
This file composes the two paths: under an explicit contract for the host callback, the
resolver always delivers control to a published entry with every guest register, the meter,
the frame pointer and the stack pointer exactly as they were on entry. An on-demand fragment is
therefore entered in the same machine state as a fragment that was compiled up front.

The host's resolver maps pages and compiles, so it is not a run of the ISA machine. `resolverMachine` adds one transition at its
address, as `X64Arch.oracleMachine` does for the syscall trampoline, and `ResolverHost` says what that transition may do.
`fixedHost` is such a host.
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

/-- The host resolver `callback` is entered at `sc` the way the miss path enters it: return address and the eight saved registers on
    the stack, callee-saved registers as they were at the miss label `s0`. -/
structure ResolverEntry (prof : Profile) (code sp : HostSpan) (buf : ByteArray) (spOff retOff : Nat) (callback : UInt64)
    (s0 sc : State) : Prop where
  rip    : sc.cpu.rip = callback.toBitVec
  ctx    : StackCtx prof.feat sc code sp buf (spOff - 72)
  ret    : ZellicX86.ofBytesLE 64 (readBytes sc.proc.mm.mem (Addr.add sp.base (spOff - 72)) 8) = Addr.add code.base retOff
  saved  : ∀ (i : Nat) (hi : i < missRegs.length),
    ZellicX86.ofBytesLE 64 (readBytes sc.proc.mm.mem (Addr.add sp.base (spOff - 8 * (i + 1))) 8) = s0.cpu.gpr.get (missRegs[i]'hi)
  callee : ∀ r : X64Reg, r = rbx ∨ r = rbp ∨ r = r12 ∨ r = r13 ∨ r = r14 ∨ r = r15 → sc.cpu.gpr.get r = s0.cpu.gpr.get r

/-- **What the generated code requires of the host resolver.** It returns with the stack and the callee-saved registers as they were
    and a nonzero canonical address in RAX. `Serves pc e t` is what the host promises of the address `e` for the pc in ESI, in
    the state `t` it returns in. A resolver that finds no memory returns 0, which ends the run with a host error; that is no
    `ResolverHost`. -/
structure ResolverHost (prof : Profile) (code sp : HostSpan) (buf : ByteArray) (spOff retOff : Nat) (callback : UInt64)
    (Serves : BitVec 32 → BitVec 64 → State → Prop) where
  call    : State → State → Prop
  sound   : ∀ {s0 sc t : State}, ResolverEntry prof code sp buf spOff retOff callback s0 sc → call sc t → ∃ e : BitVec 64,
    LazyResolveReturn prof.feat s0 t code sp buf spOff retOff e ∧ e ≠ 0#64 ∧ Addr.canonical prof.feat.la57 e = true ∧
      Serves ((sc.cpu.gpr.get rsi).setWidth 32) e t
  returns : ∀ {s0 sc : State}, ResolverEntry prof code sp buf spOff retOff callback s0 sc → ∃ t, call sc t

section
variable {code sp : HostSpan} {buf : ByteArray} {spOff retOff : Nat} {callback : UInt64} {Serves : BitVec 32 → BitVec 64 → State → Prop}

/-- The ISA machine, plus the host's return whenever the processor is at the resolver's address. -/
def resolverMachine (a : X64Arch) (H : ResolverHost a.profile code sp buf spOff retOff callback Serves) : HostMachine X64Arch.MachineState where
  step s t := a.machine.step s t ∨ (s.1.cpu.rip = callback.toBitVec ∧ H.call s.1 t.1 ∧ t.2 = s.2)

/-- Whatever the position in the oracle's stream, the machine gets from `s` to a state with `P`. -/
def Reaches (M : HostMachine X64Arch.MachineState) (s : State) (P : State → Prop) : Prop :=
  ∀ pos : Nat, ∃ k t, StepN M k (s, pos) t ∧ P t.1

theorem Reaches.of_steps {a : X64Arch} {H : ResolverHost a.profile code sp buf spOff retOff callback Serves} {n : Nat} {s : State} {P : State → Prop}
    (h : ExecSteps a.profile n s P) : Reaches (resolverMachine a H) s P := fun pos => by
  obtain ⟨t, hs, hp⟩ := a.of_execSteps h pos
  exact ⟨n, t, hs.mono (M' := resolverMachine a H) fun _ _ h => Or.inl h, hp⟩

theorem Reaches.trans {M : HostMachine X64Arch.MachineState} {s : State} {P Q : State → Prop} (h : Reaches M s P) (k : ∀ t, P t → Reaches M t Q) :
    Reaches M s Q := fun pos => by
  obtain ⟨n, ⟨t, i⟩, h1, hp⟩ := h pos
  obtain ⟨m, u, h2, hq⟩ := k t hp i
  exact ⟨n + m, u, h1.trans h2, hq⟩

theorem Reaches.mono {M : HostMachine X64Arch.MachineState} {s : State} {P Q : State → Prop} (h : Reaches M s P) (k : ∀ t, P t → Q t) : Reaches M s Q :=
  fun pos => let ⟨n, t, h1, hp⟩ := h pos; ⟨n, t, h1, k _ hp⟩

/-- The host's step. -/
theorem Reaches.host {a : X64Arch} (H : ResolverHost a.profile code sp buf spOff retOff callback Serves) {s0 sc : State}
    (h : ResolverEntry a.profile code sp buf spOff retOff callback s0 sc) :
    Reaches (resolverMachine a H) sc fun t => ∃ e : BitVec 64, LazyResolveReturn a.profile.feat s0 t code sp buf spOff retOff e ∧ e ≠ 0#64 ∧
      Addr.canonical a.profile.feat.la57 e = true ∧ Serves ((sc.cpu.gpr.get rsi).setWidth 32) e t := fun pos => by
  obtain ⟨t, ht⟩ := H.returns h
  exact ⟨1, (t, pos), .succ (ms₁ := (t, pos)) (.inr ⟨h.rip, ht, rfl⟩) (.zero _), H.sound h ht⟩

/-- **A host that returns the same address for every pc.** So the premises of the theorems below can be met. -/
def fixedHost (prof : Profile) (code sp : HostSpan) (buf : ByteArray) (spOff retOff : Nat) (callback : UInt64) (e : BitVec 64) (he : e ≠ 0#64)
    (hc : Addr.canonical prof.feat.la57 e = true) (hsp : 72 ≤ spOff) (hhi : spOff ≤ sp.len) :
    ResolverHost prof code sp buf spOff retOff callback fun _ e' _ => e' = e where
  call sc t := t = { sc with cpu := { sc.cpu with
    rip := Addr.add code.base retOff, gpr := (sc.cpu.gpr.set rsp (Addr.add sp.base (spOff - 64))).set rax e } }
  sound := by
    rintro s0 sc _ h rfl
    have hr : RegStep sc { sc with cpu := { sc.cpu with
        rip := Addr.add code.base retOff, gpr := (sc.cpu.gpr.set rsp (Addr.add sp.base (spOff - 64))).set rax e } }
        (Addr.add code.base retOff) ((sc.cpu.gpr.set rsp (Addr.add sp.base (spOff - 64))).set rax e) :=
      ⟨rfl, rfl, rfl, rfl, h.ctx.tf, rfl, rfl⟩
    refine ⟨e, ⟨h.ctx.regStep hr (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]) (by omega), rfl, gprs_get_set_self (sc.cpu.gpr.set rsp (Addr.add sp.base (spOff - 64))) rax e, h.saved,
      fun r hk => ?_⟩, he, hc, rfl⟩
    refine Eq.trans ?_ (h.callee r hk)
    show ((sc.cpu.gpr.set rsp _).set rax e).get r = _
    rcases hk with h | h | h | h | h | h <;> subst h <;> rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]
  returns := fun _ => ⟨_, rfl⟩

end

theorem dispatchKept_ne_rax {r : X64Reg} (h : DispatchKept r) : r ≠ rax := by
  rcases h with h | h | h | h | h | h | h <;> subst h <;> decide

theorem dispatchKept_ne_rcx {r : X64Reg} (h : DispatchKept r) : r ≠ rcx := by
  rcases h with h | h | h | h | h | h | h <;> subst h <;> decide

/-- From the miss label: call the host, come back, restore, and enter the returned fragment. -/
theorem resolver_miss_enter (a : X64Arch) (vm : VmState) (s s1 : State) (code sp : HostSpan)
    (buf : ByteArray) (bm : CodeBuf) (owner callback : UInt64) (failed : UInt32)
    (missOff jccLen failedOff spOff : Nat) (vc va : BitVec 64)
    (hctx : StackCtx a.profile.feat s code sp buf spOff) (hsp : 72 ≤ spOff)
    (hM : ResolverMissLoaded buf code.base a.profile.feat bm owner callback false failed missOff
      jccLen failedOff)
    (hcb : Addr.canonical a.profile.feat.la57 callback.toBitVec = true)
    {Serves : BitVec 32 → BitVec 64 → State → Prop} (H : ResolverHost a.profile code sp buf spOff (missOff + 41) callback Serves)
    (hrel : X64SimRel vm s)
    (h1 : RegStep s s1 (Addr.add code.base missOff) ((s.cpu.gpr.set rcx vc).set rax va)) :
    Reaches (resolverMachine a H) s1 (fun s' => ∃ e : BitVec 64, e ≠ 0#64 ∧ s'.cpu.rip = e ∧
      (∃ t, Serves ((s.cpu.gpr.get rdx).setWidth 32) e t ∧ s'.proc = t.proc) ∧ X64SimRel vm s' ∧ ∀ r : X64Reg, DispatchKept r → s'.cpu.gpr.get r = s.cpu.gpr.get r) := by
  have hkeep1 : ∀ r : X64Reg, r ≠ rax → r ≠ rcx → s1.cpu.gpr.get r = s.cpu.gpr.get r := by
    intro r hra hrc
    rw [h1.gpr, gprs_get_set_ne _ (Ne.symm hra), gprs_get_set_ne _ (Ne.symm hrc)]
  have hrsp1 : s1.cpu.gpr.get rsp = Addr.add sp.base spOff := by
    rw [hkeep1 rsp (by decide) (by decide)]; exact hctx.rspAt
  have hctx1 : StackCtx a.profile.feat s1 code sp buf spOff :=
    hctx.regStep h1 (by rw [← h1.gpr]; exact hrsp1) hctx.spHi
  refine (Reaches.of_steps (resolver_miss_call a.profile s1 code sp buf bm owner callback false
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
  have hpc : (sc.cpu.gpr.get rsi).setWidth 32 = (s.cpu.gpr.get rdx).setWidth 32 := by
    rw [hgprc, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self,
      hkeep1 _ (by decide) (by decide), BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  refine (Reaches.host H ⟨hripc, hctxc, hret, hsaved, hcallee⟩).trans ?_
  rintro t ⟨e, hR, he, hcan, hserves⟩
  rw [hpc] at hserves
  refine (Reaches.of_steps (resolver_return_enter a.profile s1 t code sp buf bm owner callback
    false failed missOff jccLen failedOff spOff e (by omega) hctx.spHi hrsp1 hM hR he
    hcan)).mono ?_
  rintro t' ⟨g, hstep, _, hg⟩
  refine ⟨e, he, hstep.rip, ⟨t, hserves, hstep.proc⟩, ⟨hstep.tf, hrel.2.1, fun i => ?_⟩, fun r hr => ?_⟩
  · rw [hstep.gpr, hg _ (hostReg_ne_rax i), hkeep1 _ (hostReg_ne_rax i) (hostReg_ne_rcx i)]
    exact hrel.2.2 i
  · rw [hstep.gpr, hg _ (dispatchKept_ne_rax hr),
      hkeep1 _ (dispatchKept_ne_rax hr) (dispatchKept_ne_rcx hr)]

/-- **Cross-region dispatch preserves the simulation relation.** Enter the resolver with the
    target pc in EDX. Whether the table already publishes that pc or the host has to compile it
    now, control reaches a nonzero entry point with the guest registers still matching `vm` and
    the meter, frame pointer, stack pointer and callee-saved registers unchanged. When the
    entry was already published, it is that entry and no memory was written; otherwise it is an address the host serves for this pc. -/
theorem lazy_dispatch_sound (a : X64Arch) (vm : VmState) (s : State) (code sp : HostSpan)
    (buf : ByteArray) (b bm : CodeBuf) (table owner callback : UInt64) (miss failed : UInt32)
    (off j1 j2 missOff jccLen failedOff spOff : Nat) (l1 l2 : HostSpan) (pc : UInt32)
    (l2ptr entry : BitVec 64)
    (hctx : StackCtx a.profile.feat s code sp buf spOff) (hsp : 72 ≤ spOff)
    (hF : ResolverFastLoaded buf code.base a.profile.feat b table miss off j1 j2 missOff)
    (hM : ResolverMissLoaded buf code.base a.profile.feat bm owner callback false failed missOff
      jccLen failedOff)
    (hrip : s.cpu.rip = Addr.add code.base off)
    (hedx : s.cpu.gpr.get rdx = pc.toBitVec.setWidth 64)
    (hT : LazyTableAt a.profile.feat s table l1 l2 pc l2ptr entry)
    (hpub : l2ptr ≠ 0#64 → entry ≠ 0#64 → Addr.canonical a.profile.feat.la57 entry = true)
    (hcb : Addr.canonical a.profile.feat.la57 callback.toBitVec = true)
    {Serves : BitVec 32 → BitVec 64 → State → Prop} (H : ResolverHost a.profile code sp buf spOff (missOff + 41) callback Serves)
    (hrel : X64SimRel vm s) :
    Reaches (resolverMachine a H) s (fun s' => ∃ e : BitVec 64, e ≠ 0#64 ∧ s'.cpu.rip = e ∧
      X64SimRel vm s' ∧
      (∀ r : X64Reg, DispatchKept r → s'.cpu.gpr.get r = s.cpu.gpr.get r) ∧
      (l2ptr ≠ 0#64 → entry ≠ 0#64 → e = entry ∧ s'.proc = s.proc) ∧
      (l2ptr = 0#64 ∨ entry = 0#64 → ∃ t, Serves pc.toBitVec e t ∧ s'.proc = t.proc)) := by
  have hpc : (s.cpu.gpr.get rdx).setWidth 32 = pc.toBitVec := by
    rw [hedx, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  by_cases h2 : l2ptr = 0#64
  · subst h2
    refine (Reaches.of_steps (resolver_fast_miss1 a.profile s buf code.base b table miss off j1 j2
      missOff l1 l2 pc entry hctx.loaded hF hctx.tf hctx.ac hrip hedx hT)).trans ?_
    intro s1 h1
    refine (resolver_miss_enter a vm s s1 code sp buf bm owner callback failed missOff jccLen
      failedOff spOff _ _ hctx hsp hM hcb H hrel h1).mono ?_
    rintro s' ⟨e, he, hr, hs, hsim, hk⟩
    exact ⟨e, he, hr, hsim, hk, fun h => absurd rfl h, fun _ => hpc ▸ hs⟩
  · by_cases he0 : entry = 0#64
    · subst he0
      refine (Reaches.of_steps (resolver_fast_miss2 a.profile s buf code.base b table miss off j1 j2
        missOff l1 l2 pc l2ptr hctx.loaded hF hctx.tf hctx.ac hrip hedx hT h2)).trans ?_
      intro s1 h1
      refine (resolver_miss_enter a vm s s1 code sp buf bm owner callback failed missOff
        jccLen failedOff spOff _ _ hctx hsp hM hcb H hrel h1).mono ?_
      rintro s' ⟨e, he, hr, hs, hsim, hk⟩
      exact ⟨e, he, hr, hsim, hk, fun _ h => absurd rfl h, fun _ => hpc ▸ hs⟩
    · refine (Reaches.of_steps (resolver_fast_hit a.profile s buf code.base b table miss off j1 j2
        missOff l1 l2 pc l2ptr entry hctx.loaded hF hctx.tf hctx.ac hrip hedx hT h2 he0
        (hpub h2 he0))).mono ?_
      intro s' h
      refine ⟨entry, he0, h.rip, regStep_simRel_of_rax_rcx h hrel, fun r hr => ?_,
        fun _ _ => ⟨rfl, h.proc⟩, fun h => h.elim (absurd · h2) (absurd · he0)⟩
      rw [h.gpr, gprs_get_set_ne _ (Ne.symm (dispatchKept_ne_rax hr)),
        gprs_get_set_ne _ (Ne.symm (dispatchKept_ne_rcx hr))]

#trjitt_verify_axioms fixedHost
#trjitt_verify_axioms resolver_miss_enter
#trjitt_verify_axioms lazy_dispatch_sound

end Trjitt.Backend.X64Lazy
