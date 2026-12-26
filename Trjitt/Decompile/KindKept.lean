-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindKeep
import Trjitt.Decompile.KindInner
import Trjitt.Decompile.KindObeys
import Trjitt.Decompile.KindUndo

/-!
# What synthesized code is worth to the runtime

`kept_kind_sound`: run the code that `keepKind` gives in place of the program, with the runtime's built-in system calls, and with calls into other programs as the host
makes them. If it ends with `r0 = 1`, the program would have ended well with the same result, units, return data and accounts. If it ends in any other way, `undoProg` puts
every account back. Where the program calls others the code keeps no journal (`Lay.free`): then the host puts the accounts back from a copy that it made before. This holds
for all code of the type `KeptKind`: there is nothing to check when it is made or used.
-/

namespace Trjitt.Decompile.Kind
open Sbpf SvmSyscalls

/-- **What synthesized code is worth**, wherever its graph begins (`BeginsAt`): at the program's start, or in the middle of a run (`Lims.entry`). `p`: the program there; `q`: how the host starts the code,
on the same memory. `inner`: what the host does for calls into other programs, and what it promises of that. -/
theorem begun_kind_sound {P : Loaded} {L : Lims} {W : Changes} (k : KeptKind P L W) (c : SyscallCfg) (hg : c.vm.enableStackFrameGaps = false)
    (hd : ∀ m, (c.crypto.sha256 m).size ≤ 32) {inner : SyscallHandler} (hi : Obeys inner (innerSpec W)) {p q z : VmState} (hp : BeginsAt P.prog L p) (hcu : 0 ≤ p.cu.toInt)
    (hq : CodeBegins k.synth.code L k.synth.lay p q) {n : Nat} {e : ExitCode} (hn : (n + 1) * nodeFuel < 2 ^ 62)
    (hrun : runFuel k.synth.code (metered (veiled (withInner (solanaBuiltinSyscallHandler c) inner invokes) (runtimeSpec W).wide k.synth.lay) k.synth.lay.units) n q = .halt e z) :
    (e = .ok → z.getReg 0 = 1 →
      ∃ f y, (∀ g, runFuel P.prog (withInner (solanaBuiltinSyscallHandler c) inner invokes) (f + g) p = .halt .ok y) ∧ SameEnd k.synth.lay y z) ∧
      (k.synth.lay.free = false → ∀ (sys : SyscallHandler) (u : VmState), UndoStarts k.synth.lay z.mem u →
        ∃ f w, (∀ g, runFuel undoProg sys (f + g) u = .halt .ok w) ∧ SameAccounts w.mem p.mem) := by
  obtain ⟨g1, g2⟩ := k.synth.sound (with_calls_obeys (builtin_obeys c hg hd) hi rfl invokes) hp hcu hq hn hrun
  exact ⟨g2, fun hf sys u hu => undo_sound k.synth.layOk g1.1 hf g1 hu⟩

/-- **What the host has to put back.** The host lets checked stores go only so far up the stack and the heap (`R`, at least as far as `dirtyOf` starts with); the code run like that is worth the same. However it
ends, a byte that lies past `R`, in no line of `dirtyOf`, and where no system call of the run writes, is what it was. In the middle of a run the stack and the heap are the program's: who keeps a copy of
the other bytes, and of what the calls write (`callEffect_writes`), can put all of it back, and the program goes on from there. -/
theorem begun_kind_clean {P : Loaded} {L : Lims} {W : Changes} (k : KeptKind P L W) (c : SyscallCfg) (hg : c.vm.enableStackFrameGaps = false)
    (hd : ∀ m, (c.crypto.sha256 m).size ≤ 32) {inner : SyscallHandler} (hi : Obeys inner (innerSpec W)) {p q z : VmState} (hp : BeginsAt P.prog L p) (hcu : 0 ≤ p.cu.toInt)
    (hq : CodeBegins k.synth.code L k.synth.lay p q) {R : Limit} (h1 : (dirtyOf k.synth.code k.synth.lay).stack.toNat ≤ R.stack) (h2 : (dirtyOf k.synth.code k.synth.lay).heap.toNat ≤ R.heap)
    {n : Nat} {e : ExitCode} (hn : (n + 1) * nodeFuel < 2 ^ 62)
    (hrun : runUnder k.synth.code (metered (veiled (withInner (solanaBuiltinSyscallHandler c) inner invokes) (runtimeSpec W).wide k.synth.lay) k.synth.lay.units) R n q = .halt e z) :
    (e = .ok → z.getReg 0 = 1 →
      ∃ f y, (∀ g, runFuel P.prog (withInner (solanaBuiltinSyscallHandler c) inner invokes) (f + g) p = .halt .ok y) ∧ SameEnd k.synth.lay y z) ∧
      (k.synth.lay.free = false → ∀ (sys : SyscallHandler) (u : VmState), UndoStarts k.synth.lay z.mem u →
        ∃ f w, (∀ g, runFuel undoProg sys (f + g) u = .halt .ok w) ∧ SameAccounts w.mem p.mem) ∧
      MemRel (fun x => R.under x ∨ (dirtyOf k.synth.code k.synth.lay).has x ∨
        callWrites k.synth.code (metered (veiled (withInner (solanaBuiltinSyscallHandler c) inner invokes) (runtimeSpec W).wide k.synth.lay) k.synth.lay.units) R (runtimeSpec W).wide n q x ∨
        InStale (codeStale L k.synth.lay) x) z.mem p.mem := by
  obtain ⟨m, e', hm, hr, he⟩ := runUnder_run hrun
  obtain ⟨g1, g2⟩ := begun_kind_sound k c hg hd hi hp hcu hq (n := m) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hn) hr
  have hWq := hp.world.same hq.mem.lay
  have w := dirty_sound k.synth.flat (with_calls_obeys (builtin_obeys c hg hd) hi rfl invokes).wide (writes_plain W) h1 h2 hWq.apart hWq.fits
    hq.size hq.fp hq.frames hrun
  refine ⟨fun h => g1 (he h), g2, ?_⟩
  exact (w.mono fun _ hx => hx.elim .inl fun hx => .inr (hx.elim .inl fun hx => .inr (.inl hx))).trans
    (hq.mem.mono fun _ hx => .inr (.inr (.inr hx)))

/-- **What synthesized code is worth.** `p`: how the runtime starts the program; `q`: how the host starts the code, on the same memory. `inner`: what the host does for
calls into other programs, and what it promises of that. -/
theorem kept_kind_sound {P : Loaded} {L : Lims} {W : Changes} (k : KeptKind P L W) (c : SyscallCfg) (hg : c.vm.enableStackFrameGaps = false)
    (hd : ∀ m, (c.crypto.sha256 m).size ≤ 32) {inner : SyscallHandler} (hi : Obeys inner (innerSpec W)) {p q z : VmState} (hp : Starts P.prog L p) (hcu : 0 ≤ p.cu.toInt)
    (hq : CodeStarts k.synth.code k.synth.lay p q) {n : Nat} {e : ExitCode} (hn : (n + 1) * nodeFuel < 2 ^ 62)
    (hrun : runFuel k.synth.code (metered (veiled (withInner (solanaBuiltinSyscallHandler c) inner invokes) (runtimeSpec W).wide k.synth.lay) k.synth.lay.units) n q = .halt e z) :
    (e = .ok → z.getReg 0 = 1 →
      ∃ f y, (∀ g, runFuel P.prog (withInner (solanaBuiltinSyscallHandler c) inner invokes) (f + g) p = .halt .ok y) ∧ SameEnd k.synth.lay y z) ∧
      (k.synth.lay.free = false → ∀ (sys : SyscallHandler) (u : VmState), UndoStarts k.synth.lay z.mem u →
        ∃ f w, (∀ g, runFuel undoProg sys (f + g) u = .halt .ok w) ∧ SameAccounts w.mem p.mem) := by
  exact begun_kind_sound k c hg hd hi hp.begins hcu (hq.begins k.synth.layOk hp) hn hrun

/-- **What the host has to clear.** The host lets checked stores go only so far up the stack and the heap (`R`, at least as far as `dirtyOf` starts with). The code run like that
is worth the same: `kept_kind_sound` for it. And however it ends, a byte of the stack or the heap that lies past `R`, in no line of `dirtyOf`, and where no system call of the run
writes, is still zero. What the calls write the host reads off `callEffect` (`callEffect_writes`). -/
theorem kept_kind_clean {P : Loaded} {L : Lims} {W : Changes} (k : KeptKind P L W) (c : SyscallCfg) (hg : c.vm.enableStackFrameGaps = false)
    (hd : ∀ m, (c.crypto.sha256 m).size ≤ 32) {inner : SyscallHandler} (hi : Obeys inner (innerSpec W)) {p q z : VmState} (hp : Starts P.prog L p) (hcu : 0 ≤ p.cu.toInt)
    (hq : CodeStarts k.synth.code k.synth.lay p q) {R : Limit} (h1 : (dirtyOf k.synth.code k.synth.lay).stack.toNat ≤ R.stack) (h2 : (dirtyOf k.synth.code k.synth.lay).heap.toNat ≤ R.heap)
    {n : Nat} {e : ExitCode} (hn : (n + 1) * nodeFuel < 2 ^ 62)
    (hrun : runUnder k.synth.code (metered (veiled (withInner (solanaBuiltinSyscallHandler c) inner invokes) (runtimeSpec W).wide k.synth.lay) k.synth.lay.units) R n q = .halt e z) :
    (e = .ok → z.getReg 0 = 1 →
      ∃ f y, (∀ g, runFuel P.prog (withInner (solanaBuiltinSyscallHandler c) inner invokes) (f + g) p = .halt .ok y) ∧ SameEnd k.synth.lay y z) ∧
      (k.synth.lay.free = false → ∀ (sys : SyscallHandler) (u : VmState), UndoStarts k.synth.lay z.mem u →
        ∃ f w, (∀ g, runFuel undoProg sys (f + g) u = .halt .ok w) ∧ SameAccounts w.mem p.mem) ∧
      ∀ x, OwnAddr L x → ¬ R.under x → ¬ (dirtyOf k.synth.code k.synth.lay).has x →
        ¬ callWrites k.synth.code (metered (veiled (withInner (solanaBuiltinSyscallHandler c) inner invokes) (runtimeSpec W).wide k.synth.lay) k.synth.lay.units) R (runtimeSpec W).wide n q x → ZeroAt z.mem x := by
  obtain ⟨g1, g2, w⟩ := begun_kind_clean k c hg hd hi hp.begins hcu (hq.begins k.synth.layOk hp) h1 h2 hn hrun
  have hno : ∀ x, ¬ InStale (codeStale L k.synth.lay) x := by
    intro x hx; unfold codeStale at hx; rw [hp.whole] at hx; obtain ⟨_, hs, _⟩ := hx; cases hs
  refine ⟨g1, g2, fun x hx a b d ix i hl hv => ?_⟩
  rw [w.byte ix i hl (by rw [hv]; exact fun h => h.elim a fun h => h.elim b fun h => h.elim d (hno x))]
  have s := w.lay.reg ix
  exact hp.zero x hx ix i (by rw [← s.2.1]; exact hl) (by rw [← s.1]; exact hv)

end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.kept_kind_sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.kept_kind_clean
#trjitt_verify_axioms Trjitt.Decompile.Kind.begun_kind_sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.begun_kind_clean
