-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindKept
import Trjitt.CpiNative
import Trjitt.CpiSolanaReadsWitness
import Trjitt.SkewSpan
import Trjitt.TieredSound

/-!
# Results that meet

Three pairs of theorems, each about two ends of one thing, put together.

* `kind_on`, `kind_image_x64`, `kind_image_arm64`: synthesized code (`kept_kind_sound`) as an image on the processor (`ExportsProved`). The host calls the image; it comes back, and if it reads exit
  code 0 and `r0 = 1`, the program that the code stands for ends well from the same start, with the result, the units, the return data and the accounts that the host reads. `exported_kind_x64`: for the
  bytes that the C interface returns for the text that `synthesize` gave.
* `chunk_turn`, `chunkCourse_sound`: early runs that are committed by chunks (`cpiSolana_chunk_commit_sound`) as turns of `SkewSpan.FramedCourse`, so that a course of them is the replay in order, for the data
  of accounts.
* `checked_export_x64`: the size that the theorems on x86-64 images ask for, as a test of the bytes that were returned.
-/

set_option autoImplicit false

namespace Trjitt.AssuranceCapstone

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.CAbiExports Trjitt.ExportsProved
open Trjitt.Backend.X64HostOracle (HostSide)

/-! ## 1. Synthesized code on the processor -/

section Kind
open Trjitt.Decompile.Kind Trjitt.SvmSyscalls

/-! ### The code's system calls are ones a backend admits -/

theorem withInner_targetWf {sys inner : SyscallHandler} (h : TargetSyscallWf sys) (k : TargetSyscallWf inner) (calls : List UInt32) : TargetSyscallWf (withInner sys inner calls) := by
  have pick : ∀ hash, withInner sys inner calls hash = inner hash ∨ withInner sys inner calls hash = sys hash := fun hash => by
    unfold withInner; cases calls.contains hash
    · exact .inr rfl
    · exact .inl rfl
  constructor
  · intro hash st st' hr hs; rcases pick hash with e | e <;> rw [e] at hs
    · exact k.pcWf _ _ _ hr hs
    · exact h.pcWf _ _ _ hr hs
  · intro hash st st' hs; rcases pick hash with e | e <;> rw [e] at hs
    · exact k.fp hs
    · exact h.fp hs
  · intro hash st c st' hr hs; rcases pick hash with e | e <;> rw [e] at hs
    · exact k.haltFp hr hs
    · exact h.haltFp hr hs
  · intro hash st st' hr hs; rcases pick hash with e | e <;> rw [e] at hs
    · exact k.rodata hr hs
    · exact h.rodata hr hs
  · intro hash st st' hs; rcases pick hash with e | e <;> rw [e] at hs
    · exact k.stack hs
    · exact h.stack hs
  · intro hash st st' hs hu; rcases pick hash with e | e <;> rw [e] at hs
    · exact k.units hs hu
    · exact h.units hs hu

theorem veiled_targetWf {sys : SyscallHandler} (h : TargetSyscallWf sys) (C : CallSpec) (Y : Lay) : TargetSyscallWf (veiled sys C Y) := by
  -- what the veil hides is bytes of the stack
  have cont : ∀ {hash st st'}, veiled sys C Y hash st = .cont st' → sys hash st = .cont st' ∨
      ∃ q, sys hash { st with mem := blankMem Y.own st.mem } = .cont q ∧ st' = { q with mem := coverMem Y.own st.mem q.mem } := by
    intro hash st st' hs
    unfold veiled at hs
    split at hs
    · split at hs
      · rename_i q e; cases hs; exact .inr ⟨q, e, rfl⟩
      · cases hs
    · exact .inl hs
  have halt : ∀ {hash st c st'}, veiled sys C Y hash st = .halt c st' → sys hash st = .halt c st' ∨
      ∃ q, sys hash { st with mem := blankMem Y.own st.mem } = .halt c q ∧ st' = { q with mem := coverMem Y.own st.mem q.mem } := by
    intro hash st c st' hs
    unfold veiled at hs
    split at hs
    · split at hs
      · cases hs
      · rename_i c' q e; cases hs; exact .inr ⟨q, e, rfl⟩
    · exact .inl hs
  constructor
  · intro hash st st' hr hs
    rcases cont hs with e | ⟨q, e, rfl⟩
    · exact h.pcWf _ _ _ hr e
    · exact h.pcWf hash { st with mem := blankMem Y.own st.mem } q hr e
  · intro hash st st' hs
    rcases cont hs with e | ⟨q, e, rfl⟩
    · exact h.fp e
    · exact h.fp (st := { st with mem := blankMem Y.own st.mem }) (st' := q) e
  · intro hash st c st' hr hs
    rcases halt hs with e | ⟨q, e, rfl⟩
    · exact h.haltFp hr e
    · exact h.haltFp (st := { st with mem := blankMem Y.own st.mem }) (st' := q) hr e
  · intro hash st st' hr hs
    rcases cont hs with e | ⟨q, e, rfl⟩
    · exact h.rodata hr e
    · exact h.rodata (st := { st with mem := blankMem Y.own st.mem }) (st' := q) hr e
  · intro hash st st' hs
    rcases cont hs with e | ⟨q, e, rfl⟩
    · exact h.stack e
    · obtain ⟨h1, h2, h3⟩ := h.stack e
      have z : ∀ (n : Nat) (f : Fin n → UInt8), (⟨Array.ofFn f⟩ : ByteArray).size = n := fun n f => Array.size_ofFn
      exact ⟨h1, (z _ _).trans (h2.trans (z _ _)), h3⟩
  · intro hash st st' hs hu
    rcases cont hs with e | ⟨q, e, rfl⟩
    · exact h.units e hu
    · exact h.units (st := { st with mem := blankMem Y.own st.mem }) (st' := q) e hu

theorem metered_cont {sys : SyscallHandler} {at_ : UInt64} {hash : UInt32} {st st' : VmState} (hs : metered sys at_ hash st = .cont st') :
    ∃ (u : UInt64) (q : VmState) (m : GuestMem), sys hash { st with cu := u.toInt64 } = .cont q ∧ q.mem.store .b8 at_ q.cu.toUInt64 = some m ∧ st' = { q with mem := m, cu := st.cu } := by
  unfold metered at hs
  split at hs
  · cases hs
  · split at hs
    · cases hs
    · split at hs
      · cases hs
      · rename_i u _ _ _ q e
        split at hs
        · cases hs
        · rename_i m hm; cases hs; exact ⟨u, q, m, e, hm, rfl⟩

theorem metered_halt {sys : SyscallHandler} {at_ : UInt64} {hash : UInt32} {st st' : VmState} {c : ExitCode} (hs : metered sys at_ hash st = .halt c st') :
    c = .syscallAbort ∧ st'.cu = st.cu ∧ (st' = st ∨ ∃ (u : UInt64) (q : VmState), st' = { q with cu := st.cu } ∧
      (sys hash { st with cu := u.toInt64 } = .cont q ∨ ∃ d, sys hash { st with cu := u.toInt64 } = .halt d q)) := by
  unfold metered at hs
  split at hs
  · cases hs; exact ⟨rfl, rfl, .inl rfl⟩
  · split at hs
    · cases hs; exact ⟨rfl, rfl, .inl rfl⟩
    · split at hs
      · rename_i u _ _ _ d q e; cases hs; exact ⟨rfl, rfl, .inr ⟨u, q, rfl, .inr ⟨d, e⟩⟩⟩
      · rename_i u _ _ _ q e
        split at hs
        · cases hs; exact ⟨rfl, rfl, .inr ⟨u, q, rfl, .inl e⟩⟩
        · cases hs

theorem metered_targetWf {sys : SyscallHandler} (h : TargetSyscallWf sys) (at_ : UInt64) : TargetSyscallWf (metered sys at_) := by
  constructor
  · intro hash st st' hr hs
    obtain ⟨u, q, m, e, -, rfl⟩ := metered_cont hs
    exact h.pcWf hash { st with cu := u.toInt64 } q hr e
  · intro hash st st' hs
    obtain ⟨u, q, m, e, -, rfl⟩ := metered_cont hs
    exact h.fp (st := { st with cu := u.toInt64 }) (st' := q) e
  · intro hash st c st' hr hs
    obtain ⟨-, -, rfl | ⟨u, q, rfl, e | ⟨d, e⟩⟩⟩ := metered_halt hs
    · rfl
    · exact h.fp (st := { st with cu := u.toInt64 }) (st' := q) e
    · exact h.haltFp (st := { st with cu := u.toInt64 }) (st' := q) hr e
  · intro hash st st' hr hs
    obtain ⟨u, q, m, e, hm, rfl⟩ := metered_cont hs
    exact ((store_lay hm).reg (.flat .rodata)).1.trans (h.rodata (st := { st with cu := u.toInt64 }) (st' := q) hr e)
  · intro hash st st' hs
    obtain ⟨u, q, m, e, hm, rfl⟩ := metered_cont hs
    obtain ⟨h1, h2, h3⟩ := h.stack e
    obtain ⟨k1, k2, k3⟩ := (store_lay hm).reg (.flat .stack)
    exact ⟨k1.trans h1, k2.trans h2, k3.trans h3⟩
  · intro hash st st' hs hu
    obtain ⟨u, q, m, -, -, rfl⟩ := metered_cont hs
    exact hu

theorem metered_units (sys : SyscallHandler) (at_ : UInt64) : SyscallsMetered (metered sys at_) ∧ Cpi.SyscallsBroke (metered sys at_) ∧ SyscallsNotOk (metered sys at_) := by
  refine ⟨fun hash st => ?_, fun hash st st' hs => ?_, fun hash st st' _ hs => ?_⟩
  · cases hs : metered sys at_ hash st with
    | cont st' => obtain ⟨_, _, _, -, -, rfl⟩ := metered_cont hs; simp
    | halt c st' => obtain ⟨rfl, e, -⟩ := metered_halt hs; simp
  · obtain ⟨h, -⟩ := metered_halt hs; cases h
  · obtain ⟨h, -⟩ := metered_halt hs; cases h

/-- **The system calls of synthesized code**: the runtime's built-in ones, and `inner` for calls into other programs. -/
abbrev kindSys (c : SyscallCfg) (inner : SyscallHandler) (W : Changes) (Y : Lay) : SyscallHandler :=
  metered (veiled (withInner (solanaBuiltinSyscallHandler c) inner invokes) (runtimeSpec W).wide Y) Y.units

theorem kindSys_targetWf (c : SyscallCfg) {inner : SyscallHandler} (hi : TargetSyscallWf inner) (W : Changes) (Y : Lay) : TargetSyscallWf (kindSys c inner W Y) :=
  metered_targetWf (veiled_targetWf (withInner_targetWf (solanaBuiltin_targetWf c) hi _) _ _) _

/-! ### What a host learns from the end of a run -/

/-- The program ends well from `p` whatever more steps it is given, and `z`, the end of the code, holds its result, units, return data and accounts. -/
def Stands (P : VerifiedProgram) (sys : SyscallHandler) (Y : Lay) (p z : VmState) : Prop :=
  ∃ f y, (∀ g, runFuel P sys (f + g) p = .halt .ok y) ∧ SameEnd Y y z

/-- The journal in `z` takes the accounts back to those of `p`. -/
def TakesBack (Y : Lay) (p z : VmState) : Prop :=
  Y.free = false → ∀ (sys : SyscallHandler) (u : VmState), UndoStarts Y z.mem u → ∃ f w, (∀ g, runFuel undoProg sys (f + g) u = .halt .ok w) ∧ SameAccounts w.mem p.mem

section
variable {P : Loaded} {L : Lims} {W : Changes} {c : SyscallCfg} {inner : SyscallHandler} {p q : VmState}

/-- The code comes to an end by itself, and what the end is worth. `q.cu`: the units that the host gives the code, not the program. -/
theorem kind_ends (k : KeptKind P L W) (hg : c.vm.enableStackFrameGaps = false) (hd : ∀ m, (c.crypto.sha256 m).size ≤ 32) (hi : Obeys inner (innerSpec W))
    (hp : Starts P.prog L p) (hcu : 0 ≤ p.cu.toInt) (hq : CodeStarts k.synth.code k.synth.lay p q) (hn : (q.cu.toInt.toNat + 2) * nodeFuel < 2 ^ 62) :
    ∃ e z, runFuel k.synth.code (kindSys c inner W k.synth.lay) (Cpi.enough q) q = .halt e z ∧ (e = .outOfCompute → z.cu ≤ 0) ∧
      (e = .ok → z.getReg 0 = 1 → Stands P.prog (withInner (solanaBuiltinSyscallHandler c) inner invokes) k.synth.lay p z) ∧ TakesBack k.synth.lay p z := by
  have u := metered_units (veiled (withInner (solanaBuiltinSyscallHandler c) inner invokes) (runtimeSpec W).wide k.synth.lay) k.synth.lay.units
  obtain ⟨e, z, h, ho⟩ := Cpi.run_enough (p := k.synth.code) u.1 u.2.1 (Cpi.enough q) q (by unfold Cpi.enough; omega)
  obtain ⟨g1, g2⟩ := kept_kind_sound k c hg hd hi hp hcu hq (by unfold Cpi.enough; exact hn) h
  exact ⟨e, z, h, fun he => by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; exact ho he, g1, g2⟩

theorem kind_starts {k : KeptKind P L W} {T : Text} (hT : T.prog = k.synth.code) (hq : CodeStarts k.synth.code k.synth.lay p q) : T.Starts q :=
  ⟨by unfold RegsWf; rw [hq.size]; exact Nat.le_refl _, by rw [hT]; exact hq.pc, hq.frames⟩

/-- **Synthesized code on any verified backend.** `T` is the text of the code. The host starts the image on the program's memory (`CodeStarts`) and the image comes back. If the host reads exit code 0 and
`r0 = 1`, the program ends well from the same start. -/
theorem kind_on {Arch MState : Type} (vt : VerifiedTarget Arch MState packedSemantics) (k : KeptKind P L W) {T : Text} (hT : T.prog = k.synth.code) (o : OptPreset) {s : Arch}
    (hcode : vt.codeFits s (vt.compile s (T.ir o) (planFor (T.ir o)))) (hg : c.vm.enableStackFrameGaps = false) (hd : ∀ m, (c.crypto.sha256 m).size ≤ 32)
    (hi : Obeys inner (innerSpec W)) (hw : TargetSyscallWf inner)
    (host : vt.Host s (vt.compile s (T.ir o) (planFor (T.ir o))) (T.ir o).version (T.ir o).cfg (kindSys c inner W k.synth.lay)) {m : MState}
    (hp : Starts P.prog L p) (hcu : 0 ≤ p.cu.toInt) (hq : CodeStarts k.synth.code k.synth.lay p q) (hn : (q.cu.toInt.toNat + 2) * nodeFuel < 2 ^ 62)
    (hm : vt.adequacy.abiEntryRel host q m) :
    ∃ n m' z, 1 ≤ n ∧ StepN (vt.hostMachine host) n m m' ∧ vt.adequacy.atCleanReturn s m' ∧
      (vt.adequacy.readExitCode s m' = 0 → vt.adequacy.readRetR0 s m' = 1 → Stands P.prog (withInner (solanaBuiltinSyscallHandler c) inner invokes) k.synth.lay p z) := by
  obtain ⟨e, z, h, ho, g1, -⟩ := kind_ends k hg hd hi hp hcu hq hn
  rw [← hT] at h
  rcases image_on vt T o hcode (kindSys_targetWf c hw W k.synth.lay) host (kind_starts hT hq) hm h with ⟨n, m', h1, h2, h3, R⟩ | ⟨he, hz⟩
  · refine ⟨n, m', z, h1, h2, h3, fun h0 hr => ?_⟩
    have ok := (CpiNative.code_ok R.exit R.abort).mp h0
    exact g1 ok ((R.r0 ok).symm.trans hr)
  · exact absurd (ho he) hz

/-- **Synthesized code on x86-64.** The host calls the image that `compileFor` makes of the code. The image comes back. If the host reads exit code 0, then `z` is what it finds in memory and has for
return data. With `r0 = 1` the program ends well from `p`, and `z` holds its result, its units, its return data and its accounts (`SameEnd`); with any `r0` the journal that is found takes the accounts back. -/
theorem kind_image_x64 (k : KeptKind P L W) {T : Text} (hT : T.prog = k.synth.code) (o : OptPreset) {order : Array UInt32}
    (hcode : 3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31) (hg : c.vm.enableStackFrameGaps = false) (hd : ∀ m, (c.crypto.sha256 m).size ≤ 32)
    (hi : Obeys inner (innerSpec W)) (hw : TargetSyscallWf inner) {s : X64AdequacyBundle.Site}
    (host : X64AdequacyBundle.Host s (compileFor 2 order (T.ir o) (planFor (T.ir o))) T.ver T.cfg (kindSys c inner W k.synth.lay)) {m : X64AdequacyBundle.HostedState}
    (hp : Starts P.prog L p) (hcu : 0 ≤ p.cu.toInt) (hq : CodeStarts k.synth.code k.synth.lay p q) (hn : (q.cu.toInt.toNat + 2) * nodeFuel < 2 ^ 62)
    (hm : X64AdequacyBundle.Entered host q m) :
    ∃ n m', 1 ≤ n ∧ StepN host.machine n m m' ∧ X64Adequacy.atCleanReturn s.abi m'.1.1 ∧
      (X64Adequacy.readExitCode s.abi m'.1.1 = 0 → ∃ z, X64ProgramMem.HostReads s.abi z.mem m'.1.1 ∧ m'.2 = .of z ∧ TakesBack k.synth.lay p z ∧
        (X64Adequacy.readRetR0 s.abi m'.1.1 = 1 → Stands P.prog (withInner (solanaBuiltinSyscallHandler c) inner invokes) k.synth.lay p z)) := by
  obtain ⟨e, z, h, ho, g1, g2⟩ := kind_ends k hg hd hi hp hcu hq hn
  rw [← hT] at h
  rcases image_x64_ends T o hcode (kindSys_targetWf c hw W k.synth.lay) host (kind_starts hT hq) hm h with ⟨n, m', h1, h2, h3, R, hM, -⟩ | ⟨he, hz⟩
  · refine ⟨n, m', h1, h2, h3, fun h0 => ?_⟩
    have ok := (CpiNative.code_ok R.exit R.abort).mp h0
    obtain ⟨a, b⟩ := hM ok (metered_units _ _).1
    exact ⟨z, a, b, g2, fun hr => g1 ok ((R.r0 ok).symm.trans hr)⟩
  · exact absurd (ho he) hz

/-- **Synthesized code on ARM64**, the same. -/
theorem kind_image_arm64 (k : KeptKind P L W) {T : Text} (hT : T.prog = k.synth.code) (o : OptPreset) {order : Array UInt32}
    (hcode : (compileFor 1 order (T.ir o) (planFor (T.ir o))).code.size ≠ 0) (hg : c.vm.enableStackFrameGaps = false) (hd : ∀ m, (c.crypto.sha256 m).size ≤ 32)
    (hi : Obeys inner (innerSpec W)) (hw : TargetSyscallWf inner) {s : Arm64AdequacyBundle.Arm64Site}
    (host : Arm64AdequacyBundle.Arm64Host s (compileFor 1 order (T.ir o) (planFor (T.ir o))) T.ver T.cfg (kindSys c inner W k.synth.lay)) {m : Arm64AdequacyBundle.ArmHostedState}
    (hp : Starts P.prog L p) (hcu : 0 ≤ p.cu.toInt) (hq : CodeStarts k.synth.code k.synth.lay p q) (hn : (q.cu.toInt.toNat + 2) * nodeFuel < 2 ^ 62)
    (hm : Arm64AdequacyBundle.Entered host q m) :
    ∃ n m', 1 ≤ n ∧ StepN host.machine n m m' ∧ Arm64AdequacyBundle.atCleanReturn s m' ∧
      (Arm64AdequacyBundle.readExitCode s m' = 0 → ∃ z, Arm64ProgramSim.HostReads host.env z.mem m'.1 ∧ m'.2 = .of z ∧ TakesBack k.synth.lay p z ∧
        (Arm64AdequacyBundle.readRetR0 s m' = 1 → Stands P.prog (withInner (solanaBuiltinSyscallHandler c) inner invokes) k.synth.lay p z)) := by
  obtain ⟨e, z, h, ho, g1, g2⟩ := kind_ends k hg hd hi hp hcu hq hn
  rw [← hT] at h
  rcases image_arm64_ends T o hcode (kindSys_targetWf c hw W k.synth.lay) host (kind_starts hT hq) hm h with ⟨n, m', h1, h2, h3, R, hM⟩ | ⟨he, hz⟩
  · refine ⟨n, m', h1, h2, h3, fun h0 => ?_⟩
    have ok := (CpiNative.code_ok R.exit R.abort).mp h0
    obtain ⟨a, b⟩ := hM ok (metered_units _ _).1
    exact ⟨z, a, b, g2, fun hr => g1 ok ((R.r0 ok).symm.trans hr)⟩
  · exact absurd (ho he) hz
end

/-! ### The code that `synthesize` gives -/

/-- The code is what the verifier makes of the text. -/
theorem synthesize_verifies {P : VerifiedProgram} {L : Lims} {S : CallSpec} {seen : Seen} {apart : Bool} {most : Nat} {busy : List (Nat × Nat)} {k : Synth P L S}
    (h : synthesize P L S seen apart most busy = .ok k) : verifyProgramWithConfig P.version k.text 0 (codeConfig P.version) = .ok k.code := by
  unfold synthesize at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | cases h; done
    | (cases h; assumption)

theorem keepKind_verifies {P : Loaded} {J : KindJob} {K : Kept P J.changes} (h : keepKind P J = .ok K) :
    verifyProgramWithConfig P.prog.version K.kind.synth.text 0 (codeConfig P.prog.version) = .ok K.kind.synth.code := by
  unfold keepKind keepSeen at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | cases h; done
    | (cases h; exact synthesize_verifies (by assumption))

/-- The arguments under which a host has the code compiled. -/
theorem codeConfig_eq (ver : Version) : mkAgaveConfig 0x100000000 64 32768 0 = codeConfig ver := by cases ver <;> decide

theorem codeConfig_targetWf (ver : Version) : TargetConfigWf (codeConfig ver) := by cases ver <;> exact ⟨by decide, by decide, by decide, by decide⟩

/-- The text of a kind. -/
def kindText {P : Loaded} {J : KindJob} {K : Kept P J.changes} (h : keepKind P J = .ok K) (small : K.kind.synth.text.size / 8 < 2 ^ 23) : Text :=
  ⟨_, _, _, _, _, keepKind_verifies h, codeConfig_targetWf _, small⟩

/-- **From the runs that were seen to the bytes that run.** `keepKind` made code of some runs, and the C interface compiled its text with status 0 to `bytes`. A host that meets the contract calls `bytes`. The
image comes back, and what exit code 0 and `r0 = 1` say of the program is as in `kind_image_x64`. -/
theorem exported_kind_x64 {P : Loaded} {J : KindJob} {K : Kept P J.changes} (h : keepKind P J = .ok K) (small : K.kind.synth.text.size / 8 < 2 ^ 23)
    {workers flags : UInt32} {o : OptPreset} {hint bytes : ByteArray} (hv : Version.ofFlags flags = some P.prog.version)
    (hOk : compileCodeWithConfigCAbiPresetWorkers workers o K.kind.synth.text 0 flags 2 0x100000000 64 32768 0 hint = (0, bytes)) (hsize : 3 * bytes.size < 2 ^ 31) :
    ∃ art : CompiledArtifact, art.code = bytes ∧ ∀ {c : SyscallCfg} {inner : SyscallHandler}, c.vm.enableStackFrameGaps = false → (∀ m, (c.crypto.sha256 m).size ≤ 32) →
      Obeys inner (innerSpec J.changes) → TargetSyscallWf inner → ∀ {s : X64AdequacyBundle.Site}
        (host : X64AdequacyBundle.Host s art P.prog.version (codeConfig P.prog.version) (kindSys c inner J.changes K.kind.synth.lay)) {m : X64AdequacyBundle.HostedState} {p q : VmState},
        Starts P.prog K.lims p → 0 ≤ p.cu.toInt → CodeStarts K.kind.synth.code K.kind.synth.lay p q → (q.cu.toInt.toNat + 2) * nodeFuel < 2 ^ 62 → X64AdequacyBundle.Entered host q m →
        ∃ n m', 1 ≤ n ∧ StepN host.machine n m m' ∧ X64Adequacy.atCleanReturn s.abi m'.1.1 ∧
          (X64Adequacy.readExitCode s.abi m'.1.1 = 0 → ∃ z, X64ProgramMem.HostReads s.abi z.mem m'.1.1 ∧ m'.2 = .of z ∧ TakesBack K.kind.synth.lay p z ∧
            (X64Adequacy.readRetR0 s.abi m'.1.1 = 1 → Stands P.prog (withInner (solanaBuiltinSyscallHandler c) inner invokes) K.kind.synth.lay p z)) := by
  obtain ⟨ver, prog, hv', hp, hb, -⟩ := compileCodeWithConfigCAbiPresetWorkers_image (congrArg Prod.fst hOk)
  obtain rfl : P.prog.version = ver := Option.some.inj (hv.symm.trans hv')
  rw [codeConfig_eq] at hp
  obtain rfl : K.kind.synth.code = prog := Except.ok.inj ((keepKind_verifies h).symm.trans hp)
  replace hb := (congrArg Prod.snd hOk).symm.trans hb
  dsimp only at hb
  subst hb
  exact ⟨_, rfl, fun hg hd hi hw _ host _ _ _ hp hcu hq hn hm => kind_image_x64 (T := kindText h small) K.kind rfl o hsize hg hd hi hw host hp hcu hq hn hm⟩

end Kind

/-! ## 2. Early runs that are committed by chunks -/

section Chunks
open Trjitt.Cpi Trjitt.CpiSolana Trjitt.CpiSolanaReads Trjitt.RunReads
open Trjitt.Decompile.ChunkReads Trjitt.Decompile.EarlyKernel Trjitt.Decompile.PathWindow
open Trjitt.SkewSpan

/-- One instruction of a block: how it starts on a bank, and which bank its memory leaves. -/
structure VmOp (t : Transaction) where
  fuel : Nat
  enter : Bank → Invocation t × VmState
  leave : GuestMem → Bank → Bank

/-- How a run ended, but for its memory. -/
abbrev Ending := ExitCode × VmState

variable {t : Transaction}

abbrev VmOp.prog (_ : VmOp t) (c : Invocation t) : VerifiedProgram := c.program.program.text.prog
abbrev sysAt (t : Transaction) (d : Nat) (c : Invocation t) : SyscallHandler := cpi (CpiNative.progs fun c : Invocation t => c.program.program) (runtime t) d c
abbrev viewAt (t : Transaction) (d : Nat) (c : Invocation t) : SysView := viewOf (CpiNative.progs fun c : Invocation t => c.program.program) (runtime t) (solanaCallView t) d c

/-- **One instruction in order**, with calls into other programs `d` deep. -/
def stepBank (d : Nat) (op : VmOp t) (B : Bank) : Option (Bank × Ending) :=
  match runFuel (op.prog (op.enter B).1) (sysAt t d (op.enter B).1) op.fuel (op.enter B).2 with
  | .halt code s => some (op.leave s.mem B, code, withMem s default)
  | .cont _ => none

/-- The accounts that the chunks which the early run marked, on top of the bank at the turn, give. -/
def merged (M : SpotAccountMap) (w : Nat → Words) (P B : Bank) : Bank := fun a =>
  if a < M.numAccts then mergeAccountChunks (w a).writtenChunks (w a).shift (P a) (B a) (B a).lam else B a

/-- **What a host has checked and kept when it takes the early run of `op`** on `A` at a turn that finds `B`. `s` is how the early run ended. -/
structure Takes (M : SpotAccountMap) (w : Nat → Words) (d : Nat) (op : VmOp t) (A B : Bank) (code : ExitCode) (s : VmState) : Prop where
  ran : runFuel (op.prog (op.enter A).1) (sysAt t d (op.enter A).1) op.fuel (op.enter A).2 = .halt code s
  same : Same (op.enter A).1 (op.enter B).1
  alike : RunReads.Alike (op.enter A).2 (op.enter B).2
  layout : SameLayout (op.enter A).2.mem s.mem
  owes : ∃ x y, HostOwes M w (runReads (op.prog (op.enter A).1) (viewAt t d (op.enter A).1) (sysAt t d (op.enter A).1) op.fuel (op.enter A).2) (op.enter A).2.mem (op.enter B).2.mem A B x y
  marks : MarksWrites M w (runWrites (op.prog (op.enter A).1) (viewAt t d (op.enter A).1) (sysAt t d (op.enter A).1) op.fuel (op.enter A).2)
  tiers : ∀ a, a < M.numAccts → (w a).tier (B a).lam ≠ 0 ∧ ((w a).sameVer = true ∨ chunkMergeOk (w a).writtenChunks 0 (w a).dirtyChunks = true)
  /-- The bank is read off the memory. -/
  left : Leaves M s.mem A (op.leave s.mem A)
  turn : ∀ m, SameLayout s.mem m → Leaves M m B (op.leave m B)
  /-- Of an account the instruction changes the data only. Lamports that move are not a matter of chunks (`roomOk`). -/
  data : ∀ m a, (op.leave m B a).lam = (B a).lam ∧ (op.leave m B a).owner = (B a).owner ∧ (op.leave m B a).len = (B a).len
  others : ∀ m a, ¬ a < M.numAccts → op.leave m B a = B a

private theorem checkedChunkStep (hcr : t.sys.crypto.Sized) {M : SpotAccountMap} {w : Nat → Words} {d : Nat} {op : VmOp t} {A B : Bank} {code : ExitCode} {s : VmState} (h : Takes M w d op A B code s) :
    stepBank d op B = some (merged M w (op.leave s.mem A) B, code, withMem s default) := by
  obtain ⟨x, y, ho⟩ := h.owes
  obtain ⟨u, g1, g2⟩ := cpiSolana_chunk_commit_sound t hcr d h.same op.fuel h.alike h.layout ho h.marks h.tiers h.ran h.left
  have run := g1.ends
  have bank : op.leave u.mem B = merged M w (op.leave s.mem A) B := by
    funext a
    unfold merged
    split
    · rename_i ha
      have e := g2.data _ (h.turn _ g1.mem.layout) a ha (B a).lam
      obtain ⟨k1, k2, k3⟩ := h.data u.mem a
      revert e k1 k2 k3
      generalize op.leave u.mem B a = r
      obtain ⟨r1, r2, r3, r4⟩ := r
      rintro e rfl rfl rfl
      simp only [mergeAccountChunks] at e ⊢
      rw [← e]
    · rename_i ha; exact h.others _ _ ha
  unfold stepBank
  rw [run]
  show some (op.leave u.mem B, code, withMem u _) = _
  rw [bank, g1.rest]; rfl

def chunkPolicy (hcr : t.sys.crypto.Sized) (d : Nat) : RebasePolicy (stepBank (t := t) d) where
  checked op A early B post out := ∃ M w code s, Takes M w d op A B code s ∧
    early = op.leave s.mem A ∧ post = merged M w early B ∧ out = (code, withMem s default)
  sound := by
    rintro op A early B post out _ ⟨M, w, code, s, h, rfl, rfl, rfl⟩
    exact checkedChunkStep hcr h

/-- **An early run that is taken is a turn of a framed course**: in order the instruction would have ended the same way, and would have left the merged bank. -/
theorem chunk_turn (hcr : t.sys.crypto.Sized) {M : SpotAccountMap} {w : Nat → Words} {d : Nat} {op : VmOp t} {A B : Bank} {code : ExitCode} {s : VmState} (h : Takes M w d op A B code s) :
    FramedTurn (stepBank d) (chunkPolicy hcr d) op B (some A) (merged M w (op.leave s.mem A) B) (code, withMem s default) := by
  refine .rebased (early := op.leave s.mem A) ?_ ⟨M, w, code, s, h, rfl, rfl, rfl⟩
  unfold stepBank
  rw [h.ran]

/-- **A block of instructions**: each is either taken from an early run, on any bank that was there before, or runs in its turn. -/
inductive ChunkCourse (d : Nat) : List (VmOp t) → Bank → Bank → List Ending → Prop
  | nil (B : Bank) : ChunkCourse d [] B B []
  | early {M : SpotAccountMap} {w : Nat → Words} {op : VmOp t} {ops : List (VmOp t)} {A B C : Bank} {code : ExitCode} {s : VmState} {outs : List Ending} :
      Takes M w d op A B code s → ChunkCourse d ops (merged M w (op.leave s.mem A) B) C outs → ChunkCourse d (op :: ops) B C ((code, withMem s default) :: outs)
  | inTurn {op : VmOp t} {ops : List (VmOp t)} {B B' C : Bank} {out : Ending} {outs : List Ending} :
      stepBank d op B = some (B', out) → ChunkCourse d ops B' C outs → ChunkCourse d (op :: ops) B C (out :: outs)

/-- **Committing early runs by chunks is running the block in order**: the same bank and the same ends. -/
theorem chunkCourse_sound (hcr : t.sys.crypto.Sized) {d : Nat} {ops : List (VmOp t)} {B C : Bank} {outs : List Ending} (h : ChunkCourse d ops B C outs) :
    replayWorld (stepBank d) ops B = some (C, outs) := by
  suffices ∃ modes, FramedCourse (stepBank d) (chunkPolicy hcr d) modes ops B C outs by
    obtain ⟨_, course⟩ := this
    exact framedReplay_sound (stepBank d) course
  induction h with
  | nil B => exact ⟨[], .nil B⟩
  | early g _ ih =>
    obtain ⟨_, tail⟩ := ih
    exact ⟨_, .cons (chunk_turn hcr g) tail⟩
  | inTurn g _ ih =>
    obtain ⟨_, tail⟩ := ih
    exact ⟨_, .cons (.inTurn g) tail⟩

/-- A course of one early run. -/
theorem Takes.course (hcr : t.sys.crypto.Sized) {M : SpotAccountMap} {w : Nat → Words} {d : Nat} {op : VmOp t} {A B P : Bank} {code : ExitCode} {s : VmState} (h : Takes M w d op A B code s)
    (hP : op.leave s.mem A = P) : ChunkCourse d [op] B (merged M w P B) [(code, withMem s default)] ∧ replayWorld (stepBank d) [op] B = some (merged M w P B, [(code, withMem s default)]) := by
  subst hP
  have C := ChunkCourse.early h (.nil _)
  exact ⟨C, chunkCourse_sound hcr C⟩

/-! ### Two programs for which this holds -/

namespace Witness
open Trjitt.CpiSolanaReads.Witness

/-- The caller of `CpiSolanaReads.Witness`, on the bank with the other transaction's 7 and on the one without. -/
def op : VmOp tx where
  fuel := 20
  enter B := if (B 0).data 3072 = 7 then (first late, start late) else (first early, start early)
  leave m B := fun a => { B a with data := fun o => if a = 0 ∧ o < 4096 then m.input.data.get! (96 + o) else (B a).data o }

theorem enter_early : op.enter (bankOf early) = (first early, start early) := by
  show (if (bankOf early 0).data 3072 = 7 then (first late, start late) else (first early, start early)) = _
  exact ite_eq_right (by decide +kernel)
theorem enter_late : op.enter (bankOf late) = (first late, start late) := by
  show (if (bankOf late 0).data 3072 = 7 then (first late, start late) else (first early, start early)) = _
  exact ite_eq_left (by decide +kernel)

theorem leave_seen (s : VmState) (A : Decompile.FissionCert.Mem) : op.leave s.mem (bankOf A) = seen s A := rfl

theorem leave_others (m : GuestMem) (B : Bank) {a : Nat} (h : ¬ a < map.numAccts) : op.leave m B a = B a := by
  have h0 : a ≠ 0 := fun g => h (by rw [g]; decide)
  show ({ B a with data := fun o => if a = 0 ∧ o < 4096 then m.input.data.get! (96 + o) else (B a).data o } : AcctSt) = B a
  rw [show (fun o => if a = 0 ∧ o < 4096 then m.input.data.get! (96 + o) else (B a).data o) = (B a).data from funext fun o => ite_eq_right fun g => h0 g.1]

theorem tiers (a : Nat) (h : a < map.numAccts) :
    (words a).tier (bankOf late a).lam ≠ 0 ∧ ((words a).sameVer = true ∨ chunkMergeOk (words a).writtenChunks 0 (words a).dirtyChunks = true) := by
  have : a < 2 := h
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  · exact ⟨by decide +kernel, .inr (by decide +kernel)⟩
  · exact ⟨by decide +kernel, .inl (by decide +kernel)⟩

/-- What the merged chunks hold of a byte of the first account. -/
theorem merged_byte (s : VmState) {o : Nat} (ho : o < 4096) : (merged map words (seen s early) (bankOf late) 0).data o =
    if ((words 0).writtenChunks &&& chunkBit o.toUInt64 (words 0).shift) != 0 then s.mem.input.data.get! (96 + o) else (bankOf late 0).data o := by
  unfold merged
  rw [ite_eq_left (show 0 < map.numAccts by decide)]
  show (if _ then (if 0 = 0 ∧ o < 4096 then _ else _) else _) = _
  rw [ite_eq_left (show 0 = 0 ∧ o < 4096 from ⟨rfl, ho⟩)]

theorem marked : ((words 0).writtenChunks &&& chunkBit (72 : Nat).toUInt64 (words 0).shift != 0) = true := by decide +kernel
theorem unmarked : ¬ ((words 0).writtenChunks &&& chunkBit (3072 : Nat).toUInt64 (words 0).shift != 0) = true := by decide +kernel
theorem other : (bankOf late 0).data 3072 = 7 := by decide +kernel

theorem takes : ∃ s, Takes map words 1 op (bankOf early) (bankOf late) .ok s ∧ s.mem.input.data.get! 168 = 5 := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := caller_run
  have hz : s.mem.input.data.size = 24832 := (h2.flat .input).size.symm.trans (start_input early)
  have hW : MarksWrites map words (runWrites caller.prog (view 1 (first early)) (sys 1 (first early)) 20 (start early)) := fun p a o hp ho => by
    obtain ⟨rfl, g, rfl⟩ := origin_data ho
    cases h5 o g hp
    show (_ &&& _) ≠ (0 : UInt64); decide +kernel
  refine ⟨s, ⟨?_, ?_, ?_, ?_, ?_, ?_, tiers, ?_, ?_, fun _ _ => ⟨rfl, rfl, rfl⟩, fun m _ h => leave_others m _ h⟩, h3⟩
  · rw [enter_early]; exact h1
  · rw [enter_early, enter_late]; exact first_same early late
  · rw [enter_early, enter_late]; exact start_alike early late
  · rw [enter_early]; exact h2
  · rw [enter_early, enter_late]; exact ⟨_, _, owed h4⟩
  · rw [enter_early]; exact hW
  · rw [leave_seen]; exact seen_leaves s early hz
  · intro m hm
    exact seen_leaves { s with mem := m } late ((hm.flat .input).size.symm.trans hz)

/-- **An early run is taken** though another transaction wrote to the same account since. The course leaves the 5 of the one and the 7 of the other, and so does the replay in order. -/
theorem taken : ∃ C s, ChunkCourse 1 [op] (bankOf late) C [(.ok, withMem s default)] ∧ replayWorld (stepBank 1) [op] (bankOf late) = some (C, [(.ok, withMem s default)]) ∧
    (C 0).data 72 = 5 ∧ (C 0).data 3072 = 7 := by
  obtain ⟨s, T, h3⟩ := takes
  replace h3 : s.mem.input.data.get! (96 + 72) = 5 := h3
  obtain ⟨C, R⟩ := Takes.course (t := tx) (M := map) (w := words) (d := 1) (op := op) (A := bankOf early) (B := bankOf late) (P := seen s early) (code := .ok) (s := s)
    Trjitt.Ir.SlotSpec.crypto_default_sized T (leave_seen s early)
  refine ⟨merged map words (seen s early) (bankOf late), s, C, R, ?_, ?_⟩
  · exact (merged_byte s (o := 72) (by decide)).trans ((ite_eq_left marked).trans h3)
  · exact (merged_byte s (o := 3072) (by decide)).trans ((ite_eq_right unmarked).trans other)

end Witness
end Chunks

/-! ## 3. The size of an image -/

/-- **The size as a test of what was returned.** The export returns status 0 for an image of any size but none. A host that also asks for `3 * size < 2 ^ 31`, which is all that `image_x64` wants to know of the
bytes, needs no premise on what the compiler does. -/
theorem checked_export_x64 {I : Tiered.Source} {workers : UInt32} {o : OptPreset} {order : ByteArray} (h : (I.compile 2 workers o order).1 = 0)
    (hsize : 3 * (I.compile 2 workers o order).2.size < 2 ^ 31) :
    ∃ T, I.Text T ∧ ∀ {sys : SyscallHandler}, TargetSyscallWf sys → ∀ vm, Tiered.ReturnsX64 T sys (I.compile 2 workers o order).2 vm := by
  have E : Tiered.Export I 2 (I.compile 2 workers o order).2 := ⟨workers, o, order, h, rfl⟩
  obtain ⟨T, hT⟩ := E.text
  exact ⟨T, hT, fun hsys vm => E.returns_x64 hT hsize hsys vm⟩

#trjitt_verify_axioms kindSys_targetWf
#trjitt_verify_axioms kind_on
#trjitt_verify_axioms kind_image_x64
#trjitt_verify_axioms kind_image_arm64
#trjitt_verify_axioms keepKind_verifies
#trjitt_verify_axioms exported_kind_x64
#trjitt_verify_axioms chunk_turn
#trjitt_verify_axioms chunkCourse_sound
#trjitt_verify_axioms Witness.taken
#trjitt_verify_axioms checked_export_x64

end Trjitt.AssuranceCapstone
