-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewReadWitness
import Trjitt.UnifiedCapstone

/-! Reuse of an early result by a caller of the compiled image. The read log
is obtained by guest replay. Entry on the second run uses the target's own
ABI. The conclusion relates the actual returned bytes at every write, even
when the two inputs differ on an account the early run never opened. -/

namespace Trjitt.Unified
open Sbpf Ir Backend Backend.X64HostOracle Backend.SkewReadTrace RunReads
open ExportsProved (CheckedRows replay_rows)
open VerifiedFrontend (Pipeline)

/-- Native result at the turn from a checked read log, with a real halt
required of the early run so the fuel exception is impossible. -/
theorem sbpf_replay_ends (M : Pipeline) (T : Target) (hM : M.Headed)
    (X : ExportsProved.Text) {art : CompiledArtifact} (img : image M T (lifted X) = art)
    (fit : T.Fits art) {s : T.Site} {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : T.Host s art X.ver X.cfg sys) {m : T.State} {fuel : Nat} {a b v : VmState}
    {code : ExitCode} {C : Capacity} {L K : HostLayout} {log : List Nat}
    (table : SkewTableOk C L a.mem) (r : Regions a.mem)
    (h : Run C a.mem L (trace a.mem X.prog sys fuel a).loads K log)
    (check : CheckedRows L (trace a.mem X.prog sys fuel a).allRows log a b)
    (early : runFuel X.prog sys fuel a = .halt code v)
    (real : code = .outOfCompute → v.cu ≤ 0)
    (start : X.Starts b) (entry : T.Entered host b m) :
    ∃ w k m', runFuel X.prog sys fuel b = .halt code w ∧
      w = withMem v w.mem ∧ Follow (runWrites X.prog .all sys fuel a) a.mem b.mem v.mem w.mem ∧
      1 ≤ k ∧ StepN (T.machine host) k m m' ∧ T.Returned s m' ∧
      ExportsProved.Reads (T.exit s m') (T.units s m') (T.haltPc s m') (T.r0 s m') code v ∧
      (code = .ok → T.Finds host w.mem m' ∧ (SyscallsMetered sys → T.side m' = .of v)) := by
  obtain ⟨w, hw, rest, follow⟩ := replay_rows table r h check early
  rcases sbpf_ends M T hM X img fit hsys host start entry hw with
    ⟨k, m', pos, steps, ret, reads, final⟩ | ⟨e, more⟩
  · refine ⟨w, k, m', hw, rest, follow, pos, steps, ret, ?_, fun e => ?_⟩
    · rw [rest] at reads
      exact ⟨reads.exit, reads.abort, reads.cu, reads.haltPc, reads.r0⟩
    · obtain ⟨mem, side⟩ := final e
      rw [rest] at side
      exact ⟨mem, side⟩
  · rw [rest] at more
    exact (more (real e)).elim

#trjitt_verify_axioms sbpf_replay_ends
end Trjitt.Unified

namespace Trjitt.Unified.ReplayExample
open Sbpf Ir Backend Backend.SkewReadTrace Backend.SkewReadTrace.Example RunReads
open Backend.SkewImageWitness (cfg initial)
open Arm64SlowMem (chargeOne chargeOne_admitted)
open VerifiedFrontend (Pipeline)

/-- The turn sees a different first account and the original second account. -/
def input := turn 99 11

def program : ExportsProved.Text :=
  ⟨.v3, cfg, text, 0, prog, verified,
   ⟨rfl, by decide, by decide, by decide⟩, by decide +kernel⟩

theorem starts : program.Starts input :=
  ⟨Nat.le_refl _, by decide +kernel, rfl⟩

theorem tx : TxMem .v3 input.mem := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl,
    fun r => ?_, by decide, fun i hi => ?_, fun i j lt hj => ?_,
    fun i hi => ?_, fun i hi r => ?_⟩
  · cases r <;> decide +kernel
  · change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals decide +kernel
  · change j < 2 at hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    decide +kernel
  · change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals decide +kernel
  · change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals
      unfold X64HostOracle.guestDisjoint
      cases r <;> decide +kernel

theorem stack : X64ProgramSim.StackOk .v3 cfg input := by
  have h := X64AdequacyBundle.stackOk_canonical (ver := .v3) (cfg := cfg)
    (vm := withMem input (canonicalStackGuestMem .v3 16))
    rfl (by decide) (by decide) (by decide) rfl (by decide +kernel)
  exact ⟨h.writable, h.small, h.covers⟩

/-- Entry to the second invocation. These are the ordinary transaction
placements, whose rows have the full lengths at the start of that call. -/
def CanCall (T : Native) (art : CompiledArtifact) : Prop :=
  ∃ (s : T.Site) (host : T.Host s art .v3 cfg chargeOne) (m : T.State), T.Entered host input m

theorem entries (art : CompiledArtifact) (small : art.code.size < 2 ^ 31 - 4096) :
    CanCall x64Native art ∧ CanCall arm64Native art := by
  have hs := chargeOne_admitted.1.memory
  constructor
  · let P := X64EntryLive.txPlacement cfg.maxCallDepth input.mem (fun _ => true)
    have hp : P.Wf cfg input.mem :=
      X64EntryLive.txPlacement_wf (cfg := cfg) (by decide) tx (fun _ => true)
    have fit : art.code.size < P.codeLen := small
    let a := X64Target.arch
    let s : X64AdequacyBundle.Site := ⟨a, P.toX64Abi⟩
    let host : X64AdequacyBundle.Host s art .v3 cfg chargeOne :=
      ⟨X64HostOracle.memoryHost .v3 a.profile (X64OpSimCall.oracleEnv P.toX64Abi) hs,
       X64HostOracle.memoryHost_serves _ _ _ hs, hp.abi, hp.room, Nat.le_of_lt fit,
       fun e => (Bool.false_ne_true e).elim⟩
    have call := X64EntryLive.txEntry_call (vm := input) (prof := a.profile) (img := art.code) tx hp fit
    have entered : X64AdequacyBundle.Entered host input
        ((X64EntryLive.txEntry P art.code input, 0), .of input) :=
      ⟨call, rfl, stack, by unfold UnitsOk; decide +kernel⟩
    exact ⟨s, host, _, entered⟩
  · let P := Arm64ProgramSim.txPlacement cfg.maxCallDepth input.mem (fun _ => true)
    have hp : P.Wf art.code cfg input.mem :=
      Arm64ProgramSim.txPlacement_wf (img := art.code) (cfg := cfg) (by decide)
        (by omega) tx (fun _ => true)
    let s : Arm64AdequacyBundle.Arm64Site := ⟨P.code, P.ctx, P.frame, 0⟩
    have mem : (P.env art.code).answers = true → MemSyscalls.BuiltinMem chargeOne :=
      fun e => (Bool.false_ne_true e).elim
    let host : Arm64AdequacyBundle.Arm64Host s art .v3 cfg chargeOne :=
      { env := P.env art.code
        call := Arm64SlowMem.memoryHost .v3 _ hp.env hs mem
        serves := Arm64SlowMem.memoryHost_serves _ _ _ hs mem
        wf := hp.env, ctx := rfl, img := hp.image
        room := hp.room, deep := hp.deep
        place := ⟨hp.codeNe, by show (0x100000000 : Nat) + 2 ^ 32 ≤ 2 ^ 64; decide⟩ }
    have entered : Arm64AdequacyBundle.Entered host input
        (Arm64ProgramSim.txState P art.code 0 input, .of input) :=
      ⟨Arm64ProgramSim.txState_call (vm := input) (ra := 0) tx hp,
       Arm64ProgramSim.tx_at (vm := input) (ra := 0) hp, rfl, fun _ => stack⟩
    exact ⟨s, host, _, entered⟩

/-- A positive-length execution after the change to the unread account.
Neither the turn's guest halt nor any native execution is a premise. -/
theorem replay (M : Pipeline) (T : Target) (head : M.Headed)
    {art : CompiledArtifact} (img : image M T (lifted program) = art)
    (fit : T.Fits art) (enter : CanCall T.toNative art) :
    ∃ (s : T.Site) (host : T.Host s art program.ver program.cfg chargeOne)
      (m : T.State) (k : Nat) (t : T.State), T.Entered host input m ∧ 1 ≤ k ∧
      StepN (T.machine host) k m t ∧ T.Returned s t ∧
      T.exit s t = 0 ∧ T.units s t = 4 ∧ T.r0 s t = 11 := by
  obtain ⟨s, host, m, entry⟩ := enter
  have path : Run cap initial.mem shut
      (trace initial.mem prog chargeOne 3 initial).loads opened [1] := once.2.2.2.1
  have check : ExportsProved.CheckedRows shut
      (trace initial.mem prog chargeOne 3 initial).allRows [1] initial input := replay_witness.2.1
  obtain ⟨_, k, t, _, _, _, pos, steps, ret, reads, _⟩ :=
    sbpf_replay_ends M T head program img fit (s := s) (fuel := 3)
      (a := initial) (b := input) (v := result) (code := .ok) (m := m)
      chargeOne_admitted.2 host
      ready.1.skew ready.2 path check finishes.1 (fun e => by cases e) starts entry
  exact ⟨s, host, m, k, t, entry, pos, steps, ret,
    reads.exit (by decide), reads.cu, reads.r0 rfl⟩

#trjitt_verify_axioms starts
#trjitt_verify_axioms tx
#trjitt_verify_axioms stack
#trjitt_verify_axioms entries
#trjitt_verify_axioms replay
end Trjitt.Unified.ReplayExample
