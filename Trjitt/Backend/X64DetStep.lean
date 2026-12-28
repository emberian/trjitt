-- SPDX-License-Identifier: Apache-2.0
import Trjitt.SkewReadTouched
import Trjitt.Backend.X64Adequacy
import Trjitt.Backend.X64HostOracle
import Trjitt.Backend.X64SyscallHost

/-!
# Determinism and clean-return uniqueness for `X64Arch.oracleMachine`

Proves three reusable facts over unmodified `ZellicX86.step`:
1. `noQuiet_syscall`: no Linux system call in `ZellicX86.syscall` ever returns `.running _ none`
   (every syscall either stops the process or emits a syscall `Event`).
2. `MapFixed`: page table `mem.map`, absence of `growsDown` mappings, private backings, and
   default signal dispositions are preserved by every quiet `X64Arch.machine.step`, and any state
   at an address whose page does not allow `.fetch` cannot take a quiet `X64Arch.machine.step`.
3. `x64_det_unique_return`: any deterministic `HostCallContract` preserving `MapFixed` has a
   unique clean return (`atCleanReturn`) from any `MapFixed` initial state whose page table
   forbids execution outside `env.code`.
-/

set_option autoImplicit false

namespace Trjitt.Backend.X64DetStep

open ZellicX86
open Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.X64Encoder (rsp)
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64Adequacy Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64OpSimCall (oracleEnv)

/-! ## 1. Forward-invariant uniqueness of stops -/

theorem forward_det_unique_return {S : Type} (M : HostMachine S) (Inv Stop : S → Prop)
    (hinv : ∀ s t, Inv s → M.step s t → Inv t)
    (hdet : ∀ s t₁ t₂, Inv s → M.step s t₁ → M.step s t₂ → t₁ = t₂)
    (hstop_end : ∀ s t, Inv s → Stop s → ¬ M.step s t)
    {k₁ k₂ : Nat} {s t₁ t₂ : S} (hs : Inv s)
    (r₁ : StepN M k₁ s t₁) (r₂ : StepN M k₂ s t₂)
    (h₁ : Stop t₁) (h₂ : Stop t₂) : t₁ = t₂ ∧ k₁ = k₂ := by
  induction r₁ generalizing k₂ t₂ with
  | zero =>
    cases r₂ with
    | zero => exact ⟨rfl, rfl⟩
    | succ hstep _ => exact absurd hstep (hstop_end _ _ hs h₁)
  | @succ n a b c hstep₁ r₁' ih =>
    cases r₂ with
    | zero => exact absurd hstep₁ (hstop_end _ _ hs h₂)
    | @succ m _ d _ hstep₂ r₂' =>
      have heq : b = d := hdet a b d hs hstep₁ hstep₂
      subst heq
      obtain ⟨ht, hk⟩ := ih (hinv a b hs hstep₁) r₂' h₁ h₂
      exact ⟨ht, congrArg Nat.succ hk⟩

/-! ## 2. `NoQuietRun` combinators and `noQuiet_syscall` -/

/-- No execution path of `r` yields `.running _ none`. -/
abbrev NoQuietRun (r : Req StepResult) : Prop :=
  ReqAll (fun sr => ∀ t, sr ≠ .running t none) r

theorem reqAll_true {α : Type} (r : Req α) : ReqAll (fun _ => True) r := by
  induction r with
  | pure _ => exact .pure trivial
  | ask _ _ ih => exact .ask ih

theorem reqAll_bind_any {α β : Type} {P : β → Prop} {r : Req α} {f : α → Req β}
    (hf : ∀ x, ReqAll P (f x)) : ReqAll P (r >>= f) :=
  ReqAll.bind (reqAll_true r) (fun x _ => hf x)

theorem noQuiet_ite {c : Prop} [Decidable c] {a b : Req StepResult}
    (ha : c → NoQuietRun a) (hb : ¬ c → NoQuietRun b) : NoQuietRun (if c then a else b) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ha h
  · rw [ite_eq_right h]; exact hb h

theorem noQuiet_dite {c : Prop} [Decidable c] {a : c → Req StepResult} {b : ¬ c → Req StepResult}
    (ha : ∀ h, NoQuietRun (a h)) (hb : ∀ h, NoQuietRun (b h)) : NoQuietRun (if h : c then a h else b h) := by
  by_cases h : c
  · rw [dite_eq_left h]; exact ha h
  · rw [dite_eq_right h]; exact hb h

theorem noQuiet_pure_sysReturn {s : State} {ret : BitVec 64} {a b : List Byte} :
    NoQuietRun (Pure.pure (sysReturn s ret a b)) :=
  ReqAll.pure (fun _ h => by simp [sysReturn] at h)

theorem noQuiet_pure_stopped {o : Outcome} :
    NoQuietRun (Pure.pure (.stopped o)) :=
  ReqAll.pure (fun _ h => by cases h)

theorem noQuiet_pure_running_some {s : State} {ev : Event} :
    NoQuietRun (Pure.pure (.running s (some ev))) :=
  ReqAll.pure (fun _ h => by cases h)

theorem noQuiet_handleSignals_some (prof : Profile) (trap : Option TrapRec) (ev : Event) :
    ∀ (fuel : Nat) (wrote : Bool) (s : State), NoQuietRun (handleSignals prof trap (some ev) fuel wrote s)
  | 0, _, _ => noQuiet_pure_stopped
  | fuel + 1, wrote, s => by
    unfold handleSignals
    dsimp only
    cases nextSignal s with
    | none =>
      dsimp only
      cases wrote with
      | false => exact noQuiet_pure_running_some
      | true => exact noQuiet_pure_stopped
    | some p =>
      rcases p with ⟨q, s₁⟩
      dsimp only
      cases (s₁.proc.sighand q.info.signo).disp with
      | ignore =>
        dsimp only
        exact noQuiet_handleSignals_some prof trap ev fuel wrote s₁
      | default =>
        dsimp only
        refine noQuiet_ite (fun _ => noQuiet_handleSignals_some prof trap ev fuel wrote s₁) fun _ => ?_
        cases defaultAction q.info.signo with
        | term | core | stop => exact noQuiet_pure_stopped
        | ign | cont => exact noQuiet_handleSignals_some prof trap ev fuel wrote s₁
      | handler h =>
        dsimp only
        cases wrote with
        | true => exact noQuiet_pure_stopped
        | false =>
          refine reqAll_bind_any fun fr => ?_
          cases fr with
          | ok s₃ => exact noQuiet_handleSignals_some prof trap ev fuel false s₃
          | stop o => exact noQuiet_pure_stopped
          | failed s₃ w => exact noQuiet_handleSignals_some prof trap ev fuel w _

theorem noQuiet_deliverSignals_some (prof : Profile) (trap : Option TrapRec) (ev : Event) (s : State) :
    NoQuietRun (deliverSignals prof trap (some ev) s) :=
  noQuiet_handleSignals_some prof trap ev _ false s

theorem noQuiet_sysReturnSignals (prof : Profile) (s₀ s : State) (ret : BitVec 64) (bs : List Byte) :
    NoQuietRun (sysReturnSignals prof s₀ s ret bs) :=
  noQuiet_deliverSignals_some prof none _ _

theorem noQuiet_writeSignal_match {s : State} {sig : Signal} {err : Nat} :
    NoQuietRun (match writeSignal s sig with
      | .running s' _ => Pure.pure (sysReturn s' (errRet err) [] [])
      | r => Pure.pure r) := by
  cases writeSignal s sig with
  | running s' ev => exact noQuiet_pure_sysReturn
  | stopped o => exact noQuiet_pure_stopped

theorem noQuiet_partGrown : NoQuietRun writeFile.partGrown := by
  unfold writeFile.partGrown; exact noQuiet_pure_stopped

theorem noQuiet_fsizeLimit (s : State) (f : OpenFile) (n : Nat) (off? : Option Nat) :
    ReqAll (fun r => match r with | .error sr => ∀ t, sr ≠ .running t none | .ok _ => True)
      (fsizeLimit s f n off?) := by
  unfold fsizeLimit
  dsimp only
  cases f.map with
  | pages id =>
    dsimp only
    by_cases h1 : (!s.proc.mm.mem.files.regular id || n = 0 || (s.proc.signal.rlimits RLIMIT_FSIZE).cur = RLIM_INFINITY)
    · rw [ite_eq_left h1]; exact .pure (by trivial)
    · rw [ite_eq_right h1]
      by_cases h2 : (if (s.proc.opens.pos f).append = true then s.proc.mm.mem.files.size id else off?.getD (s.proc.opens.pos f).offset) <
          (s.proc.signal.rlimits RLIMIT_FSIZE).cur.toNat
      · rw [ite_eq_left h2]; exact .pure (by trivial)
      · rw [ite_eq_right h2]
        refine reqAll_bind_any fun ans => ?_
        cases ans with
        | some e => exact .pure (fun _ h => by simp [sysReturn] at h)
        | none =>
          cases writeSignal s Signal.SIGXFSZ with
          | running s' _ => exact .pure (fun _ h => by simp [sysReturn] at h)
          | stopped o => exact .pure (fun _ h => by cases h)
  | _ => exact .pure (by trivial)

theorem noQuiet_writeFile_answer (s : State) (f : OpenFile) (target : Option FileId) (bs : List Byte)
    (off? : Option Nat) (efault grows : Bool) {n : Nat} (r : WriteResult n) :
    NoQuietRun (writeFile.answer s f target bs off? efault grows r) := by
  unfold writeFile.answer
  cases r with
  | wrote k _ =>
    dsimp only
    refine noQuiet_ite (fun _ => noQuiet_partGrown) fun _ => ?_
    exact noQuiet_ite (fun _ => noQuiet_pure_sysReturn) (fun _ => noQuiet_pure_sysReturn)
  | error e =>
    dsimp only
    exact noQuiet_ite (fun _ => noQuiet_partGrown) (fun _ => noQuiet_pure_sysReturn)
  | brokenPipe =>
    dsimp only
    exact noQuiet_ite (fun _ => noQuiet_partGrown) (fun _ => noQuiet_writeSignal_match)
  | fileTooBig =>
    dsimp only
    refine noQuiet_ite (fun _ => noQuiet_partGrown) fun _ => ?_
    exact noQuiet_ite (fun _ => noQuiet_pure_sysReturn) (fun _ => noQuiet_writeSignal_match)

/-- Top-level structural solver for `NoQuietRun`: matches `pure (sysReturn ...)`, `pure (.stopped ...)`,
    `ite`, `dite`, beta/zeta reductions (`dsimp only`), and `>>=` at the head before ever falling back to `split`. -/
local macro "close_no_quiet" : tactic =>
  `(tactic| repeat (first
    | exact noQuiet_pure_sysReturn
    | exact noQuiet_pure_stopped
    | exact noQuiet_pure_running_some
    | exact noQuiet_deliverSignals_some _ _ _ _
    | exact noQuiet_sysReturnSignals _ _ _ _ _
    | exact noQuiet_writeFile_answer _ _ _ _ _ _ _ _
    | exact noQuiet_writeSignal_match
    | exact noQuiet_partGrown
    | (refine noQuiet_ite (fun _ => ?_) (fun _ => ?_))
    | (refine noQuiet_dite (fun _ => ?_) (fun _ => ?_))
    | dsimp only
    | (apply reqAll_bind_any; intro _)
    | split))

theorem noQuiet_deliverRead (prof : Profile) (s : State) (buf : Addr) (bs : List Byte) (done : State → State) :
    NoQuietRun (deliverRead prof s buf bs done) := by
  unfold deliverRead; close_no_quiet

theorem noQuiet_readPagesAt (prof : Profile) (s : State) (f : OpenFile) (id : FileId) (buf : Addr)
    (count off : Nat) (done : Nat → State → State) :
    NoQuietRun (readPagesAt prof s f id buf count off done) := by
  unfold readPagesAt
  refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
  refine reqAll_bind_any fun r => ?_
  cases r with
  | none => exact noQuiet_deliverRead prof s buf _ _
  | some p => exact noQuiet_ite (fun _ => noQuiet_pure_sysReturn) (fun _ => noQuiet_deliverRead prof s buf _ _)

theorem noQuiet_readPages (prof : Profile) (s : State) (f : OpenFile) (id : FileId) (buf : Addr) (count : Nat) :
    NoQuietRun (readPages prof s f id buf count) := by
  unfold readPages
  exact noQuiet_readPagesAt prof s f id buf count _ _

theorem noQuiet_writeFile (prof : Profile) (s : State) (f : OpenFile) (buf : Addr) (count : Nat) (off? : Option Nat) :
    NoQuietRun (writeFile prof s f buf count off?) := by
  unfold writeFile
  refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
  refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
  refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
  refine ReqAll.bind (noQuiet_fsizeLimit s f (min count maxRwCount) off?) fun res hres => ?_
  cases res with
  | error sr => exact ReqAll.pure hres
  | ok n =>
    refine reqAll_bind_any fun s' => ?_
    dsimp only
    refine noQuiet_ite (fun _ => noQuiet_pure_stopped) fun _ => ?_
    refine noQuiet_ite (fun _ => reqAll_bind_any fun r => noQuiet_writeFile_answer _ _ _ _ _ _ _ r) fun _ => ?_
    cases f.map <;> exact reqAll_bind_any fun r => noQuiet_writeFile_answer _ _ _ _ _ _ _ r

theorem noQuiet_writevFile (prof : Profile) (s : State) (f : OpenFile) :
    NoQuietRun (writevFile prof s f) := by
  unfold writevFile
  refine reqAll_bind_any fun p => ?_
  rcases p with ⟨s₁, imported⟩
  cases imported with
  | error e => exact noQuiet_pure_sysReturn
  | ok vs =>
    dsimp only
    refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
    refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
    refine ReqAll.bind (noQuiet_fsizeLimit s₁ f _ none) fun res hres => ?_
    cases res with
    | error sr => exact ReqAll.pure hres
    | ok n =>
      dsimp only
      refine noQuiet_ite (fun _ => noQuiet_pure_stopped) fun _ => ?_
      refine reqAll_bind_any fun p₂ => ?_
      rcases p₂ with ⟨s₂, bs⟩
      dsimp only
      refine noQuiet_ite (fun _ => reqAll_bind_any fun r => noQuiet_writeFile_answer _ _ _ _ _ _ _ r) fun _ => ?_
      cases f.map <;> exact reqAll_bind_any fun r => noQuiet_writeFile_answer _ _ _ _ _ _ _ r

theorem noQuiet_dupTo (s : State) (old new : Nat) (cloexec : Bool) :
    NoQuietRun (dupTo s old new cloexec) := by
  unfold dupTo; close_no_quiet

theorem noQuiet_sendSelf (prof : Profile) (s : State) (sig : Signal) (code : BitVec 32) (toThread : Bool) :
    NoQuietRun (sendSelf prof s sig code toThread) := by
  unfold sendSelf; close_no_quiet

theorem noQuiet_sysMmapHuge (prof : Profile) (s : State) : NoQuietRun (sysMmapHuge prof s) := by
  unfold sysMmapHuge; close_no_quiet

theorem noQuiet_sysGettimeofday (prof : Profile) (s : State) : NoQuietRun (sysGettimeofday prof s) := by
  unfold sysGettimeofday; close_no_quiet

theorem noQuiet_sysTime (prof : Profile) (s : State) : NoQuietRun (sysTime prof s) := by
  unfold sysTime; close_no_quiet

theorem noQuiet_sysGetcpu (prof : Profile) (s : State) : NoQuietRun (sysGetcpu prof s) := by
  unfold sysGetcpu; close_no_quiet

theorem noQuiet_sysRead (prof : Profile) (s : State) : NoQuietRun (sysRead prof s) := by
  unfold sysRead
  repeat (first
    | exact noQuiet_readPages prof s _ _ _ _
    | exact noQuiet_deliverRead prof s _ _ _
    | exact noQuiet_pure_sysReturn
    | (refine noQuiet_ite (fun _ => ?_) (fun _ => ?_))
    | dsimp only
    | (apply reqAll_bind_any; intro _)
    | split)

theorem noQuiet_sysWrite (prof : Profile) (s : State) : NoQuietRun (sysWrite prof s) := by
  unfold sysWrite
  repeat (first
    | exact noQuiet_writeFile prof s _ _ _ _
    | exact noQuiet_pure_sysReturn
    | dsimp only
    | split)

theorem noQuiet_sysPread64 (prof : Profile) (s : State) : NoQuietRun (sysPread64 prof s) := by
  unfold sysPread64
  repeat (first
    | exact noQuiet_readPagesAt prof s _ _ _ _ _ _
    | exact noQuiet_deliverRead prof s _ _ _
    | exact noQuiet_pure_sysReturn
    | exact noQuiet_pure_stopped
    | (refine noQuiet_ite (fun _ => ?_) (fun _ => ?_))
    | dsimp only
    | (apply reqAll_bind_any; intro _)
    | split)

theorem noQuiet_sysPwrite64 (prof : Profile) (s : State) : NoQuietRun (sysPwrite64 prof s) := by
  unfold sysPwrite64
  repeat (first
    | exact noQuiet_writeFile prof s _ _ _ _
    | exact noQuiet_pure_sysReturn
    | exact noQuiet_pure_stopped
    | (refine noQuiet_ite (fun _ => ?_) (fun _ => ?_))
    | dsimp only
    | (apply reqAll_bind_any; intro _)
    | split)

theorem noQuiet_sysWritev (prof : Profile) (s : State) : NoQuietRun (sysWritev prof s) := by
  unfold sysWritev
  repeat (first
    | exact noQuiet_writevFile prof s _
    | exact noQuiet_pure_sysReturn
    | (refine noQuiet_ite (fun _ => ?_) (fun _ => ?_))
    | dsimp only
    | (apply reqAll_bind_any; intro _)
    | split)

theorem noQuiet_sysMmap (prof : Profile) (s : State) : NoQuietRun (sysMmap prof s) := by
  unfold sysMmap
  repeat (first
    | exact noQuiet_sysMmapHuge prof s
    | exact noQuiet_pure_sysReturn
    | exact noQuiet_pure_stopped
    | exact noQuiet_deliverSignals_some _ _ _ _
    | exact noQuiet_sysReturnSignals _ _ _ _ _
    | (refine noQuiet_ite (fun _ => ?_) (fun _ => ?_))
    | (refine noQuiet_dite (fun _ => ?_) (fun _ => ?_))
    | dsimp only
    | (apply reqAll_bind_any; intro _)
    | split)

private theorem noQuiet_rseq_tail (r : StepResult) :
    NoQuietRun (match r with | .running s₃ _ => Pure.pure (sysReturn s₃ 0 [] []) | r => Pure.pure r) := by
  cases r with
  | running _ _ => exact noQuiet_pure_sysReturn
  | stopped _ => exact noQuiet_pure_stopped

theorem noQuiet_sysRseq (prof : Profile) (s : State) : NoQuietRun (sysRseq prof s) := by
  unfold sysRseq
  repeat (first
    | exact noQuiet_rseq_tail _
    | exact noQuiet_pure_sysReturn
    | exact noQuiet_pure_stopped
    | (refine noQuiet_ite (fun _ => ?_) (fun _ => ?_))
    | dsimp only
    | (apply reqAll_bind_any; intro _)
    | split)

theorem noQuiet_sysKill (prof : Profile) (s : State) : NoQuietRun (sysKill prof s) := by
  unfold sysKill
  repeat (first
    | exact noQuiet_sendSelf prof s _ _ _
    | exact noQuiet_pure_sysReturn
    | exact noQuiet_pure_stopped
    | (refine noQuiet_ite (fun _ => ?_) (fun _ => ?_))
    | dsimp only
    | split)

theorem noQuiet_sysTgkill (prof : Profile) (s : State) (tgid : Option Int) (tid sig : Int) :
    NoQuietRun (sysTgkill prof s tgid tid sig) := by
  unfold sysTgkill
  repeat (first
    | exact noQuiet_sendSelf prof s _ _ _
    | exact noQuiet_pure_sysReturn
    | exact noQuiet_pure_stopped
    | (refine noQuiet_ite (fun _ => ?_) (fun _ => ?_))
    | dsimp only
    | split)

private theorem noQuiet_sysClose (s : State) : NoQuietRun (sysClose s) := by unfold sysClose; close_no_quiet
private theorem noQuiet_sysFstat (prof : Profile) (s : State) : NoQuietRun (sysFstat prof s) := by
  unfold sysFstat
  dsimp only
  cases s.proc.files.desc (arg32 s.cpu.gpr.rdi) with
  | none => exact noQuiet_pure_sysReturn
  | some _ =>
    refine reqAll_bind_any fun r => ?_
    cases r with
    | error _ => exact noQuiet_pure_sysReturn
    | ok _ => exact reqAll_bind_any fun _ => noQuiet_pure_sysReturn
private theorem noQuiet_sysLseek (s : State) : NoQuietRun (sysLseek s) := by unfold sysLseek; close_no_quiet
private theorem noQuiet_sysMprotect (feat : Features) (s : State) : NoQuietRun (sysMprotect feat s) := by unfold sysMprotect; close_no_quiet
private theorem noQuiet_sysMunmap (feat : Features) (s : State) : NoQuietRun (sysMunmap feat s) := by unfold sysMunmap; close_no_quiet
private theorem noQuiet_sysBrk (feat : Features) (s : State) : NoQuietRun (sysBrk feat s) := by unfold sysBrk; close_no_quiet
private theorem noQuiet_sysRtSigaction (prof : Profile) (s : State) : NoQuietRun (sysRtSigaction prof s) := by
  unfold sysRtSigaction
  dsimp only
  refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
  refine noQuiet_ite (fun _ => ?_) (fun _ => ?_)
  · refine reqAll_bind_any fun x => ?_
    cases x.2 with
    | none => exact noQuiet_pure_sysReturn
    | some _ =>
      refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
      refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
      exact reqAll_bind_any fun _ => noQuiet_pure_sysReturn
  · refine reqAll_bind_any fun _ => reqAll_bind_any fun x => ?_
    cases x.2 with
    | none => exact noQuiet_pure_sysReturn
    | some _ =>
      refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
      refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
      exact reqAll_bind_any fun _ => noQuiet_pure_sysReturn
private theorem noQuiet_sysRtSigprocmask (prof : Profile) (s : State) : NoQuietRun (sysRtSigprocmask prof s) := by unfold sysRtSigprocmask; close_no_quiet
private theorem noQuiet_sysRtSigreturn (prof : Profile) (s : State) : NoQuietRun (sysRtSigreturn prof s) := by unfold sysRtSigreturn; close_no_quiet
private theorem noQuiet_sysIoctl (prof : Profile) (s : State) : NoQuietRun (sysIoctl prof s) := by unfold sysIoctl; close_no_quiet
private theorem noQuiet_sysMremap (feat : Features) (gap : Nat) (s : State) : NoQuietRun (sysMremap feat gap s) := by unfold sysMremap; close_no_quiet
private theorem noQuiet_sysMadvise (prof : Profile) (s : State) : NoQuietRun (sysMadvise prof s) := by unfold sysMadvise; close_no_quiet
private theorem noQuiet_sysDup (s : State) : NoQuietRun (sysDup s) := by unfold sysDup; close_no_quiet
private theorem noQuiet_sysDup2 (s : State) : NoQuietRun (sysDup2 s) := by
  unfold sysDup2; repeat (first | exact noQuiet_dupTo s _ _ _ | exact noQuiet_pure_sysReturn | (refine noQuiet_ite (fun _ => ?_) (fun _ => ?_)) | (split; try dsimp only))
private theorem noQuiet_sysFcntl (s : State) : NoQuietRun (sysFcntl s) := by unfold sysFcntl; close_no_quiet
private theorem noQuiet_sysGetrlimit (prof : Profile) (s : State) : NoQuietRun (sysGetrlimit prof s) := by unfold sysGetrlimit; close_no_quiet
private theorem noQuiet_sysRtSigpending (prof : Profile) (s : State) : NoQuietRun (sysRtSigpending prof s) := by unfold sysRtSigpending; close_no_quiet
private theorem noQuiet_sysSigaltstack (prof : Profile) (s : State) : NoQuietRun (sysSigaltstack prof s) := by
  unfold sysSigaltstack
  dsimp only
  refine noQuiet_ite (fun _ => ?_) (fun _ => ?_)
  all_goals
    refine reqAll_bind_any fun x => ?_
    refine noQuiet_ite (fun _ => ?_) (fun _ => ?_)
    · refine reqAll_bind_any fun r => ?_
      cases r with
      | error _ => exact noQuiet_pure_sysReturn
      | ok _ =>
        refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
        exact reqAll_bind_any fun _ => noQuiet_pure_sysReturn
    · cases x.2 with
      | none =>
        refine reqAll_bind_any fun r => ?_
        cases r with
        | error _ => exact noQuiet_pure_sysReturn
        | ok _ =>
          refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
          exact reqAll_bind_any fun _ => noQuiet_pure_sysReturn
      | some _ =>
        refine reqAll_bind_any fun r => ?_
        cases r with
        | error _ => exact noQuiet_pure_sysReturn
        | ok _ =>
          refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
          exact reqAll_bind_any fun _ => noQuiet_pure_sysReturn
private theorem noQuiet_sysPrctl (prof : Profile) (s : State) : NoQuietRun (sysPrctl prof s) := by unfold sysPrctl; close_no_quiet
private theorem noQuiet_sysArchPrctl (prof : Profile) (s : State) : NoQuietRun (sysArchPrctl prof s) := by unfold sysArchPrctl; close_no_quiet
private theorem noQuiet_sysSetrlimit (prof : Profile) (s : State) : NoQuietRun (sysSetrlimit prof s) := by unfold sysSetrlimit; close_no_quiet
private theorem noQuiet_sysFutex (prof : Profile) (s : State) : NoQuietRun (sysFutex prof s) := by unfold sysFutex; close_no_quiet
private theorem noQuiet_sysClockGettime (prof : Profile) (s : State) : NoQuietRun (sysClockGettime prof s) := by unfold sysClockGettime; close_no_quiet
private theorem noQuiet_sysOpenat (prof : Profile) (s : State) : NoQuietRun (sysOpenat prof s) := by
  unfold sysOpenat
  dsimp only
  refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
  refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
  refine reqAll_bind_any fun x => ?_
  cases x.2 with
  | error _ => exact noQuiet_pure_sysReturn
  | ok p =>
    cases p with
    | nil => exact noQuiet_pure_sysReturn
    | cons _ _ =>
      refine reqAll_bind_any fun r => ?_
      cases r with
      | error _ => exact noQuiet_pure_sysReturn
      | ok _ =>
        dsimp only
        split
        · exact noQuiet_pure_sysReturn
        · refine noQuiet_ite (fun _ => noQuiet_pure_stopped) fun _ => ?_
          refine reqAll_bind_any fun r' => ?_
          cases r' <;> exact noQuiet_pure_sysReturn

private theorem noQuiet_sysReadlinkat (prof : Profile) (s : State) : NoQuietRun (sysReadlinkat prof s) := by
  unfold sysReadlinkat
  dsimp only
  refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
  refine reqAll_bind_any fun x => ?_
  cases x.2 with
  | error _ => exact noQuiet_pure_sysReturn
  | ok p =>
    dsimp only
    by_cases h1 : p.head? = some 0x2f ∨ argInt s.cpu.gpr.rdi = AT_FDCWD
    · rw [ite_eq_left h1]
      dsimp only
      refine reqAll_bind_any fun r => ?_
      cases r with
      | error _ => exact noQuiet_pure_sysReturn
      | target _ => exact reqAll_bind_any fun _ => noQuiet_pure_sysReturn
      | procExe _ =>
        exact noQuiet_ite (fun _ => reqAll_bind_any fun _ => noQuiet_pure_sysReturn) (fun _ => noQuiet_pure_sysReturn)
    · rw [ite_eq_right h1]
      cases (if argInt s.cpu.gpr.rdi < 0 then none else x.1.proc.files.desc (argInt s.cpu.gpr.rdi).toNat) with
      | none => exact noQuiet_pure_sysReturn
      | some _ =>
        dsimp only
        refine reqAll_bind_any fun r => ?_
        cases r with
        | error _ => exact noQuiet_pure_sysReturn
        | target _ => exact reqAll_bind_any fun _ => noQuiet_pure_sysReturn
        | procExe _ =>
          exact noQuiet_ite (fun _ => reqAll_bind_any fun _ => noQuiet_pure_sysReturn) (fun _ => noQuiet_pure_sysReturn)
private theorem noQuiet_sysSetRobustList (s : State) : NoQuietRun (sysSetRobustList s) := by unfold sysSetRobustList; close_no_quiet
private theorem noQuiet_sysDup3 (s : State) : NoQuietRun (sysDup3 s) := by
  unfold sysDup3; repeat (first | exact noQuiet_dupTo s _ _ _ | exact noQuiet_pure_sysReturn | (refine noQuiet_ite (fun _ => ?_) (fun _ => ?_)) | (split; try dsimp only))
private theorem noQuiet_sysPrlimit (prof : Profile) (s : State) : NoQuietRun (sysPrlimit prof s) := by
  unfold sysPrlimit
  dsimp only
  refine noQuiet_ite (fun _ => ?_) (fun _ => ?_)
  · refine reqAll_bind_any fun x => ?_
    cases x.2 with
    | none => exact noQuiet_pure_sysReturn
    | some nl =>
      refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
      refine noQuiet_ite (fun _ => noQuiet_pure_stopped) fun _ => ?_
      refine noQuiet_dite (fun _ => ?_) (fun _ => noQuiet_pure_sysReturn)
      cases nl <;> refine reqAll_bind_any fun r => ?_ <;> cases r with
      | error _ => exact noQuiet_pure_sysReturn
      | ok _ =>
        refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
        exact reqAll_bind_any fun _ => noQuiet_pure_sysReturn
  · refine reqAll_bind_any fun _ => reqAll_bind_any fun x => ?_
    cases x.2 with
    | none => exact noQuiet_pure_sysReturn
    | some nl =>
      refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
      refine noQuiet_ite (fun _ => noQuiet_pure_stopped) fun _ => ?_
      refine noQuiet_dite (fun _ => ?_) (fun _ => noQuiet_pure_sysReturn)
      cases nl <;> refine reqAll_bind_any fun r => ?_ <;> cases r with
      | error _ => exact noQuiet_pure_sysReturn
      | ok _ =>
        refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
        exact reqAll_bind_any fun _ => noQuiet_pure_sysReturn
private theorem noQuiet_sysGetrandom (prof : Profile) (s : State) : NoQuietRun (sysGetrandom prof s) := by unfold sysGetrandom; close_no_quiet

/-- **No Linux system call in `ZellicX86.syscall` ever returns `.running _ none`.** -/
theorem noQuiet_syscall (prof : Profile) (s : State) : NoQuietRun (syscall prof s) := by
  unfold syscall
  dsimp only
  refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
  refine noQuiet_ite (fun _ => noQuiet_ite (fun _ => noQuiet_pure_stopped) (fun _ => noQuiet_pure_sysReturn)) fun _ => ?_
  refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
  refine noQuiet_ite (fun _ => noQuiet_pure_sysReturn) fun _ => ?_
  split
  · exact noQuiet_sysRead prof s
  · exact noQuiet_sysWrite prof s
  · exact noQuiet_sysClose s
  · exact noQuiet_sysFstat prof s
  · exact noQuiet_sysLseek s
  · exact noQuiet_sysMmap prof s
  · exact noQuiet_sysMprotect prof.feat s
  · exact noQuiet_sysMunmap prof.feat s
  · exact noQuiet_sysBrk prof.feat s
  · exact noQuiet_sysRtSigaction prof s
  · exact noQuiet_sysRtSigprocmask prof s
  · exact noQuiet_sysRtSigreturn prof s
  · exact noQuiet_sysIoctl prof s
  · exact noQuiet_sysPread64 prof s
  · exact noQuiet_sysPwrite64 prof s
  · exact noQuiet_sysWritev prof s
  · exact noQuiet_sysMremap prof.feat prof.linux.stackGuardGap s
  · exact noQuiet_sysMadvise prof s
  · exact noQuiet_sysDup s
  · exact noQuiet_sysDup2 s
  · unfold sysGetpid; exact noQuiet_pure_sysReturn
  · exact noQuiet_sysKill prof s
  · exact noQuiet_sysFcntl s
  · exact noQuiet_sysGettimeofday prof s
  · exact noQuiet_sysGetrlimit prof s
  · exact noQuiet_sysRtSigpending prof s
  · exact noQuiet_sysSigaltstack prof s
  · exact noQuiet_sysPrctl prof s
  · exact noQuiet_sysArchPrctl prof s
  · exact noQuiet_sysSetrlimit prof s
  · unfold sysGetpid; exact noQuiet_pure_sysReturn
  · exact noQuiet_sysTgkill prof s _ _ _
  · exact noQuiet_sysTime prof s
  · exact noQuiet_sysFutex prof s
  · unfold sysSetTidAddress; exact noQuiet_pure_sysReturn
  · exact noQuiet_sysClockGettime prof s
  · exact noQuiet_sysTgkill prof s _ _ _
  · exact noQuiet_sysOpenat prof s
  · exact noQuiet_sysReadlinkat prof s
  · exact noQuiet_sysSetRobustList s
  · exact noQuiet_sysDup3 s
  · exact noQuiet_sysPrlimit prof s
  · exact noQuiet_sysGetcpu prof s
  · exact noQuiet_sysGetrandom prof s
  · exact noQuiet_sysRseq prof s
  · exact noQuiet_pure_stopped
  · exact noQuiet_pure_stopped
  · exact noQuiet_pure_stopped

/-! ## 3. `MapFixed` invariant and non-executable fetch halt -/

/-- Page table, absence of `growsDown` mappings, private backings, and default signal
    dispositions (preserved across all quiet `X64Arch.machine` steps). -/
structure MapFixed (map0 : PageNum → Option Mapping) (s : State) : Prop where
  map    : s.proc.mm.mem.map = map0
  noGrow : ∀ p m, map0 p = some m → m.growsDown = false
  priv   : ∀ p m, map0 p = some m → ∃ f, s.proc.mm.mem.backings m.backing = .priv f
  noSig  : ∀ sig, (s.proc.sighand sig).disp = .default
  unkill : s.proc.signal.unkillable = false
  pend   : s.thread.pending = [] ∧ s.proc.signal.pending = []

theorem writeByte_map (mem : ZellicX86.Memory) (a : Addr) (v : Byte) : (mem.writeByte a v).map = mem.map := by
  unfold ZellicX86.Memory.writeByte
  cases mem.map (pageOf a) with
  | none => rfl
  | some m =>
    dsimp only
    cases mem.backings m.backing <;> rfl

theorem writeByte_priv {map0 : PageNum → Option Mapping} {mem : ZellicX86.Memory} (hmap : mem.map = map0)
    (hpriv : ∀ p m, map0 p = some m → ∃ f, mem.backings m.backing = .priv f) (a : Addr) (v : Byte) :
    ∀ p m, map0 p = some m → ∃ f, (mem.writeByte a v).backings m.backing = .priv f := by
  intro p m hm
  unfold ZellicX86.Memory.writeByte
  cases ha : mem.map (pageOf a) with
  | none => exact hpriv p m hm
  | some ma =>
    obtain ⟨fa, hfa⟩ := hpriv (pageOf a) ma (hmap ▸ ha)
    dsimp only
    rw [hfa]
    dsimp only [ZellicX86.Memory.setBacking]
    by_cases hb : m.backing = ma.backing
    · rw [hb]; simp
    · simp only [hb, ↓reduceIte]; exact hpriv p m hm

theorem writeBytes_fixed {map0 : PageNum → Option Mapping} {mem : ZellicX86.Memory} (hmap : mem.map = map0)
    (hpriv : ∀ p m, map0 p = some m → ∃ f, mem.backings m.backing = .priv f) (a : Addr) (bs : List Byte) :
    (writeBytes mem a bs).map = map0 ∧
      ∀ p m, map0 p = some m → ∃ f, (writeBytes mem a bs).backings m.backing = .priv f := by
  unfold writeBytes
  generalize List.zip (byteAddrs a bs.length) bs = pairs
  induction pairs generalizing mem with
  | nil => exact ⟨hmap, hpriv⟩
  | cons ab rest ih =>
    rcases ab with ⟨x, b⟩
    exact ih ((writeByte_map mem x b).trans hmap) (writeByte_priv hmap hpriv x b)

theorem writeSelBytes_fixed {map0 : PageNum → Option Mapping} {mem : ZellicX86.Memory} (hmap : mem.map = map0)
    (hpriv : ∀ p m, map0 p = some m → ∃ f, mem.backings m.backing = .priv f)
    (a : Addr) (n : Nat) (sel : BitVec n) (bs : List Byte) :
    (writeSelBytes mem a n sel bs).map = map0 ∧
      ∀ p m, map0 p = some m → ∃ f, (writeSelBytes mem a n sel bs).backings m.backing = .priv f := by
  unfold writeSelBytes
  generalize (List.range n).zip bs = pairs
  induction pairs generalizing mem with
  | nil => exact ⟨hmap, hpriv⟩
  | cons ib rest ih =>
    rcases ib with ⟨i, b⟩
    dsimp only [List.foldl]
    cases sel.getLsbD i with
    | true => exact ih ((writeByte_map mem _ b).trans hmap) (writeByte_priv hmap hpriv _ b)
    | false => exact ih hmap hpriv

theorem MapFixed.modCpu {map0 : PageNum → Option Mapping} {s : State} (hf : MapFixed map0 s) (f : Cpu → Cpu) :
    MapFixed map0 (s.modCpu f) :=
  ⟨hf.map, hf.noGrow, hf.priv, hf.noSig, hf.unkill, hf.pend⟩

theorem MapFixed.writeBytes {map0 : PageNum → Option Mapping} {s : State} (hf : MapFixed map0 s)
    (a : Addr) (bs : List Byte) : MapFixed map0 (s.withMem (ZellicX86.writeBytes s.proc.mm.mem a bs)) :=
  let ⟨hm, hp⟩ := writeBytes_fixed hf.map hf.priv a bs
  ⟨hm, hf.noGrow, hp, hf.noSig, hf.unkill, hf.pend⟩

theorem MapFixed.writeSelBytes {map0 : PageNum → Option Mapping} {s : State} (hf : MapFixed map0 s)
    (a : Addr) (n : Nat) (sel : BitVec n) (bs : List Byte) :
    MapFixed map0 (s.withMem (ZellicX86.writeSelBytes s.proc.mm.mem a n sel bs)) :=
  let ⟨hm, hp⟩ := writeSelBytes_fixed hf.map hf.priv a n sel bs
  ⟨hm, hf.noGrow, hp, hf.noSig, hf.unkill, hf.pend⟩

private abbrev OkFixed {α : Type} (map0 : PageNum → Option Mapping) : Result α → Prop
  | .ok _ s' => MapFixed map0 s'
  | _ => True

private theorem okFixed_exc {α : Type} {map0 : PageNum → Option Mapping} {e : Exception} :
    ReqAll (OkFixed (α := α) map0) (Pure.pure (.exception e)) :=
  ReqAll.pure trivial

private theorem okFixed_nm {α : Type} {map0 : PageNum → Option Mapping} {w : NotModelled} :
    ReqAll (OkFixed (α := α) map0) (Pure.pure (.notModelled w)) :=
  ReqAll.pure trivial

theorem prog_run_mapFixed {α : Type} {map0 : PageNum → Option Mapping} (feat : Features) (sl : SplitLock)
    (p : Prog α) : ∀ {s : State}, MapFixed map0 s →
    ReqAll (OkFixed map0) (p.run feat sl s) := by
  induction p with
  | pure a => intro s hf; exact .pure hf
  | op o k ih =>
    intro s hf
    cases o with
    | getCpu | getReg _ | getRip | getFlags | getSegBase _ | getThread | getZmm _ | getK _
    | getMxcsr | getX87 | fence _ => exact ih _ hf
    | setCpu c => exact ih () ⟨hf.map, hf.noGrow, hf.priv, hf.noSig, hf.unkill, hf.pend⟩
    | setReg _ _ | setRip _ | setFlags _ | setZmm _ _ | setK _ _ | setMxcsr _ | setX87 _ =>
      exact ih () (hf.modCpu _)
    | load _ _ _ | loadSel _ _ _ _ =>
      refine reqAll_bind_any fun r => ?_
      cases r with
      | some v =>
        cases v with
        | ok _ => exact okFixed_exc
        | error _ => exact okFixed_nm
      | none => exact ih _ hf
    | gatherLoad _ _ =>
      refine reqAll_bind_any fun r => ?_
      cases r with
      | some _ => exact okFixed_nm
      | none => exact ih _ hf
    | store m w v =>
      refine reqAll_bind_any fun r => ?_
      cases r with
      | some v =>
        cases v with
        | ok _ => exact okFixed_exc
        | error _ => exact okFixed_nm
      | none => exact ih () (hf.writeBytes _ _)
    | storeSel m n sel v =>
      refine reqAll_bind_any fun r => ?_
      cases r with
      | some v =>
        cases v with
        | ok _ => exact okFixed_exc
        | error _ => exact okFixed_nm
      | none => exact ih () (hf.writeSelBytes _ _ _ _)
    | rmw m w f =>
      show ReqAll (OkFixed map0) (Prog.run feat sl (.op (.rmw m w f) k) s)
      unfold Prog.run
      split
      · split
        · exact okFixed_nm
        · refine reqAll_bind_any fun r => ?_
          cases r with
          | none => exact okFixed_exc
          | some x =>
            cases x with
            | error _ => exact okFixed_nm
            | ok _ => exact reqAll_bind_any fun _ => okFixed_exc
      · refine reqAll_bind_any fun r => ?_
        cases r with
        | some v =>
          cases v with
          | ok _ => exact okFixed_exc
          | error _ => exact okFixed_nm
        | none => exact ih _ (hf.writeBytes _ _)
    | checkAligned m n a b c =>
      show ReqAll (OkFixed map0) (Prog.run feat sl (.op (.checkAligned m n a b c) k) s)
      unfold Prog.run
      split
      · exact ih () hf
      · refine reqAll_bind_any fun r => ?_
        cases r with
        | none => exact okFixed_exc
        | some x =>
          cases x with
          | error _ => exact okFixed_nm
          | ok _ => exact reqAll_bind_any fun _ => okFixed_exc
    | checkAll xs b =>
      show ReqAll (OkFixed map0) (Prog.run feat sl (.op (.checkAll xs b) k) s)
      unfold Prog.run
      refine reqAll_bind_any fun rs => ?_
      cases rs with
      | nil => exact ih () hf
      | cons _ _ =>
        split
        · first | exact ih () hf | exact okFixed_exc | exact okFixed_nm
        · split
          · first | exact ih () hf | exact okFixed_exc | exact okFixed_nm
          · split
            · first | exact ih () hf | exact okFixed_exc | exact okFixed_nm
            · split
              · exact okFixed_nm
              · refine reqAll_bind_any fun _ => ?_
                split <;> first | exact okFixed_exc | exact okFixed_nm
    | choose _ | pick _ | tsc =>
      exact reqAll_bind_any fun v => ih v hf
    | xinuse enabled =>
      exact reqAll_bind_any fun v => ih (enabled &&& v.val) hf
    | raise _ => exact okFixed_exc
    | notModelled _ => exact okFixed_nm

theorem hugeFaultAt_false {map0 : PageNum → Option Mapping} {s : State} (hf : MapFixed map0 s)
    (feat : Features) (pkru : BitVec 32) (acc : Access) (a : Addr) :
    hugeFaultAt feat pkru s.proc.mm.mem acc a = false := by
  unfold hugeFaultAt
  rw [hf.map]
  cases hm : map0 (pageOf a) with
  | none => rfl
  | some m =>
    obtain ⟨f, hpr⟩ := hf.priv (pageOf a) m hm
    dsimp only
    rw [hpr]
    rfl

theorem nextMapped_eq_some {mem : ZellicX86.Memory} {p n q : Nat} {m : Mapping}
    (h : mem.nextMapped p n = some (q, m)) : mem.map (BitVec.ofNat 52 q) = some m := by
  induction n generalizing p with
  | zero => cases h
  | succ n ih =>
    unfold ZellicX86.Memory.nextMapped at h
    cases hm : mem.mapAt (p + 1) with
    | some m' =>
      rw [hm] at h
      injection h with h
      cases h
      unfold ZellicX86.Memory.mapAt at hm
      split at hm
      · exact hm
      · cases hm
    | none =>
      rw [hm] at h
      exact ih h

theorem stackAbove_none {map0 : PageNum → Option Mapping} {s : State} (hf : MapFixed map0 s)
    (feat : Features) (a : Addr) : stackAbove feat s a = none := by
  unfold stackAbove ZellicX86.Memory.stackAbove
  dsimp only
  cases hn : s.proc.mm.mem.nextMapped (pageOf a).toNat _ with
  | none => rfl
  | some p =>
    rcases p with ⟨q, m⟩
    have hm : map0 (BitVec.ofNat 52 q) = some m := hf.map ▸ nextMapped_eq_some hn
    dsimp only
    rw [hf.noGrow _ _ hm]
    rfl

theorem growStack_none {map0 : PageNum → Option Mapping} {s : State} (hf : MapFixed map0 s)
    (prof : Profile) (a : Addr) : growStack prof s a = Pure.pure none := by
  unfold growStack
  rw [stackAbove_none hf prof.feat a]

theorem growFor_go_eq_pure {map0 : PageNum → Option Mapping} {s : State} (hf : MapFixed map0 s)
    (prof : Profile) (acc : Access) (a : Addr) (n : Nat) :
    ∀ fuel : Nat, growFor.go prof acc a n s fuel = Pure.pure s
  | 0 => rfl
  | fuel + 1 => by
    unfold growFor.go
    dsimp only
    cases (firstRejected (fun i => userAccessible prof.feat s acc (a.add i)) 0 n).map a.add with
    | none => rfl
    | some x =>
      dsimp only
      rw [hugeFaultAt_false hf prof.feat s.cpu.pkru acc x]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases growthFault prof.feat s.proc.mm.mem (userAccessible prof.feat s acc) a n with
      | none => rfl
      | some gx =>
        dsimp only
        rw [growStack_none hf prof gx]
        rfl

theorem growFor_eq_pure {map0 : PageNum → Option Mapping} {s : State} (hf : MapFixed map0 s)
    (prof : Profile) (acc : Access) (a : Addr) (n : Nat) :
    growFor prof s acc a n = Pure.pure s :=
  growFor_go_eq_pure hf prof acc a n _

theorem noQuiet_signalException {map0 : PageNum → Option Mapping} {s : State} (hf : MapFixed map0 s)
    (prof : Profile) (e : Exception) (cause : KillCause := .exception e) :
    NoQuietRun (signalException prof s e cause) := by
  unfold signalException
  cases exceptionSignal prof.feat s.cpu.pkru s.proc.mm.mem e with
  | none => exact noQuiet_pure_stopped
  | some sig =>
    dsimp only
    rw [hf.noSig sig]
    exact noQuiet_pure_stopped

theorem noQuiet_raiseException {map0 : PageNum → Option Mapping} {s : State} (hf : MapFixed map0 s)
    (prof : Profile) (e : Exception) : NoQuietRun (raiseException prof s e) := by
  unfold raiseException
  cases e with
  | pf a acc pkey =>
    dsimp only
    rw [hugeFaultAt_false hf prof.feat s.cpu.pkru acc a]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine noQuiet_ite (fun _ => ?_) (fun _ => noQuiet_signalException hf prof (.pf a acc pkey))
    rw [growStack_none hf prof a]
    exact noQuiet_signalException hf prof (.pf a acc pkey)
  | _ =>
    dsimp only
    exact noQuiet_signalException hf prof _

theorem noQuiet_deliverSignals_force_sigsegv (prof : Profile) (trap : Option TrapRec) (ev : Option Event)
    {s : State} (h1 : ∀ sig, (s.proc.sighand sig).disp = .default) (h2 : s.proc.signal.unkillable = false)
    (h3 : s.thread.pending = [] ∧ s.proc.signal.pending = []) (q : Queued)
    (hq : q.info.signo = Signal.SIGSEGV) :
    NoQuietRun (deliverSignals prof trap ev (s.force q)) := by
  cases ev with
  | some e => exact noQuiet_deliverSignals_some prof trap e _
  | none =>
    unfold deliverSignals
    let s₁ : State :=
      if s.thread.sigmask.mem Signal.SIGSEGV = true then
        { s.setAction Signal.SIGSEGV { s.proc.sighand Signal.SIGSEGV with disp := .default } with
          thread := { s.thread with sigmask := s.thread.sigmask &&& ~~~((1 : SigSet) <<< (Signal.SIGSEGV - 1)) } }
      else s
    have hdisp1 : ∀ sig, (s₁.proc.sighand sig).disp = .default := by
      intro sig
      dsimp only [s₁]
      by_cases hm : s.thread.sigmask.mem Signal.SIGSEGV = true
      · simp only [hm, ↓reduceIte, State.setAction]
        by_cases hs : sig = Signal.SIGSEGV
        · simp [hs]
        · simp [hs, h1 sig]
      · simp only [hm, ↓reduceIte]; exact h1 sig
    have htp1 : s₁.thread.pending = [] := by
      dsimp only [s₁]
      by_cases hm : s.thread.sigmask.mem Signal.SIGSEGV = true <;> simp [hm, State.setAction, h3.1]
    have hmask1 : s₁.thread.sigmask.mem Signal.SIGSEGV = false := by
      dsimp only [s₁]
      by_cases hm : s.thread.sigmask.mem Signal.SIGSEGV = true
      · simp only [hm, ↓reduceIte]
        show (s.thread.sigmask &&& ~~~((1 : SigSet) <<< (Signal.SIGSEGV - 1))).getLsbD 10 = false
        simp [Signal.SIGSEGV]
      · simp only [hm, ↓reduceIte]
        cases h : s.thread.sigmask.mem Signal.SIGSEGV with
        | false => exact h
        | true => exact absurd h hm
    have hforce_eq : s.force q =
        { ({ s₁ with proc.signal.unkillable := false }) with
          thread := { ({ s₁ with proc.signal.unkillable := false }).thread with pending := [q] } } := by
      unfold State.force
      dsimp only
      rw [hq]
      simp only [h1 Signal.SIGSEGV, Bool.or_false]
      change sendSignal (if ((s₁.proc.sighand Signal.SIGSEGV).disp matches .default) = true then
        { s₁ with proc.signal.unkillable := false } else s₁) q true true = _
      have hd1 : (s₁.proc.sighand Signal.SIGSEGV).disp = .default := hdisp1 Signal.SIGSEGV
      simp only [hd1, ↓reduceIte]
      unfold sendSignal
      dsimp only
      rw [hq]
      have hfl : (if stopSignals.contains Signal.SIGSEGV then [Signal.SIGCONT]
          else if Signal.SIGSEGV = Signal.SIGCONT then stopSignals else []) = [] := by decide
      rw [hfl]
      simp only [↓reduceIte]
      have hign2 : sigTaskIgnored { s₁ with proc.signal.unkillable := false } Signal.SIGSEGV true = false := by
        unfold sigTaskIgnored SigAction.ignores
        dsimp only
        rw [hdisp1 Signal.SIGSEGV]
        decide
      rw [hign2, Bool.and_false]
      simp only [Bool.false_eq_true, ↓reduceIte, htp1]
      have hmem0 : (SigPending.set []).mem Signal.SIGSEGV = false := by decide
      rw [hmem0, Bool.and_false]
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    let sf := { ({ s₁ with proc.signal.unkillable := false }) with
      thread := { ({ s₁ with proc.signal.unkillable := false }).thread with pending := [q] } }
    have hsf : s.force q = sf := hforce_eq
    have hsf_mask : sf.thread.sigmask.mem Signal.SIGSEGV = false := hmask1
    have hsf_disp : (sf.proc.sighand q.info.signo).disp = .default := hdisp1 q.info.signo
    have hsf_unk : sf.proc.signal.unkillable = false := rfl
    have hset : SigPending.set [q] = (1#64 <<< 10) := by
      simp [SigPending.set, SigSet.insert, hq, Signal.SIGSEGV]
    have hns : nextSignal sf = some (q, { sf with thread := { sf.thread with pending := [] } }) := by
      unfold nextSignal
      dsimp only
      have htp : sf.thread.pending = [q] := rfl
      rw [htp]
      have hsync : syncSignals.any (fun sig => (SigPending.set [q]).mem sig && !sf.thread.sigmask.mem sig) = true := by
        rw [List.any_eq_true]
        refine ⟨Signal.SIGSEGV, by decide, ?_⟩
        rw [hset, hsf_mask]; decide
      by_cases hc : q.info.code.toInt > 0
      · have hfind : ([q] : List Queued).findIdx? (fun q' => decide (q'.info.code.toInt > 0) && syncSignals.contains q'.info.signo) = some 0 := by
          simp [List.findIdx?, List.findIdx?.go, hc, hq, syncSignals, Signal.SIGSEGV]
        rw [ite_eq_left hsync, hfind]
        rfl
      · have hfind : ([q] : List Queued).findIdx? (fun q' => decide (q'.info.code.toInt > 0) && syncSignals.contains q'.info.signo) = none := by
          simp [List.findIdx?, List.findIdx?.go, hc]
        have hmask10 : sf.thread.sigmask.getLsbD 10 = false := hsf_mask
        have hbit : ∀ j : Fin 64, j.val ≠ 10 → ((1#64 <<< 10 : BitVec 64).getLsbD j.val) = false := by decide
        have hx : (SigPending.set [q] &&& ~~~sf.thread.sigmask) = (1#64 <<< 10) := by
          rw [hset]
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
          by_cases h10 : i = 10
          · subst h10; rw [hmask10]; decide
          · rw [hbit ⟨i, hi⟩ h10, Bool.false_and]
        have hni : nextIn [q] sf.thread.sigmask = some Signal.SIGSEGV := by
          unfold nextIn
          dsimp only
          rw [hx]
          decide
        have htake : SigPending.take [q] Signal.SIGSEGV = some (q, []) := by
          simp [SigPending.take, hq]
        rw [ite_eq_left hsync, hfind]
        dsimp only
        rw [hni]
        dsimp only
        rw [htake]
        rfl
    rw [hsf]
    unfold handleSignals
    rw [hns]
    dsimp only
    rw [hsf_disp, hsf_unk, hq]
    exact noQuiet_pure_stopped

theorem noQuiet_vsyscallSegv (prof : Profile) {s : State}
    (h1 : ∀ sig, (s.proc.sighand sig).disp = .default) (h2 : s.proc.signal.unkillable = false)
    (h3 : s.thread.pending = [] ∧ s.proc.signal.pending = []) (bad : Option Addr := none) (ev : Option Event := none) :
    NoQuietRun (vsyscallSegv prof s bad ev) := by
  unfold vsyscallSegv
  cases bad with
  | some a => exact noQuiet_deliverSignals_force_sigsegv prof _ ev h1 h2 h3 _ rfl
  | none => exact noQuiet_deliverSignals_force_sigsegv prof _ ev h1 h2 h3 _ rfl

theorem copyIn_eq_pure {map0 : PageNum → Option Mapping} {s : State} (hf : MapFixed map0 s)
    (prof : Profile) (a : Addr) (n : Nat) :
    copyIn prof s a n = Pure.pure (s, if !accessOk prof.feat a n then none else kernelRead prof.feat s a n) := by
  unfold copyIn
  by_cases ha : (!accessOk prof.feat a n) = true
  · rw [ite_eq_left ha, ite_eq_left ha]
  · rw [ite_eq_right ha, ite_eq_right ha, growFor_eq_pure hf prof .read a n]
    rfl

theorem noQuiet_emulateVsyscall {map0 : PageNum → Option Mapping} {s : State} (hf : MapFixed map0 s)
    (prof : Profile) : NoQuietRun (emulateVsyscall prof s) := by
  have hf1 := hf.modCpu (fun c => { c with rflags := { c.rflags with rf := true } })
  unfold emulateVsyscall
  dsimp only
  refine noQuiet_ite (fun _ => noQuiet_vsyscallSegv prof hf1.noSig hf1.unkill hf1.pend) fun _ => ?_
  rw [copyIn_eq_pure hf1 prof _ 8]
  dsimp only [Bind.bind, Req.bind, Pure.pure]
  split
  · exact noQuiet_vsyscallSegv prof hf1.noSig hf1.unkill hf1.pend
  · split
    · exact noQuiet_vsyscallSegv prof hf1.noSig hf1.unkill hf1.pend (some _)
    · refine noQuiet_ite (fun _ => ReqAll.bind (noQuiet_sysGettimeofday prof _) ?_) fun _ =>
        noQuiet_ite (fun _ => ReqAll.bind (noQuiet_sysTime prof _) ?_) fun _ =>
        ReqAll.bind (noQuiet_sysGetcpu prof _) ?_
      all_goals
        intro sr hsr
        cases sr with
        | stopped o => exact noQuiet_pure_stopped
        | running t ev =>
          cases ev with
          | none => exact absurd rfl (hsr t)
          | some e =>
            refine noQuiet_ite (fun _ => by unfold vsyscallSegv; exact noQuiet_deliverSignals_some prof none e _) fun _ => ?_
            exact noQuiet_ite (fun _ => noQuiet_deliverSignals_some prof _ e _) (fun _ => noQuiet_pure_running_some)

theorem noQuiet_fetchFault {map0 : PageNum → Option Mapping} {s : State} (hf : MapFixed map0 s)
    (prof : Profile) (a : Addr) : NoQuietRun (fetchFault prof s a) := by
  unfold fetchFault
  refine noQuiet_ite (fun _ => noQuiet_raiseException hf prof (.gp 0)) fun _ => ?_
  exact noQuiet_ite (fun _ => noQuiet_emulateVsyscall hf prof)
    (fun _ => noQuiet_raiseException hf prof (.pf a .fetch false))

theorem machine_step_mapFixed (a : X64Arch) {map0 : PageNum → Option Mapping} {s t : State} {pos pos' : Nat}
    (hf : MapFixed map0 s) (hstep : a.machine.step (s, pos) (t, pos')) : MapFixed map0 t := by
  have hstep' : (ZellicX86.instruction a.profile s).runStream a.oracle (pos + 1) = (.running t none, pos') := by
    have h0 : (ZellicX86.step a.profile s).runStream a.oracle pos = (.running t none, pos') := hstep
    simp only [ZellicX86.step, Bind.bind, Req.bind, Req.request, Req.runStream, a.quiet pos a.profile.cpus, envEvents] at h0
    exact h0
  have hall : ReqAll (fun sr => ∀ t', sr = .running t' none → MapFixed map0 t') (ZellicX86.instruction a.profile s) := by
    unfold ZellicX86.instruction
    dsimp only
    split
    · exact .pure (fun _ h => by cases h)
    · cases Decode.decode a.profile.feat (fetchByte a.profile.feat s) with
      | pf off => exact (noQuiet_fetchFault hf a.profile _).mono (fun _ h _ e => absurd e (h _))
      | gp => exact (noQuiet_raiseException hf a.profile (.gp 0)).mono (fun _ h _ e => absurd e (h _))
      | ud => exact (noQuiet_raiseException hf a.profile .ud).mono (fun _ h _ e => absurd e (h _))
      | nm _ _ => exact .pure (fun _ h => by cases h)
      | ok i =>
        refine ReqAll.bind (prog_run_mapFixed a.profile.feat a.profile.linux.splitLock (exec a.profile i) (hf.modCpu _))
          fun res hres => ?_
        cases res with
        | ok ctl s₂ =>
          dsimp only [OkFixed] at hres
          cases ctl with
          | next => exact .pure (fun _ h => by injection h with h; subst h; exact hres)
          | syscall => exact (noQuiet_syscall a.profile s₂).mono (fun _ h _ e => absurd e (h _))
          | again =>
            dsimp only
            by_cases hsm : readBytes s₂.proc.mm.mem s.cpu.rip i.len = readBytes s.proc.mm.mem s.cpu.rip i.len
            · rw [ite_eq_left hsm]; exact .pure (fun _ h => by injection h with h; subst h; exact hres.modCpu _)
            · rw [ite_eq_right hsm]; exact .pure (fun _ h => by cases h)
        | exception e =>
          have hfe : MapFixed map0 (exceptionState s (s.modCpu fun c => { c with rip := c.rip.add i.len, rflags := { c.rflags with rf := false } }) e) := by
            unfold exceptionState
            cases e <;> first | exact hf | exact hf.modCpu _
          exact (noQuiet_raiseException hfe a.profile e).mono (fun _ h _ eq => absurd eq (h _))
        | notModelled _ => exact .pure (fun _ h => by cases h)
  have hr := hall.runStream a.oracle (pos + 1)
  rw [hstep'] at hr
  exact hr t rfl

theorem decode_of_fetch_zero_none (feat : Features) (fetch : Nat → Option Byte) (h0 : fetch 0 = none) :
    Decode.decode feat fetch = .pf 0 := by
  simp [Decode.decode, Decode.decodeInst, Decode.prefixes, Decode.next, Bind.bind, h0]

theorem fetchByte_zero_none {map0 : PageNum → Option Mapping} {s : State} (hf : MapFixed map0 s) (feat : Features)
    (hno : match map0 (pageOf s.cpu.rip) with | none => True | some m => m.allows feat .fetch = false) :
    fetchByte feat s 0 = none := by
  unfold fetchByte
  have hadd : s.cpu.rip.add 0 = s.cpu.rip := by simp [Addr.add]
  dsimp only
  rw [hadd]
  have hchk : (s.proc.mm.mem.check feat s.cpu.pkru .fetch s.cpu.rip).isNone = false := by
    unfold ZellicX86.Memory.check
    rw [hf.map]
    cases hm : map0 (pageOf s.cpu.rip) with
    | none => rfl
    | some m =>
      rw [hm] at hno
      obtain ⟨f, hpr⟩ := hf.priv (pageOf s.cpu.rip) m hm
      dsimp only
      rw [hpr]
      simp only [Backing.filePage, Backing.noSource, Backing.unpopulated, ZellicX86.Memory.check.rest, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      cases feat.pku && pkeyDenies s.cpu.pkru m.pkey .fetch <;> simp [hno]
  rw [hchk, Bool.and_false]
  rfl

theorem machine_step_no_exec (a : X64Arch) {map0 : PageNum → Option Mapping} {s : State} {pos : Nat}
    (hf : MapFixed map0 s)
    (hno : match map0 (pageOf s.cpu.rip) with | none => True | some m => m.allows a.profile.feat .fetch = false)
    (t : X64Arch.MachineState) : ¬ a.machine.step (s, pos) t := by
  intro hstep
  have hstep' : (ZellicX86.instruction a.profile s).runStream a.oracle (pos + 1) = (.running t.1 none, t.2) := by
    have h0 : (ZellicX86.step a.profile s).runStream a.oracle pos = (.running t.1 none, t.2) := hstep
    simp only [ZellicX86.step, Bind.bind, Req.bind, Req.request, Req.runStream, a.quiet pos a.profile.cpus, envEvents] at h0
    exact h0
  have hnq : NoQuietRun (ZellicX86.instruction a.profile s) := by
    unfold ZellicX86.instruction
    dsimp only
    refine noQuiet_ite (fun _ => noQuiet_pure_stopped) fun _ => ?_
    rw [decode_of_fetch_zero_none a.profile.feat _ (fetchByte_zero_none hf a.profile.feat hno)]
    exact noQuiet_fetchFault hf a.profile _
  have hr := hnq.runStream a.oracle (pos + 1)
  rw [hstep'] at hr
  exact hr t.1 rfl

/-! ## 4. `x64_det_unique_return` -/

/-- No page outside `env.code` permits instruction fetch. -/
def NoExecOutside (feat : Features) (env : HostEnv) (map0 : PageNum → Option Mapping) : Prop :=
  ∀ pc : Addr, ¬ (env.code.base.toNat ≤ pc.toNat ∧ pc.toNat < env.code.base.toNat + env.code.len) →
    match map0 (pageOf pc) with
    | none => True
    | some m => m.allows feat .fetch = false

/-- A deterministic `HostCallContract` that requires `CallAbi` (`rsp + 8 ≤ stack.base + stack.len`)
    and preserves `MapFixed`. -/
structure DetX64Contract {ver : Version} {prof : Profile} {env : HostEnv} {sys : SyscallHandler}
    {P : HostLayout → GuestMem → Prop} (H : HostCallContract ver prof env sys P) : Prop where
  det     : ∀ s g t₁ g₁ t₂ g₂, H.call s g t₁ g₁ → H.call s g t₂ g₂ → t₁ = t₂ ∧ g₁ = g₂
  retSlot : ∀ s g t g', H.call s g t g' → s.cpu.gpr.rsp.toNat + 8 ≤ env.stack.base.toNat + env.stack.len
  fixed   : ∀ map0 s g t g', MapFixed map0 s → H.call s g t g' → MapFixed map0 t

/-- **Uniqueness of clean returns for any x86-64 oracle machine with a `DetX64Contract`.** -/
theorem x64_det_unique_return (a : X64Arch) {ver : Version} {abi : X64Abi} {sys : SyscallHandler}
    {P : HostLayout → GuestMem → Prop} {H : HostCallContract ver a.profile (oracleEnv abi) sys P}
    (hD : DetX64Contract H) (hwf : AbiWf abi) {map0 : PageNum → Option Mapping}
    (hnoExec : NoExecOutside a.profile.feat (oracleEnv abi) map0)
    (hRetOut : ¬ (abi.codeBase.toNat ≤ abi.retAddr.toNat ∧ abi.retAddr.toNat < abi.codeBase.toNat + abi.codeLen))
    {k₁ k₂ : Nat} {m₀ m₁ m₂ : X64Arch.HostedState}
    (hfix₀ : MapFixed map0 m₀.1.1)
    (r₁ : StepN (a.oracleMachine H) k₁ m₀ m₁) (r₂ : StepN (a.oracleMachine H) k₂ m₀ m₂)
    (h₁ : atCleanReturn abi m₁.1.1) (h₂ : atCleanReturn abi m₂.1.1) :
    m₁ = m₂ ∧ k₁ = k₂ := by
  let Inv : X64Arch.HostedState → Prop := fun m => MapFixed map0 m.1.1
  let Stop : X64Arch.HostedState → Prop := fun m => atCleanReturn abi m.1.1
  refine forward_det_unique_return (a.oracleMachine H) Inv Stop ?_ ?_ ?_ hfix₀ r₁ r₂ h₁ h₂
  · intro s t hs hstep
    rcases hstep with ⟨hisa, _⟩ | ⟨_, hc, _⟩
    · exact machine_step_mapFixed a hs hisa
    · exact hD.fixed map0 _ _ _ _ hs hc
  · intro s t₁ t₂ hs hs₁ hs₂
    by_cases hcb : AtCallback (oracleEnv abi) s.1.1
    · have hno : ∀ u, ¬ a.machine.step s.1 u :=
        machine_step_no_exec a hs (hnoExec s.1.1.cpu.rip hcb.2.2)
      rcases hs₁ with ⟨hisa, _⟩ | ⟨_, hc₁, hp₁⟩
      · exact absurd hisa (hno _)
      · rcases hs₂ with ⟨hisa, _⟩ | ⟨_, hc₂, hp₂⟩
        · exact absurd hisa (hno _)
        · obtain ⟨e1, e2⟩ := hD.det _ _ _ _ _ _ hc₁ hc₂
          exact Prod.ext (Prod.ext e1 (hp₁.trans hp₂.symm)) e2
    · rcases hs₁ with ⟨hisa₁, hg₁⟩ | ⟨hat, _⟩
      · rcases hs₂ with ⟨hisa₂, hg₂⟩ | ⟨hat, _⟩
        · have heq : ((.running t₁.1.1 none, t₁.1.2) : StepResult × Nat) = (.running t₂.1.1 none, t₂.1.2) :=
            hisa₁.symm.trans hisa₂
          injection heq with hr hp
          injection hr with ht
          exact Prod.ext (Prod.ext ht hp) (hg₁.trans hg₂.symm)
        · exact absurd hat hcb
      · exact absurd hat hcb
  · intro s t hs hret hstep
    rcases hstep with ⟨hisa, _⟩ | ⟨_, hc, _⟩
    · exact machine_step_no_exec a hs (hnoExec s.1.1.cpu.rip (by rw [hret.1]; exact hRetOut)) t.1 hisa
    · have hslot := hD.retSlot _ _ _ _ hc
      have hcanon : abi.stackSpan.canonicalLa48 := hwf.placed.canon 2
      unfold HostSpan.canonicalLa48 la48UserLimit at hcanon
      have hrsp : s.1.1.cpu.gpr.rsp = abi.stackBase.add (abi.stackDepth + 8) := by
        show s.1.1.cpu.gpr.get rsp = _
        rw [hret.2.1, X64Abi.callerRsp, addr_add_add]
      rw [hrsp, addr_add_toNat _ _ (by show abi.stackBase.toNat + (abi.stackDepth + 8) < 2 ^ 64; simp [X64Abi.stackSpan] at hcanon; omega)] at hslot
      simp only [oracleEnv, X64Abi.stackSpan] at hslot
      omega

#trjitt_verify_axioms noQuiet_syscall
#trjitt_verify_axioms machine_step_mapFixed
#trjitt_verify_axioms machine_step_no_exec
#trjitt_verify_axioms x64_det_unique_return

end Trjitt.Backend.X64DetStep
