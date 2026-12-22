import Trjitt.Analysis.StepSound

/-!
# Soundness of the path exploration over `Sbpf.runFuel`

`explore_trace`: when `explore` answers, every concrete state denoted by the explored abstract
state runs, under `Sbpf.stepInsn`, along a certified trace: every input access (a memory call's
ranges included) is inside the recorded footprint, every host call is a modeled one, and the
run ends in a top-level `exit` or inside a host call that halts.

`analyze_run` turns the trace into a statement about `Sbpf.runFuel`: given `maxCu` compute
units, the run halts; it halts with `ExitCode.ok`, or inside a modeled host call with whatever
code the handler reports. It therefore meets no access violation, division fault, call fault or
compute exhaustion in its own instructions. On an `ok` exit every input byte outside the write
footprint has its entry value. The only assumption on the syscall handler is `SysContract`,
which constrains the modeled calls alone; `pure_no_syscall_run` drops even that when the
summary counts no host-call node: such a run never reaches a `callSyscall` instruction.
-/

namespace Trjitt.Analysis

open Trjitt.Sbpf Trjitt.Ir.SlotSpec

/-! ## Footprints -/

/-- The access lies inside the recorded footprint (input accesses only). -/
def Covers (sum : Summary) : Option Access → Prop
  | some ⟨st, .input, o, w⟩ =>
    ∀ k, k < w.bytes.toNat → (if st then sum.writes else sum.reads).get! (o + k) ≠ 0
  | _ => True

/-- The input ranges a host call reads lie inside the recorded read footprint. -/
def SysCovers (sum : Summary) (l : List (Nat × Nat)) : Prop :=
  ∀ o n, (o, n) ∈ l → ∀ j, j < n → sum.reads.get! (o + j) ≠ 0

/-- The input range a memory call may write lies inside the recorded write footprint. -/
def SysWCovers (sum : Summary) : Option (Nat × Nat) → Prop
  | some (o, n) => ∀ j, j < n → sum.writes.get! (o + j) ≠ 0
  | none => True

/-- `b` extends `a`: a larger compute bound, larger footprints, no fewer host-call nodes. -/
structure Summary.Le (a b : Summary) : Prop where
  steps  : a.maxCu ≤ b.maxCu
  reads  : ∀ i, a.reads.get! i ≠ 0 → b.reads.get! i ≠ 0
  writes : ∀ i, a.writes.get! i ≠ 0 → b.writes.get! i ≠ 0
  hostCalls : a.hostCalls ≤ b.hostCalls

theorem Summary.Le.refl (a : Summary) : a.Le a :=
  ⟨Nat.le_refl _, fun _ h => h, fun _ h => h, Nat.le_refl _⟩

theorem Summary.Le.trans {a b c : Summary} (h1 : a.Le b) (h2 : b.Le c) : a.Le c :=
  ⟨Nat.le_trans h1.steps h2.steps, fun i h => h2.reads i (h1.reads i h),
   fun i h => h2.writes i (h1.writes i h), Nat.le_trans h1.hostCalls h2.hostCalls⟩

theorem Covers.mono {a b : Summary} (h : a.Le b) : ∀ acc, Covers a acc → Covers b acc := by
  intro acc hc
  match acc with
  | none => trivial
  | some ⟨st, rid, o, w⟩ =>
    cases rid with
    | input =>
      intro k hk
      have := hc k hk
      cases st
      · exact h.reads _ this
      · exact h.writes _ this
    | stack => trivial
    | heap => trivial
    | rodata => trivial

theorem markBytes_one_mono (b : ByteArray) (o : Nat) (w : MemWidth) (i : Nat)
    (hfit : o + w.bytes.toNat ≤ b.size) (h : b.get! i ≠ 0) : (markBytes b o w 1).get! i ≠ 0 := by
  by_cases hin : o ≤ i ∧ i < o + w.bytes.toNat
  · rw [markBytes_get!_in b o w 1 i (by omega) hin]; decide
  · rw [markBytes_get!_out b o w 1 i (by omega)]; exact h

theorem record_le {sum sum' : Summary} {acc : Option Access}
    (h : sum.record acc = some sum') : sum.Le sum' := by
  match acc with
  | none => simp only [Summary.record] at h; injection h with h; subst h; exact .refl _
  | some ⟨st, rid, o, w⟩ =>
    cases rid with
    | input =>
      simp only [Summary.record] at h
      split at h
      · split at h
        · rename_i hfit
          injection h with h; subst h
          exact ⟨Nat.le_refl _, fun _ hh => hh, fun i hh => markBytes_one_mono _ o w i hfit hh,
            Nat.le_refl _⟩
        · cases h
      · split at h
        · rename_i hfit
          injection h with h; subst h
          exact ⟨Nat.le_refl _, fun i hh => markBytes_one_mono _ o w i hfit hh, fun _ hh => hh,
            Nat.le_refl _⟩
        · cases h
    | stack => simp only [Summary.record] at h; injection h with h; subst h; exact .refl _
    | heap => simp only [Summary.record] at h; injection h with h; subst h; exact .refl _
    | rodata => simp only [Summary.record] at h; injection h with h; subst h; exact .refl _

theorem record_covers {sum sum' : Summary} {acc : Option Access}
    (h : sum.record acc = some sum') : Covers sum' acc := by
  match acc with
  | none => trivial
  | some ⟨st, rid, o, w⟩ =>
    cases rid with
    | input =>
      simp only [Summary.record] at h
      split at h
      · rename_i hst
        subst hst
        split at h
        · rename_i hfit
          injection h with h; subst h
          intro k hk
          show (markBytes sum.writes o w 1).get! (o + k) ≠ 0
          rw [markBytes_get!_in _ o w 1 (o + k) (by omega) ⟨by omega, by omega⟩]; decide
        · cases h
      · rename_i hst
        have hst' : st = false := by simpa using hst
        subst hst'
        split at h
        · rename_i hfit
          injection h with h; subst h
          intro k hk
          show (markBytes sum.reads o w 1).get! (o + k) ≠ 0
          rw [markBytes_get!_in _ o w 1 (o + k) (by omega) ⟨by omega, by omega⟩]; decide
        · cases h
    | stack => trivial
    | heap => trivial
    | rodata => trivial

theorem SysCovers.mono {a b : Summary} (h : a.Le b) : ∀ r, SysCovers a r → SysCovers b r :=
  fun _ hc o n hm j hj => h.reads _ (hc o n hm j hj)

theorem SysWCovers.mono {a b : Summary} (h : a.Le b) : ∀ r, SysWCovers a r → SysWCovers b r := by
  intro r hc
  match r with
  | none => trivial
  | some (o, n) => exact fun j hj => h.writes _ (hc j hj)

theorem markRange_size (b : ByteArray) (o n : Nat) : (markRange b o n).size = b.size :=
  Trjitt.SvmSyscalls.fillBytes_size b o n 1

theorem markRange_mono (b : ByteArray) (o n i : Nat) (h : b.get! i ≠ 0) :
    (markRange b o n).get! i ≠ 0 := by
  unfold markRange
  rw [fill_get!]
  split
  · decide
  · exact h

theorem markRange_in (b : ByteArray) (o n i : Nat) (hfit : o + n ≤ b.size) (h1 : o ≤ i)
    (h2 : i < o + n) : (markRange b o n).get! i ≠ 0 := by
  unfold markRange
  rw [fill_get!, ite_of_pos ⟨h1, h2, by omega⟩]
  decide

theorem markRanges_spec : ∀ (l : List (Nat × Nat)) (b b' : ByteArray), markRanges b l = some b' →
    b'.size = b.size ∧ (∀ i, b.get! i ≠ 0 → b'.get! i ≠ 0) ∧
    ∀ o n, (o, n) ∈ l → ∀ j, j < n → b'.get! (o + j) ≠ 0
  | [], b, b', h => by
    injection h with h; subst h
    exact ⟨rfl, fun _ h => h, fun o n hm => by cases hm⟩
  | (o, n) :: rest, b, b', h => by
    simp only [markRanges] at h
    split at h
    · rename_i hfit
      obtain ⟨h1, h2, h3⟩ := markRanges_spec rest _ b' h
      refine ⟨by rw [h1, markRange_size], fun i hi => h2 i (markRange_mono b o n i hi), ?_⟩
      intro o' n' hm j hj
      rcases List.mem_cons.mp hm with he | hm'
      · injection he with e1 e2; subst e1; subst e2
        exact h2 _ (markRange_in b o' n' (o' + j) hfit (by omega) (by omega))
      · exact h3 o' n' hm' j hj
    · cases h

/-- Recording a host call's ranges extends the summary and covers them. -/
theorem recordSys_spec {sum sum' : Summary} {rd : List (Nat × Nat)} {wr : Option (Nat × Nat)}
    (h : sum.recordSys rd wr = some sum') :
    sum.Le sum' ∧ SysCovers sum' rd ∧ SysWCovers sum' wr := by
  obtain ⟨maxCu, rd0, wr0, steps, exits, forks, hostCalls⟩ := sum
  unfold Summary.recordSys at h
  dsimp only at h
  cases hm : markRanges rd0 rd with
  | none => rw [hm] at h; cases h
  | some rdm =>
    rw [hm] at h
    obtain ⟨_, h2, h3⟩ := markRanges_spec rd _ _ hm
    match wr with
    | none =>
      injection h with h; subst h
      exact ⟨⟨Nat.le_refl _, h2, fun _ hh => hh, Nat.le_refl _⟩, h3, trivial⟩
    | some (o, n) =>
      dsimp only at h
      split at h
      · rename_i hfit
        injection h with h; subst h
        exact ⟨⟨Nat.le_refl _, h2, fun i hh => markRange_mono _ o n i hh, Nat.le_refl _⟩, h3,
          fun j hj => markRange_in _ o n (o + j) hfit (by omega) (by omega)⟩
      · cases h

/-! ## Certified traces -/

/-- What the analysis certifies about one executed instruction: its input access and the input
    ranges its host call reads and writes are inside the footprint, a host call is a modeled
    one, and a summary without host-call nodes is not at a host call. -/
def StepOk (prog : VerifiedProgram) (sum : Summary) (s : VmState) : Prop :=
  Covers sum (accessOf prog s) ∧ SysCovers sum (sysReadOf prog s) ∧ SysModeled prog s.pc ∧
    SysWCovers sum (sysWriteOf prog s) ∧ (sum.hostCalls = 0 → isSyscallAt prog s.pc = false)

/-- `s` runs for at most `k` instructions, each satisfying `Ok` with compute units left. A
    continuing step charges at least one unit and writes input bytes only inside `writeOf` (its
    located store, or the destination of its memory call). The run ends in a top-level `exit`,
    or halts inside a host call. -/
def Trace (prog : VerifiedProgram) (sys : SyscallHandler) (Ok : VmState → Prop) :
    Nat → VmState → Prop
  | 0, _ => False
  | k + 1, s =>
    Ok s ∧ ¬ s.cu ≤ 0 ∧
    match stepInsn prog sys s with
    | .halt c s' =>
      (c = .ok ∧ s' = { s with cu := s.cu - 1 }) ∨ isSyscallAt prog s.pc = true
    | .cont s' =>
      s'.cu.toInt ≤ s.cu.toInt - 1 ∧ InputFrame (writeOf prog s) s.mem s'.mem ∧
        Trace prog sys Ok k s'

theorem Trace.mono {prog : VerifiedProgram} {sys : SyscallHandler} {Ok Ok' : VmState → Prop}
    (hOk : ∀ s, Ok s → Ok' s) :
    ∀ (k k' : Nat) (s : VmState), k ≤ k' → Trace prog sys Ok k s → Trace prog sys Ok' k' s := by
  intro k
  induction k with
  | zero => intro k' s _ h; exact h.elim
  | succ k ih =>
    intro k' s hle h
    obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    simp only [Trace] at h ⊢
    refine ⟨hOk s h.1, h.2.1, ?_⟩
    have h3 := h.2.2
    cases hst : stepInsn prog sys s with
    | halt c s' => simp only [hst] at h3 ⊢; exact h3
    | cont s' =>
      simp only [hst] at h3 ⊢
      exact ⟨h3.1, h3.2.1, ih k'' s' (by omega) h3.2.2⟩

/-! ## From `explore` to traces -/

theorem explore_le (prog : VerifiedProgram) (budget : Nat) :
    ∀ (fuel : Nat) (A : AState) (spent : Nat) (sum res : Summary),
      explore prog budget fuel A spent sum = .ok res → sum.Le res ∧ spent + 1 ≤ res.maxCu := by
  intro fuel
  induction fuel with
  | zero => intro A spent sum res h; simp only [explore] at h; cases h
  | succ fuel ih =>
    intro A spent sum res h
    simp only [explore] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i sum0 hrec
        split at h
        · cases h
        · rename_i sum1 hrec1
          have hle0 : sum.Le sum1 := (record_le hrec).trans (recordSys_spec hrec1).1
          have hle1 : sum.Le { sum1 with steps := sum1.steps + 1 } :=
            ⟨hle0.steps, hle0.reads, hle0.writes, hle0.hostCalls⟩
          split at h
          · cases h
          · injection h with h; subst h
            exact ⟨⟨Nat.le_trans hle0.steps (Nat.le_max_left _ _), hle0.reads, hle0.writes,
              hle0.hostCalls⟩, Nat.le_max_right _ _⟩
          · injection h with h; subst h
            exact ⟨⟨Nat.le_trans hle0.steps (Nat.le_max_left _ _), hle0.reads, hle0.writes,
              Nat.le_succ_of_le hle0.hostCalls⟩, Nat.le_max_right _ _⟩
          · have := ih _ _ _ _ h
            exact ⟨hle1.trans this.1, by omega⟩
          · have := ih _ _ _ _ h
            have hle2 : sum.Le { sum1 with steps := sum1.steps + 1,
                                           hostCalls := sum1.hostCalls + 1 } :=
              ⟨hle0.steps, hle0.reads, hle0.writes, Nat.le_succ_of_le hle0.hostCalls⟩
            exact ⟨hle2.trans this.1, by omega⟩
          · split at h
            · cases h
            · rename_i sum2 h1
              have r1 := ih _ _ _ _ h1
              have r2 := ih _ _ _ _ h
              have hle2 : sum.Le { sum1 with steps := sum1.steps + 1, forks := sum1.forks + 1 } :=
                ⟨hle0.steps, hle0.reads, hle0.writes, hle0.hostCalls⟩
              exact ⟨(hle2.trans r1.1).trans r2.1, by have := r2.2; omega⟩

theorem stepOk_of (prog : VerifiedProgram) {A : AState} {s : VmState}
    {sum sum0 sum1 res : Summary} (hrel : ARel A s) (hns : (astep prog A).isStuck = false)
    (hrec : sum.record (accessOf prog A.t) = some sum0)
    (hrec1 : sum0.recordSys (sysReadOf prog A.t) (sysWriteOf prog A.t) = some sum1)
    (hle : sum1.Le res) (hcalls : (astep prog A).isSys = true → 0 < res.hostCalls) :
    StepOk prog res s := by
  obtain ⟨hl1, hc1, hw1⟩ := recordSys_spec hrec1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [accessOf_rel prog A s hrel hns]
    exact Covers.mono (hl1.trans hle) _ (record_covers hrec)
  · rw [sysReadOf_rel prog A s hrel hns]
    exact SysCovers.mono hle _ hc1
  · rw [hrel.pc]; exact sysModeled_of_not_stuck prog A hns
  · rw [sysWriteOf_rel prog A s hrel hns]
    exact SysWCovers.mono hle _ hw1
  · intro h0
    rw [hrel.pc]
    cases hs : (astep prog A).isSys with
    | false => exact not_syscall_of_not_sys prog A hns hs
    | true => have := hcalls hs; omega

/-- **Soundness of the exploration.** The handler's contract is needed only when the summary
    counts a host-call node. -/
theorem explore_trace_gen (prog : VerifiedProgram) (sys : SyscallHandler) (budget : Nat) :
    ∀ (fuel : Nat) (A : AState) (spent : Nat) (sum res : Summary) (s : VmState),
      explore prog budget fuel A spent sum = .ok res → ARel A s →
      (res.maxCu : Int) - spent ≤ s.cu.toInt →
      (0 < res.hostCalls → SysContract prog sys) →
      Trace prog sys (StepOk prog res) (res.maxCu - spent) s := by
  intro fuel
  induction fuel with
  | zero => intro A spent sum res s h; simp only [explore] at h; cases h
  | succ fuel ih =>
    intro A spent sum res s h hrel hcu hsys
    have hbound := (explore_le prog budget _ _ _ _ _ h).2
    obtain ⟨k, hk⟩ : ∃ k, res.maxCu - spent = k + 1 := ⟨res.maxCu - spent - 1, by omega⟩
    have hcu1 : 1 ≤ s.cu.toInt := by omega
    have hpos : ¬ s.cu ≤ 0 := cu_pos _ hcu1
    rw [hk]
    simp only [explore] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i sum0 hrec
        split at h
        · cases h
        · rename_i sum1 hrec1
          have hle01 : ∀ (st fk ex hc : Nat) (mc : Nat), sum1.maxCu ≤ mc → sum1.hostCalls ≤ hc →
              sum1.Le { sum1 with maxCu := mc, steps := st, forks := fk, exits := ex,
                                  hostCalls := hc } :=
            fun _ _ _ _ _ hmc hhc => ⟨hmc, fun _ hh => hh, fun _ hh => hh, hhc⟩
          split at h
          · cases h
          · -- top-level exit
            rename_i hstep
            have hcalls : (astep prog A).isSys = true → 0 < res.hostCalls := by
              intro hs; rw [hstep] at hs; cases hs
            have hsound := astep_sound prog sys A s hrel hpos (fun hs => hsys (hcalls hs))
            rw [hstep] at hsound
            have hns : (astep prog A).isStuck = false := by rw [hstep]; rfl
            injection h with h
            have hle : sum1.Le res := by
              subst h
              exact ⟨Nat.le_max_left _ _, fun _ hh => hh, fun _ hh => hh, Nat.le_refl _⟩
            refine ⟨stepOk_of prog hrel hns hrec hrec1 hle hcalls, hpos, ?_⟩
            have hs : stepInsn prog sys s = .halt .ok { s with cu := s.cu - 1 } := hsound
            simp only [hs, and_self, true_or]
          · -- host call that never returns
            rename_i hstep
            injection h with h
            have hcalls : (astep prog A).isSys = true → 0 < res.hostCalls := by
              intro _; rw [← h]; exact Nat.succ_pos _
            have hsound := astep_sound prog sys A s hrel hpos (fun hs => hsys (hcalls hs))
            rw [hstep] at hsound
            have hns : (astep prog A).isStuck = false := by rw [hstep]; rfl
            have hle : sum1.Le res := by
              subst h
              exact ⟨Nat.le_max_left _ _, fun _ hh => hh, fun _ hh => hh, Nat.le_succ _⟩
            refine ⟨stepOk_of prog hrel hns hrec hrec1 hle hcalls, hpos, ?_⟩
            obtain ⟨hat, c, s', hs⟩ := hsound
            simp only [hs, hat, or_true]
          · -- single successor
            rename_i A' hstep
            have hcalls : (astep prog A).isSys = true → 0 < res.hostCalls := by
              intro hs; rw [hstep] at hs; cases hs
            have hsound := astep_sound prog sys A s hrel hpos (fun hs => hsys (hcalls hs))
            rw [hstep] at hsound
            have hns : (astep prog A).isStuck = false := by rw [hstep]; rfl
            obtain ⟨s', hs, hrel', hcu', hframe⟩ := hsound
            have hres := explore_le prog budget _ _ _ _ _ h
            have hle : sum1.Le res :=
              Summary.Le.trans (hle01 _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _)) hres.1
            refine ⟨stepOk_of prog hrel hns hrec hrec1 hle hcalls, hpos, ?_⟩
            simp only [hs]
            have hcuInt : s'.cu.toInt = s.cu.toInt - 1 := by rw [hcu']; exact cu_pred_toInt _ hcu1
            refine ⟨by omega, hframe, ?_⟩
            have := ih A' (spent + 1) _ res s' h hrel' (by omega) hsys
            have hkk : res.maxCu - (spent + 1) = k := by omega
            rw [hkk] at this
            exact this
          · -- modeled host call
            rename_i A' cost hstep
            have hres := explore_le prog budget _ _ _ _ _ h
            have hcalls : (astep prog A).isSys = true → 0 < res.hostCalls := by
              intro _
              have := hres.1.hostCalls
              exact Nat.lt_of_lt_of_le (Nat.succ_pos _) this
            have hsound := astep_sound prog sys A s hrel hpos (fun hs => hsys (hcalls hs))
            rw [hstep] at hsound
            have hns : (astep prog A).isStuck = false := by rw [hstep]; rfl
            obtain ⟨hat, hsound⟩ := hsound
            have hle : sum1.Le res :=
              Summary.Le.trans (hle01 _ _ _ _ _ (Nat.le_refl _) (Nat.le_succ _)) hres.1
            refine ⟨stepOk_of prog hrel hns hrec hrec1 hle hcalls, hpos, ?_⟩
            cases hs : stepInsn prog sys s with
            | halt c s' => simp only [hat, or_true]
            | cont s' =>
              rw [hs] at hsound
              obtain ⟨hrel', hlo, hhi, hframe⟩ := hsound
              refine ⟨hhi, hframe, ?_⟩
              have t := ih A' (spent + 1 + cost) _ res s' h hrel' (by omega) hsys
              exact Trace.mono (fun _ hx => hx) _ k s' (by omega) t
          · -- fork
            rename_i A1 A2 hstep
            have hcalls : (astep prog A).isSys = true → 0 < res.hostCalls := by
              intro hs; rw [hstep] at hs; cases hs
            have hsound := astep_sound prog sys A s hrel hpos (fun hs => hsys (hcalls hs))
            rw [hstep] at hsound
            have hns : (astep prog A).isStuck = false := by rw [hstep]; rfl
            obtain ⟨s', hs, hrel', hcu', hframe⟩ := hsound
            have hcuInt : s'.cu.toInt = s.cu.toInt - 1 := by rw [hcu']; exact cu_pred_toInt _ hcu1
            split at h
            · cases h
            · rename_i sum2 h1
              have r1 := explore_le prog budget _ _ _ _ _ h1
              have r2 := explore_le prog budget _ _ _ _ _ h
              have hle : sum1.Le res :=
                ((hle01 _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _)).trans r1.1).trans r2.1
              refine ⟨stepOk_of prog hrel hns hrec hrec1 hle hcalls, hpos, ?_⟩
              simp only [hs]
              refine ⟨by omega, hframe, ?_⟩
              have hkk : res.maxCu - (spent + 1) = k := by omega
              rcases hrel' with hrel' | hrel'
              · have hsteps := r2.1.steps
                have t1 := ih A1 (spent + 1) _ sum2 s' h1 hrel' (by omega)
                  (fun hp => hsys (Nat.lt_of_lt_of_le hp r2.1.hostCalls))
                exact Trace.mono (prog := prog) (sys := sys)
                  (Ok := StepOk prog sum2) (Ok' := StepOk prog res)
                  (fun x hx => ⟨Covers.mono r2.1 _ hx.1, SysCovers.mono r2.1 _ hx.2.1, hx.2.2.1,
                    SysWCovers.mono r2.1 _ hx.2.2.2.1,
                    fun h0 => hx.2.2.2.2 (by have := r2.1.hostCalls; omega)⟩)
                  (sum2.maxCu - (spent + 1)) k s' (by omega) t1
              · have t2 := ih A2 (spent + 1) _ res s' h hrel' (by omega) hsys
                rw [hkk] at t2
                exact t2

/-- **Soundness of the exploration**, for a handler meeting `SysContract`. -/
theorem explore_trace (prog : VerifiedProgram) (sys : SyscallHandler)
    (hsys : SysContract prog sys) (budget : Nat) :
    ∀ (fuel : Nat) (A : AState) (spent : Nat) (sum res : Summary) (s : VmState),
      explore prog budget fuel A spent sum = .ok res → ARel A s →
      (res.maxCu : Int) - spent ≤ s.cu.toInt →
      Trace prog sys (StepOk prog res) (res.maxCu - spent) s :=
  fun fuel A spent sum res s h hrel hcu =>
    explore_trace_gen prog sys budget fuel A spent sum res s h hrel hcu (fun _ => hsys)

/-! ## From traces to `runFuel` -/

/-- A halt at a host call reports the pc of the call. -/
theorem syscall_halt_pc (prog : VerifiedProgram) (sys : SyscallHandler) (s s' : VmState)
    (c : ExitCode) (hcu : ¬ s.cu ≤ 0) (hat : isSyscallAt prog s.pc = true)
    (hst : stepInsn prog sys s = .halt c s') : s'.pc = s.pc := by
  unfold isSyscallAt at hat
  by_cases hpc : s.pc ≥ prog.numSlots
  · simp only [stepInsn, hcu, hpc, ↓reduceIte] at hst
    injection hst with _ h2; subst h2; rfl
  · cases hi : prog.insns[s.pc]! with
    | none => simp only [hi] at hat; cases hat
    | some insn =>
      cases insn <;> simp only [hi] at hat <;> first | (cases hat; done) | skip
      simp only [stepInsn, hcu, hpc, hi, ↓reduceIte] at hst
      split at hst
      · cases hst
      · injection hst with _ h2; subst h2; rfl

/-- A modeled host call does not halt with `ExitCode.ok`. -/
theorem syscall_halt_not_ok (prog : VerifiedProgram) (sys : SyscallHandler)
    (hsys : SysContract prog sys) (s s' : VmState) (c : ExitCode) (hcu : ¬ s.cu ≤ 0)
    (hat : isSyscallAt prog s.pc = true) (hmod : SysModeled prog s.pc)
    (hst : stepInsn prog sys s = .halt c s') : c ≠ .ok := by
  unfold isSyscallAt at hat
  by_cases hpc : s.pc ≥ prog.numSlots
  · simp only [stepInsn, hcu, hpc, ↓reduceIte] at hst
    injection hst with h1 _; subst h1; intro hc; cases hc
  · cases hi : prog.insns[s.pc]! with
    | none => simp only [hi] at hat; cases hat
    | some insn =>
      cases insn <;> simp only [hi] at hat <;> first | (cases hat; done) | skip
      rename_i h
      obtain ⟨k, hk⟩ := hmod h hi
      simp only [stepInsn, hcu, hpc, hi, ↓reduceIte] at hst
      split at hst
      · cases hst
      · rename_i c0 st0 hsy
        injection hst with h1 _; subst h1
        exact hsys.noOkHalt h k _ c0 st0 hk hsy

/-- The input range an instruction may write is inside the write footprint. -/
theorem writeOf_covered (prog : VerifiedProgram) (res : Summary) (s : VmState)
    (hok : StepOk prog res s) (o n : Nat) (h : writeOf prog s = some (o, n)) :
    ∀ j, j < n → res.writes.get! (o + j) ≠ 0 := by
  have hc : Covers res (accessOf prog s) := hok.1
  have hw : SysWCovers res (sysWriteOf prog s) := hok.2.2.2.1
  unfold writeOf at h
  split at h
  · rename_i o' w hacc
    injection h with h; injection h with h1 h2; subst h1; subst h2
    rw [hacc] at hc
    intro j hj
    have := hc j hj
    simpa using this
  · rw [h] at hw; exact hw

/-- A certified trace is a halting `runFuel` run. It ends with `ExitCode.ok`, or inside a host
    call (the reported pc is the call's); when the summary counts no host-call node it ends
    with `ExitCode.ok`. On `ok` at least one compute unit was consumed, the input region kept
    its length, and every input byte outside the write footprint kept its value. The handler's
    contract is needed only when the summary counts a host-call node. -/
theorem Trace.run_gen (prog : VerifiedProgram) (sys : SyscallHandler) (res : Summary)
    (hsys : 0 < res.hostCalls → SysContract prog sys) :
    ∀ (k : Nat) (s : VmState), Trace prog sys (StepOk prog res) k s →
      ∀ n, k ≤ n →
        ∃ c s', runFuel prog sys n s = .halt c s' ∧
          (c = .ok ∨ isSyscallAt prog s'.pc = true) ∧
          (res.hostCalls = 0 → c = .ok) ∧
          (c = .ok →
            s'.cu.toInt ≤ s.cu.toInt - 1 ∧
            s'.mem.input.data.size = s.mem.input.data.size ∧
            ∀ i, res.writes.get! i = 0 →
              s'.mem.input.data.get! i = s.mem.input.data.get! i) := by
  intro k
  induction k with
  | zero => intro s h; exact h.elim
  | succ k ih =>
    intro s h n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Trace] at h
    obtain ⟨hok, hpos, h3⟩ := h
    have hcu1 := cu_ge_one hpos
    cases hst : stepInsn prog sys s with
    | halt c s' =>
      simp only [hst] at h3
      have hnot : isSyscallAt prog s.pc = true → 0 < res.hostCalls := by
        intro hat
        cases h0 : res.hostCalls with
        | zero => have := hok.2.2.2.2 h0; rw [this] at hat; cases hat
        | succ m => exact Nat.succ_pos _
      refine ⟨c, s', by simp only [runFuel, hst], ?_, ?_, ?_⟩
      · rcases h3 with ⟨hc, _⟩ | hat
        · exact Or.inl hc
        · right; rw [syscall_halt_pc prog sys s s' c hpos hat hst]; exact hat
      · intro h0
        rcases h3 with ⟨hc, _⟩ | hat
        · exact hc
        · have := hnot hat; omega
      · intro hc
        rcases h3 with ⟨_, hs'⟩ | hat
        · subst hs'
          refine ⟨?_, rfl, fun _ _ => rfl⟩
          show (s.cu - 1).toInt ≤ s.cu.toInt - 1
          rw [cu_pred_toInt _ hcu1]; exact Int.le_refl _
        · exact absurd hc
            (syscall_halt_not_ok prog sys (hsys (hnot hat)) s s' c hpos hat hok.2.2.1 hst)
    | cont s1 =>
      simp only [hst] at h3
      obtain ⟨hcu', hframe, htr⟩ := h3
      obtain ⟨c, s', hrun, hend, hpure, hokc⟩ := ih s1 htr n' (by omega)
      refine ⟨c, s', by simp only [runFuel, hst]; exact hrun, hend, hpure, ?_⟩
      intro hc
      obtain ⟨hcuF, hsz, hbytes⟩ := hokc hc
      refine ⟨by omega, by rw [hsz, hframe.size], ?_⟩
      intro i hi
      rw [hbytes i hi]
      apply hframe.bytes i
      intro o m hw
      have hcov := writeOf_covered prog res s hok o m hw
      by_cases hin : o ≤ i ∧ i < o + m
      · have := hcov (i - o) (by omega)
        rw [show o + (i - o) = i from by omega] at this
        exact absurd hi this
      · omega

/-- A certified trace is a halting `runFuel` run. It ends with `ExitCode.ok`, or inside a host
    call (the reported pc is the call's). On `ok` at least one compute unit was consumed, the
    input region kept its length, and every input byte outside the write footprint kept its
    value. -/
theorem Trace.run (prog : VerifiedProgram) (sys : SyscallHandler)
    (hsys : SysContract prog sys) (res : Summary) :
    ∀ (k : Nat) (s : VmState), Trace prog sys (StepOk prog res) k s →
      ∀ n, k ≤ n →
        ∃ c s', runFuel prog sys n s = .halt c s' ∧
          (c = .ok ∨ isSyscallAt prog s'.pc = true) ∧
          (c = .ok →
            s'.cu.toInt ≤ s.cu.toInt - 1 ∧
            s'.mem.input.data.size = s.mem.input.data.size ∧
            ∀ i, res.writes.get! i = 0 →
              s'.mem.input.data.get! i = s.mem.input.data.get! i) := by
  intro k s h n hn
  obtain ⟨c, s', hr, hend, _, hok⟩ := Trace.run_gen prog sys res (fun _ => hsys) k s h n hn
  exact ⟨c, s', hr, hend, hok⟩

/-- **Soundness of `analyze` over `Sbpf.runFuel`.**

If the analysis answers `res` for the entry shape `sh`, then every entry state satisfying the
shape with at least `res.maxCu` compute units, run for at least `res.maxCu` steps under a
handler meeting `SysContract`, halts: with `ExitCode.ok`, or inside a modeled host call. On
`ok` the run consumed at least one compute unit, and every input byte whose `res.writes` marker
is clear has its entry value. -/
theorem analyze_run (prog : VerifiedProgram) (sys : SyscallHandler)
    (hsys : SysContract prog sys) (sh : EntryShape)
    (budget fuel : Nat) (res : Summary) (h : analyze prog sh budget fuel = .ok res)
    (s : VmState) (hs : sh.Holds s) (hcu : (res.maxCu : Int) ≤ s.cu.toInt)
    (n : Nat) (hn : res.maxCu ≤ n) :
    ∃ c s', runFuel prog sys n s = .halt c s' ∧
      (c = .ok ∨ isSyscallAt prog s'.pc = true) ∧
      (c = .ok →
        s'.cu.toInt ≤ s.cu.toInt - 1 ∧
        s'.mem.input.data.size = s.mem.input.data.size ∧
        ∀ i, res.writes.get! i = 0 → s'.mem.input.data.get! i = s.mem.input.data.get! i) := by
  have htr := explore_trace prog sys hsys budget fuel sh.init 0 _ res s h hs (by simpa using hcu)
  exact Trace.run prog sys hsys res _ s htr n (by simpa using hn)

/-- **A summary without host-call nodes needs no assumption on the handler.**

If the analysis answers `res` with `res.hostCalls = 0`, then under *any* syscall handler every
entry state satisfying the shape with at least `res.maxCu` compute units, run for at least
`res.maxCu` steps, halts with `ExitCode.ok`: the run never reaches a `callSyscall`
instruction. It consumed at least one compute unit, the input region kept its length, and
every input byte whose `res.writes` marker is clear has its entry value. -/
theorem pure_no_syscall_run (prog : VerifiedProgram) (sys : SyscallHandler) (sh : EntryShape)
    (budget fuel : Nat) (res : Summary) (h : analyze prog sh budget fuel = .ok res)
    (hpure : res.hostCalls = 0)
    (s : VmState) (hs : sh.Holds s) (hcu : (res.maxCu : Int) ≤ s.cu.toInt)
    (n : Nat) (hn : res.maxCu ≤ n) :
    ∃ s', runFuel prog sys n s = .halt .ok s' ∧
      s'.cu.toInt ≤ s.cu.toInt - 1 ∧
      s'.mem.input.data.size = s.mem.input.data.size ∧
      ∀ i, res.writes.get! i = 0 → s'.mem.input.data.get! i = s.mem.input.data.get! i := by
  have hsys : 0 < res.hostCalls → SysContract prog sys := fun hp => by omega
  have htr := explore_trace_gen prog sys budget fuel sh.init 0 _ res s h hs
    (by simpa using hcu) hsys
  obtain ⟨c, s', hr, _, hp, hok⟩ :=
    Trace.run_gen prog sys res hsys _ s htr n (by simpa using hn)
  have hc : c = .ok := hp hpure
  subst hc
  exact ⟨s', hr, hok rfl⟩

#trjitt_verify_axioms explore_trace
#trjitt_verify_axioms Trace.run
#trjitt_verify_axioms analyze_run
#trjitt_verify_axioms pure_no_syscall_run

end Trjitt.Analysis
