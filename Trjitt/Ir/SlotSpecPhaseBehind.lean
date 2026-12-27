-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.SlotSpecPhaseMain
import Trjitt.Ir.SlotSpecPlan
import Trjitt.SbpfEncode

/-!
# Starting behind the prefix, with phases (`Trjitt.Ir.SlotSpecialize`)

`specializePhases` starts like `specializeBehind`: a call enters the residual with a snapshot of the state behind the work all calls have in common. What follows is a residual with
phases and bail-outs. `checkPhased_sound` is the guarantee, against the original program.
-/

namespace Trjitt.Ir.SlotSpecialize

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Backend Trjitt.Ir.SlotSpec

structure Phased where
  /-- The residual. Its entry pc is where a call enters it. -/
  prog  : PackedIrProg
  cert  : PhCert
  /-- Slots of the original an indirect call in kept code may enter. -/
  L     : BitSet
  /-- What the skipped part costs. A call with a smaller budget runs the original program. -/
  needs : Nat
  /-- What the host debits. -/
  debit : Nat
  /-- Instructions of the original that are skipped, and those run instead. -/
  steps : Nat
  extra : Nat
  /-- Registers, pc, stack and heap a call is entered with. -/
  state : VmState
  log   : Array String := #[]

/-! ## 1. The check -/


/-- The calls a phase may leave out: those the host vouches for, but no message of the program. -/
def silent (allow : UInt32 → Bool) (h : UInt32) : Bool := allow h && h != SYS_SOL_LOG

theorem PhaseHost.silent {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {sys : SyscallHandler} (h : PhaseHost c allow M sys) : PhaseHost c (silent allow) M sys where
  model := h.model
  exact := fun q s s' ha => h.exact q s s' (by simp only [SlotSpecialize.silent, Bool.and_eq_true] at ha; exact ha.1)
  poor  := fun q s k ha => h.poor q s k (by simp only [SlotSpecialize.silent, Bool.and_eq_true] at ha; exact ha.1)
  pcWf  := h.pcWf
  blind := h.blind
  bail  := h.bail

/-- Everything the theorem needs. `none`: accepted; otherwise what is wrong. -/
def checkPhased (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (env : SlotEnv) (P : PackedIrProg) (r : Phased) : Option String :=
  let B := openBase P
  let u := r.state
  if !((DirectEntries.scan P P.numSlots 0 (BitSet.empty P.numSlots)).isSome && decide (env.template.frames.size = 0) && decide (u.frames.size = 0) && decide (u.regs.size = 11) &&
      decide (u.mem.extRegions.size = 0)) then some "shape"
  else
    match phaseRun c allow M B r.steps ⟨env.template, env.marks, .start env.template env.marks, 0⟩, phaseRun c allow M r.prog r.extra ⟨u, env.marks.onlyInput u, .start u env.marks, 0⟩ with
    | some a, some b =>
      if !(decide (0 < r.steps) && decide (0 < r.extra) && agreeBy r.cert.φ a b && decide (b.k ≤ a.k) && decide (r.needs = a.k) && decide (r.debit = a.k - b.k)) then some "entry"
      else (certPhases c (silent allow) M B r.prog r.cert r.L ⟨env.maxSteps, env.maxForks⟩ b.t b.T).map fun p => s!"slot {p}, from {r.cert.φ.at p}"
    | _, _ => some "prefix"

/-! ## 2. The guarantee -/

/-- The outcome of the original program for an outcome of the residual: the same, but for the names of slots. -/
def Renamed (φ : Origin) (v w : VmState) : Prop :=
  w.pc = φ.at v.pc ∧ w.cu = v.cu ∧ w.frames = (φ.map v).frames ∧ w.mem = v.mem

/-- Projection onto exit code and CU alone. Only `Dies` certifies the cause of a syscall abort.
For an exhausted run, whoever does not stop it by its fuel sees it run out of units, at an instruction or inside a system call. -/
def Spent (P : PackedIrProg) (sys : SyscallHandler) (st : VmState) : Prop :=
  ∀ f, ∃ e w, packedSemantics.runFuel P sys f st = .halt e w ∧ (e = .outOfCompute ∨ (e = .syscallAbort ∧ w.cu.toInt ≤ 0))

theorem spent_of_dies {c : SyscallCfg} {allow : UInt32 → Bool} {P : PackedIrProg} {sys : SyscallHandler} {st : VmState} {s : PackedIrState} (h : Leads P sys { vm := st } s) (d : Dies c allow P sys s) : Spent P sys st := fun f => by
  obtain ⟨e, w, hw, hb⟩ := (h.dies d).outcome f
  exact ⟨e, w, hw, hb.imp id fun h => ⟨h.1, h.2.1⟩⟩

/-- **Phases, end to end.** Let the check accept `r`, and let `st` be a call that matches the environment and can pay `r.needs` units. The host enters `r.prog` in
`reentryState st r.state cu`, with `r.debit` units less. Then
* what the residual ends with other than running out of compute units, the original program ends with on `st`, with the same memory, units and result, unless the residual gave up;
* what the original ends with other than running out of compute units, the residual ends with, or it gives up;
* where one of them ends inside a system call without the units for it, the other runs out of units too, perhaps at an instruction (`Spent`). The runtime has
  different errors for the two, so a host whose residual ran out of units runs the original program;
* on a bailout other than fuel or compute exhaustion, changing every cross-program invocation handler leaves the entire result unchanged, starting at reentry. -/
theorem checkPhased_sound {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {env : SlotEnv} {P : PackedIrProg} {r : Phased} (h : checkPhased c allow M env P r = none)
    (hui : r.state.mem.input = env.template.mem.input) (hro : r.state.mem.rodata = env.template.mem.rodata) {sys : SyscallHandler} (hh : PhaseHost c allow M sys) {st : VmState}
    (hm : env.Matches st) (hcu : (r.needs : Int) ≤ st.cu.toInt) {cu : Int64} (hd : cu.toInt = st.cu.toInt - r.debit)
    (hland : ∀ s J, (∀ f, packedSemantics.runFuel r.prog sys (J + f) (reentryState st r.state cu) = packedSemantics.runFuel r.prog sys f s) →
      KeptLand r.prog r.cert.K r.L r.cert.φ.n sys { vm := s }) :
    (∀ f k v, packedSemantics.runFuel r.prog sys f (reentryState st r.state cu) = .halt k v → k ≠ .outOfCompute →
      GaveUp r.prog v ∨ (∃ f' w, packedSemantics.runFuel P sys f' st = .halt k w ∧ Renamed r.cert.φ v w ∧ (k = .ok → w.getReg 0 = v.getReg 0)) ∨
        (k = .syscallAbort ∧ v.cu.toInt ≤ 0 ∧ Dies c (silent allow) r.prog sys { vm := reentryState st r.state cu } ∧
          Dies c (silent allow) (openBase P) sys { vm := st } ∧ Spent P sys st)) ∧
    (∀ f k w, packedSemantics.runFuel P sys f st = .halt k w → k ≠ .outOfCompute →
      (∃ f' k' v, packedSemantics.runFuel r.prog sys f' (reentryState st r.state cu) = .halt k' v ∧ (GaveUp r.prog v ∨ (k' = k ∧ Renamed r.cert.φ v w ∧ (k = .ok → w.getReg 0 = v.getReg 0)))) ∨
        (k = .syscallAbort ∧ w.cu.toInt ≤ 0 ∧ Dies c (silent allow) (openBase P) sys { vm := st } ∧
          Dies c (silent allow) r.prog sys { vm := reentryState st r.state cu })) ∧
    ∀ sys', SameOutside sys sys' → ∀ f k v,
      packedSemantics.runFuel r.prog sys f (reentryState st r.state cu) = .halt k v →
      k ≠ .outOfCompute → GaveUp r.prog v →
      packedSemantics.runFuel r.prog sys' f (reentryState st r.state cu) = .halt k v := by
  unfold checkPhased at h
  dsimp only at h
  split at h
  · cases h
  rename_i hg
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩ := hg
  split at h
  rotate_left
  · cases h
  rename_i a b ha hb
  split at h
  · cases h
  rename_i hg
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hg
  have hc : certPhases c (silent allow) M (openBase P) r.prog r.cert r.L ⟨env.maxSteps, env.maxForks⟩ b.t b.T = none := by simpa using h
  have hm : PrefixRel env.marks st env.template := hm
  have hue : r.state.mem.extRegions = #[] := Array.eq_empty_of_size_eq_zero g4
  have huf : r.state.frames = #[] := Array.eq_empty_of_size_eq_zero g2
  -- both runs up to where they meet
  have ha0 : a.t.mem.extRegions = #[] := by
    have hk3 := k3
    simp only [agreeBy, Bool.and_eq_true, decide_eq_true_eq] at hk3
    exact Array.eq_empty_of_size_eq_zero hk3.1.2
  have o1 : On (srcBytes st.mem) st { vm := st } ⟨env.template, env.marks, .start env.template env.marks, 0⟩ :=
    ⟨hm, .startAll hm.mem (by rw [hm.frames.size]; exact g1), rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdd : (reentryState st r.state cu).cu.toInt = st.cu.toInt - r.debit := hd
  rw [k5] at hcu
  obtain ⟨s1, p1, l1⟩ := (phaseRun_run hh.model hh.exact hh.poor r.steps _ a _ k1 ha o1 (by show ((0 : Nat) : Int) ≤ _; omega)).1 hcu
  have hste : st.mem.extRegions = #[] := by
    have hs1e : s1.vm.mem.extRegions = #[] := p1.rel.mem.extA_of_empty ha0
    have hsz : (extMeta s1.vm.mem).size = (extMeta st.mem).size := congrArg Array.size p1.ext
    rw [extMeta_size, extMeta_size, hs1e] at hsz
    exact Array.eq_empty_of_size_eq_zero hsz.symm
  have hte : env.template.mem.extRegions = #[] :=
    Array.eq_empty_of_size_eq_zero (by rw [← hm.mem.extSize, hste]; rfl)
  have hrel : PrefixRel (env.marks.onlyInput r.state) (reentryState st r.state cu) r.state := by
    refine ⟨rfl, ⟨by rw [huf]; rfl, by rw [huf]; rfl, fun i hi => by rw [huf] at hi; exact absurd hi (Nat.not_lt_zero _)⟩, ⟨rfl, by rw [g3]; decide, by change 11 ≤ 16; decide, fun _ _ => rfl⟩,
      ⟨⟨rfl, rfl, rfl, Array.size_replicate, fun _ _ _ => rfl⟩, by rw [hui]; exact hm.mem.input,
       ⟨rfl, rfl, rfl, Array.size_replicate, fun _ _ _ => rfl⟩, hm.mem.rodata.trans hro.symm,
       by show st.mem.extRegions.size = r.state.mem.extRegions.size; rw [hste, hue],
       by show env.marks.ext.size = r.state.mem.extRegions.size; rw [hue, hm.mem.mkExt, hte],
       fun i hi => by rw [hue] at hi; exact absurd hi (Nat.not_lt_zero _)⟩⟩
  have hsrcEq : srcBytes (reentryState st r.state cu).mem = srcBytes st.mem := srcBytes_congr rfl rfl
  have hstEq : Prov.start r.state (env.marks.onlyInput r.state) = Prov.start r.state env.marks := rfl
  have o2 : On (srcBytes st.mem) (reentryState st r.state cu) { vm := reentryState st r.state cu } ⟨r.state, env.marks.onlyInput r.state, .start r.state env.marks, 0⟩ :=
    ⟨hrel, hstEq ▸ hsrcEq ▸ Copy.startAll hrel.mem (s := reentryState st r.state cu) rfl, rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- Replay the residual entry under *both* handlers. A Twin identifies one common
  -- cut and fuel debit, so the suffix theorem applies at exactly that cut.
  have entry := fun {sys'} (hq : SameOutside sys sys') =>
    phaseRun_same hq hh.model hh.exact hh.poor r.extra _ b _ k2 hb o2
      (by show ((0 : Nat) : Int) ≤ _; rw [hdd]; omega) (by rw [hdd]; omega)
  have plain : ∀ s, On (srcBytes st.mem) (reentryState st r.state cu) s b → s = { vm := s.vm } := by
    intro s hs
    have a1 := hs.win0; have a2 := hs.win1; have a3 := hs.warm
    obtain ⟨v, w0, w1, w⟩ := s
    simp only at a1 a2 a3; subst a1 a2 a3; rfl
  obtain ⟨s2, p2, twin⟩ := entry (sys' := sys) (fun _ _ _ => rfl)
  have l2 := twin.leads
  have e := agree_sound (agreeBy_agree k3) p1 (p2.relabel r.cert.φ.at) rfl (by rw [hdd]; show _ - (a.k : Int) = _ - (b.k : Int); omega) rfl rfl rfl rfl rfl
  have es := plain s2 p2
  have e1 : s1 = { vm := r.cert.φ.map s2.vm } := by rw [← e]; rw [es]; rfl
  rw [e1] at l1
  rw [es] at l2
  have m1 := l1
  have m2 := l2
  obtain ⟨J1, i0, i1, i2⟩ := l1
  obtain ⟨J2, j0, j1, j2⟩ := l2
  have hag : ∀ i, i < P.numSlots → DirectEntries.agrees P i = true := scan_agrees P g0
  have hbase : ∀ f, OutcomeObsEq (packedSemantics.runFuel (openBase P) sys f st) (packedSemantics.runFuel P sys f st) := fun f => DirectEntries.run_eq P sys (everywhere P.numSlots) hag f st
  -- the kept code of the residual
  have suffix := fun (s : PackedIrState) (hs : On (srcBytes st.mem) (reentryState st r.state cu) s b)
      (J : Nat) (hj : ∀ f, packedSemantics.runFuel r.prog sys (J + f) (reentryState st r.state cu) =
        packedSemantics.runFuel r.prog sys f s.vm) =>
    phases_sound hc (PhaseHost.silent hh) hs.rel (hland s.vm J hj)
  have q := suffix s2 p2 J2 j1
  refine ⟨?_, ?_, ?_⟩
  · intro f k v hr hk
    by_cases g : f < J2
    · obtain ⟨w, hw⟩ := j2 f g
      have hr : packedSemantics.runState r.prog sys f { vm := reentryState st r.state cu } = .halt k v := hr
      rw [hw] at hr; cases hr; exact absurd rfl hk
    have hr : packedSemantics.runState r.prog sys f { vm := reentryState st r.state cu } = .halt k v := hr
    rw [show f = J2 + (f - J2) by omega, j1] at hr
    rcases q.1 _ k v hr hk with h' | ⟨f', h'⟩ | ⟨h', d⟩
    · exact .inl h'
    rotate_left
    · obtain ⟨_, _, he, why⟩ := h'.outcome (f - J2)
      rw [hr] at he; cases he
      rcases why with h' | ⟨h1, h2, -⟩
      · exact absurd h' hk
      refine .inr (.inr ⟨h1, h2, m2.dies h', m1.dies d, fun g => ?_⟩)
      obtain ⟨e, u, hu, hb⟩ := spent_of_dies m1 d g
      have ho := hbase g
      rw [hu] at ho
      cases hP : packedSemantics.runFuel P sys g st with
      | cont w => rw [hP] at ho; exact ho.elim
      | halt e' w =>
        rw [hP] at ho
        obtain ⟨rfl, -, x2, -⟩ := ho
        exact ⟨e, w, rfl, hb.imp id fun h => ⟨h.1, by rw [← x2]; exact h.2⟩⟩
    refine .inr (.inl ⟨J1 + f', ?_⟩)
    have hB : packedSemantics.runFuel (openBase P) sys (J1 + f') st = .halt k (r.cert.φ.map v) := (i1 f').trans h'
    have ho := hbase (J1 + f')
    rw [hB] at ho
    cases hP : packedSemantics.runFuel P sys (J1 + f') st with
    | cont w => rw [hP] at ho; exact ho.elim
    | halt k' w =>
      rw [hP] at ho
      obtain ⟨rfl, x1, x2, x3, x4, x5⟩ := ho
      exact ⟨w, rfl, ⟨x1.symm, x2.symm, x3.symm, x4.symm⟩, fun hok => (x5 hok).symm⟩
  · intro f k w hr hk
    have ho := hbase f
    rw [hr] at ho
    cases hB : packedSemantics.runFuel (openBase P) sys f st with
    | cont u => rw [hB] at ho; exact ho.elim
    | halt k' u =>
      rw [hB] at ho
      obtain ⟨rfl, x1, x2, x3, x4, x5⟩ := ho
      have hB : packedSemantics.runState (openBase P) sys f { vm := st } = .halt k' u := hB
      by_cases g : f < J1
      · obtain ⟨w', hw⟩ := i2 f g; rw [hw] at hB; cases hB; exact absurd rfl hk
      rw [show f = J1 + (f - J1) by omega, i1] at hB
      rcases q.2.1 _ k' u hB hk with ⟨f', k2, v, h1, h2⟩ | ⟨h1, d⟩
      rotate_left
      · obtain ⟨_, _, he, why⟩ := h1.outcome (f - J1)
        rw [hB] at he; cases he
        rcases why with bad | ⟨hab, h2, -⟩
        · exact absurd bad hk
        · exact .inr ⟨hab, by rw [← x2]; exact h2, m1.dies h1, m2.dies d⟩
      refine .inl ⟨J2 + f', k2, v, (j1 f').trans h1, h2.imp id fun ⟨h3, h4⟩ => ?_⟩
      subst h4
      exact ⟨h3, ⟨x1.symm, x2.symm, x3.symm, x4.symm⟩, fun hok => (x5 hok).symm⟩

  · intro sys' hq f k v hr hk hg
    obtain ⟨s, hs, J, _, hj, hj', early⟩ := entry hq
    rw [plain s hs] at hj hj'
    change packedSemantics.runState _ _ f _ = _ at hr ⊢
    by_cases hlt : f < J
    · obtain ⟨w, hw⟩ := early f hlt
      rw [hw] at hr
      cases hr
      exact absurd rfl hk
    rw [show f = J + (f - J) by omega, hj] at hr
    rw [show f = J + (f - J) by omega, hj']
    exact (suffix s hs J hj).2.2.2 sys' hq _ k v hr hk hg

/-! ## Invocation trace

`SameOutside` quantifies over handlers that can stop the machine on the
first invocation. Use one to exclude actual dispatch, including cold text
and the case where the invocation itself would halt. -/

/-- Does this packed step dispatch a CPI? The cold path decodes raw text. -/
def dispatchesCpi (P : PackedIrProg) (s : PackedIrState) : Bool :=
  if s.vm.cu ≤ 0 then false
  else if s.vm.pc ≥ P.numSlots then false
  else if s.coldMidBlock && !P.isLeader s.vm.pc then
    if P.getSlot s.vm.pc == .empty then false
    else match decodeAtWithMode P.version P.rawText s.vm.pc P.version.staticSyscalls with
      | .ok i => invokes (.ofInsn i)
      | .error _ => false
  else invokes (P.getSlot s.vm.pc)

/-- Every executed step avoids both CPI hashes. A fused step consumes its
    extra fuel before any following step is reached. -/
def NoInvocation (P : PackedIrProg) (sys : SyscallHandler) : Nat → PackedIrState → Prop
  | 0, _ => True
  | f + 1, s => dispatchesCpi P s = false ∧
    match stepPackedIr P sys s with
    | .cont t => NoInvocation P sys f t
    | .contSpan k t _ => k ≤ f → NoInvocation P sys (f - k) t
    | .halt .. | .haltSpan .. => True
termination_by f _ => f
decreasing_by all_goals omega

private def stopAtCpi (sys : SyscallHandler) : SyscallHandler := fun h s =>
  if isCpiHash h then .halt .outOfCompute s else sys h s

private theorem stopAtCpi_step (P : PackedIrProg) (sys : SyscallHandler) (s : PackedIrState) :
    (dispatchesCpi P s = false ∧ stepPackedIr P (stopAtCpi sys) s = stepPackedIr P sys s) ∨
    ∃ v, stepPackedIr P (stopAtCpi sys) s = .halt .outOfCompute v := by
  have op (i : IrOpView) (t : PackedIrState) (cold : Bool) :
      (invokes i = false ∧ stepOpView P (stopAtCpi sys) i t cold = stepOpView P sys i t cold) ∨
      ∃ v, stepOpView P (stopAtCpi sys) i t cold = .halt .outOfCompute v := by
    cases i with
    | callSyscall h =>
      cases hi : isCpiHash h with
      | false =>
        exact .inl ⟨hi, by simp only [stepOpView, stopAtCpi, hi, Bool.false_eq_true, ↓reduceIte]⟩
      | true =>
        simp only [stepOpView, stopAtCpi, hi, ↓reduceIte]
        exact .inr ⟨_, rfl⟩
    | _ => exact .inl ⟨rfl, rfl⟩
  unfold dispatchesCpi stepPackedIr
  split
  · exact .inl ⟨rfl, rfl⟩
  split
  · exact .inl ⟨rfl, rfl⟩
  split
  · split
    · exact .inl ⟨rfl, rfl⟩
    cases decodeAtWithMode P.version P.rawText s.vm.pc P.version.staticSyscalls with
    | ok i => exact op (.ofInsn i) s true
    | error _ => exact .inl ⟨rfl, rfl⟩
  · exact op _ _ _

private theorem stopAtCpi_run {P : PackedIrProg} {sys : SyscallHandler} {k : ExitCode} {v : VmState}
    (hk : k ≠ .outOfCompute) (f : Nat) (s : PackedIrState)
    (hr : packedSemantics.runState P (stopAtCpi sys) f s = .halt k v) :
    NoInvocation P sys f s := by
  induction f using Nat.strongRecOn generalizing s with
  | ind f ih =>
    cases f with
    | zero => exact by rw [NoInvocation]; trivial
    | succ f =>
      rw [PackedSemantics.runState] at hr
      rcases stopAtCpi_step P sys s with ⟨h, hs⟩ | ⟨w, hw⟩
      · rw [NoInvocation]
        refine ⟨h, ?_⟩
        rw [show packedSemantics.step P (stopAtCpi sys) s = stepPackedIr P sys s from hs] at hr
        cases he : stepPackedIr P sys s with
        | cont t => rw [he] at hr; exact ih _ (by omega) t hr
        | contSpan j t short =>
          rw [he] at hr
          intro hj
          simp only [hj, ↓reduceIte] at hr
          exact ih _ (by omega) t hr
        | halt | haltSpan => trivial
      · rw [show packedSemantics.step P (stopAtCpi sys) s = .halt .outOfCompute w from hw] at hr
        cases hr
        exact absurd rfl hk

/-- An ordinary bailout is safe to retry as far as CPI is concerned.
    The trace starts at the actual reentry state, before the residual prefix. -/
theorem checkPhased_noInvocation {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {env : SlotEnv} {P : PackedIrProg} {r : Phased} (h : checkPhased c allow M env P r = none)
    (hui : r.state.mem.input = env.template.mem.input) (hro : r.state.mem.rodata = env.template.mem.rodata) {sys : SyscallHandler} (hh : PhaseHost c allow M sys) {st : VmState}
    (hm : env.Matches st) (hcu : (r.needs : Int) ≤ st.cu.toInt) {cu : Int64} (hd : cu.toInt = st.cu.toInt - r.debit)
    (hland : ∀ s J, (∀ f, packedSemantics.runFuel r.prog sys (J + f) (reentryState st r.state cu) = packedSemantics.runFuel r.prog sys f s) →
      KeptLand r.prog r.cert.K r.L r.cert.φ.n sys { vm := s })
    {f : Nat} {k : ExitCode} {v : VmState}
    (hr : packedSemantics.runFuel r.prog sys f (reentryState st r.state cu) = .halt k v)
    (hk : k ≠ .outOfCompute) (hg : GaveUp r.prog v) :
    NoInvocation r.prog sys f { vm := reentryState st r.state cu } := by
  have same : SameOutside sys (stopAtCpi sys) := fun h s he => by simp [stopAtCpi, he]
  exact stopAtCpi_run hk _ _ ((checkPhased_sound h hui hro hh hm hcu hd hland).2.2 _ same f k v hr hk hg)

#trjitt_verify_axioms stopAtCpi_step
#trjitt_verify_axioms stopAtCpi_run
#trjitt_verify_axioms checkPhased_noInvocation

/-! ## 3. The search (untrusted) -/

/-- The state after `n` steps of the template's run, with the names the slots have in the copies. -/
def inCopies (K : Copies) (o : Own) (n : Nat) (t : VmState) : VmState := Id.run do
  let mut calls : Array Nat := #[]
  for i in [0:n] do
    let d := o.depth[i]!
    while calls.size > d do calls := calls.pop
    if (if i + 1 < o.depth.size then o.depth[i + 1]! else d) > d then calls := calls.push i
  while calls.size > t.frames.size do calls := calls.pop
  let ks := calls
  return { t with pc := K.way.getD n 0, frames := t.frames.mapIdx fun k f => { f with returnPc := K.way.getD (ks.getD k 0) 0 + 1 } }

structure PhaseLimits where
  /-- Rounds of the planner. -/
  rounds : Nat := 9
  /-- Slots of all copies. -/
  slots  : Nat := 400000
  /-- Steps a phase has at least. -/
  least  : Nat := 32

/-- A host for the template's own run whose invocations return 0 and change nothing. -/
def quietHost (c : SyscallCfg) : SyscallHandler := fun h v => if isCpiHash h then .cont (v.setReg 0 0) else slotHandler c h v

/-- The residual as the result of a specialization. Of its system calls it says only that they are among those of the original `P`. -/
def Phased.spec (r : Phased) (P : PackedIrProg) : SpecResult where
  prog := r.prog
  certified := true
  callxFree := noKeptCallx r.prog r.cert.K
  use := { openCpi := true, hashes := P.numSlots.fold (fun i _ (a : Array UInt32) => match P.getSlot i with | .callSyscall h => if a.contains h then a else a.push h | _ => a) #[] }
  steps := r.steps
  keep := r.cert.K
  path := BitSet.empty 0
  forks := 0
  joins := 0
  leaves := #[]

/-- The text of the slots from `n` on, as the decoder reads it: compiled code steps through the text when a block cannot be paid for. A no-op is a jump to the next slot. -/
def withText (R : PackedIrProg) (n : Nat) : PackedIrProg := Id.run do
  let put (t : ByteArray) (pc : Nat) (w : RawWord) : ByteArray := (pushRawWord ByteArray.empty w).copySlice 0 t (8 * pc) 8
  let mut t := R.rawText
  for pc in [n:R.numSlots] do
    let i : Option Insn := match R.getSlot pc with
      | .alu64Imm a b c => some (.alu64Imm a b c) | .alu64Reg a b c => some (.alu64Reg a b c) | .alu32Imm a b c => some (.alu32Imm a b c) | .alu32Reg a b c => some (.alu32Reg a b c)
      | .endian a b => some (.endian a b) | .lddw a b => some (.lddw a b) | .ldx a b c d => some (.ldx a b c d) | .stx a b c d => some (.stx a b c d) | .stImm a b c d => some (.stImm a b c d)
      | .ja a => some (.ja a) | .jcc64Imm a b c d => some (.jcc64Imm a b c d) | .jcc64Reg a b c d => some (.jcc64Reg a b c d)
      | .jcc32Imm a b c d => some (.jcc32Imm a b c d) | .jcc32Reg a b c d => some (.jcc32Reg a b c d)
      | .callImm g => some (.callImm g.toNat) | .callSyscall h => some (.callSyscall h) | .callReg r => some (.callReg r) | .exit => some .exit
      | .nop _ => some (.ja 0)
      | _ => none
    match i with
    | none => pure ()
    | some i =>
      let (w, w2) := encodeInsnRaw R.version pc i
      t := put t pc w
      match w2 with
      | some w => t := put t (pc + 1) w
      | none => pure ()
  return { R with rawText := t }

/-- The slots the check goes through, or where it fails. -/
def walked (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (B R : PackedIrProg) (C : PhCert) (lim : PrefixLimits) (t : VmState) (T : Marks) : Except Nat BitSet :=
  let step (y : PhState) (a : PhBudget × BitSet) : Except Nat (JoinExplore.Out PhState × PhBudget × BitSet) :=
    (phStep c allow M B R C y a.1).map fun (o, b) => (o, b, a.2.set y.x.t.pc)
  (JoinExplore.explore (phMachine C.G step (fun y => y.x.t.pc)) prefixPolicy (prefixFuel lim.steps) ⟨⟨t, T⟩, false, []⟩
    (⟨lim.steps, lim.forks, Heads.start C.G, Heads.start C.G⟩, BitSet.empty R.numSlots)).map (·.2)

/-- One attempt: enter behind `n` steps. -/
def phasedAt (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (env : SlotEnv) (P : PackedIrProg) (lim : PhaseLimits) (K : Copies) (o : Own) (n : Nat) : Except String Phased := do
  let some a := skipRun c allow M (openBase P) n ⟨env.template, env.marks, .start env.template env.marks, 0⟩ | throw "prefix"
  if !covered a then throw "covered"
  let a := { a with t := inCopies K o n a.t }
  let some q := planPhases c (silent allow) M env P K a.t a.T lim.rounds lim.least | throw "plan"
  -- the calls of the prefix are made anew from their places, which no path may go through
  let sites := (Array.range a.t.frames.size).map fun k => a.t.frames[k]!.returnPc - 1
  if sites.any fun p => q.acc.path.test p || q.C.K.test p || (q.C.H[p]?).isSome then throw "site"
  let free := q.R.numSlots.fold (fun i _ (f : BitSet) => if (q.free.test i && !q.acc.pen.used.test i) || sites.contains i then f.set i else f) (BitSet.empty q.R.numSlots)
  let some (p, entry) := reentryCode P.cfg q.R free env.marks.input env.template.mem.input.data a | throw "entry"
  let u := { snapshotOf env a entry with mem := { (snapshotOf env a entry).mem with input := env.template.mem.input, rodata := env.template.mem.rodata, extRegions := #[] } }
  let R0 := { p.R with entryPc := entry, leaders := q.R.leaders.set entry }
  let some b := phaseRun c allow M R0 p.n ⟨u, env.marks.onlyInput u, .start u env.marks, 0⟩ | throw "entry run"
  -- what no call reaches is blank: an `exit`, or a no-op where an indirect call stays, as in `SlotSpecialize.plan`
  let seen ← (walked c (silent allow) M (openBase P) R0 q.C ⟨env.maxSteps, env.maxForks⟩ b.t b.T).mapError fun e => s!"slot {e}, from {q.C.φ.at e}"
  let live (i : Nat) : Bool := q.C.K.test i || seen.test i || p.used.test i || q.acc.pen.used.test i || q.gone.test i
  let fill : IrOpView := if noKeptCallx R0 q.C.K then .exit else .nop 1
  let R := R0.numSlots.fold (fun i _ (R : PackedIrProg) => if live i then R else match R.getSlot i with | .empty | .lddw _ _ => R | _ => R.setSlot i fill) R0
  let R := withText R P.numSlots
  return { prog := R, cert := q.C, L := q.L, needs := a.k, debit := a.k - b.k, steps := n, extra := p.n, state := u, log := q.log }

/-- A residual with phases, for the farthest place it can start from. -/
def specializePhases (host : SyscallHandler) (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (env : SlotEnv) (P : PackedIrProg) (lim : PhaseLimits := {}) : Except String Phased :=
  let B := openBase P
  let s := scan c allow M B env.maxSteps 0 ⟨env.template, env.marks, .start env.template env.marks, 0⟩ {}
  let o := ownRun host c (silent allow) M B 400000 env.template env.marks {}
  let K := makeCopies P o lim.slots
  s.places.foldl (init := .error "") fun r n =>
    match r with
    | .ok r => .ok r
    | .error e =>
      match phasedAt c allow M env P lim K o n with
      | .error e' => .error s!"{e} at {n}: {e'};"
      | .ok r => match checkPhased c allow M env P r with
        | none => .ok r
        | some e' => .error s!"{e} at {n}: {e'};"

#trjitt_verify_axioms checkPhased_sound

end Trjitt.Ir.SlotSpecialize
