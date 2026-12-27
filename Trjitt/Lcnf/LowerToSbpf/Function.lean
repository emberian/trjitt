import Trjitt.Lcnf.LowerToSbpf.Sound

/-!
# Soundness for whole functions

`compileLcnfToSbpf_sound_outcome` and its cases `_sound`, `_abort_sound` and `_trap_sound`: the program
compiled from `f` does what `evalLcnfFun` says, from every state in which a runtime starts it. A
function that keeps `frameWords f ≠ 0` words in the stack frame needs the stack of the runtime
(`FrameReady`) and is evaluated on the memory without these words (`frameMask`). When `frameWords f = 0`
both are trivial.
-/

namespace Trjitt.Lcnf

open Trjitt.Sbpf

/-- The stack a program that keeps `k` words of it needs: none for `k = 0`, otherwise the stack
    region at `0x200000000`, writable, of at least 4096 bytes and apart from the other regions,
    and `r10` at the end of its first frame. -/
def FrameReady (k : Nat) (st : VmState) : Prop :=
  k = 0 ∨ (StackOk st.mem ∧ st.getReg 10 = entryFp)

theorem frameReady_zero (st : VmState) : FrameReady 0 st := .inl rfl

/-! ### Parameters -/

private theorem initParamRegMapAux_wf (k : Nat) :
    ∀ (base : Nat) (ids : List Nat),
      base + ids.length ≤ 7 → RegMapWf k (initParamRegMapAux base ids)
  | _, [], _ => fun _ h => by cases h
  | base, id :: rest, hle => fun p hp => by
    simp only [List.length_cons] at hle
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact locOk_iff.mpr (.inl (by dsimp only; omega))
    · exact initParamRegMapAux_wf k (base + 1) rest (by omega) p hp'

private theorem initParamRegMapAux_bound :
    ∀ (base : Nat) (ids : List Nat) (id : Nat), id ∈ ids →
      ∃ l, regMapLookup (initParamRegMapAux base ids) id = some l
  | _, [], _, h => by cases h
  | base, x :: rest, id, h => by
    by_cases he : id = x
    · exact ⟨base, by simp [initParamRegMapAux, regMapLookup, he]⟩
    · rw [initParamRegMapAux, regMapLookup_cons_ne he]
      exact initParamRegMapAux_bound (base + 1) rest id ((List.mem_cons.mp h).resolve_left he)

private theorem initImpFunEnvAux_agree_params :
    ∀ (ps : List LcnfParam) (argVals : List UInt64) (b : ImpEnv) (base : Nat)
      (st0 : VmState) (impEnv : ImpEnv),
      noDupNat (ps.map (·.id)) = true →
      base + (manyParamIds ps).length ≤ 7 →
      initImpFunEnvAux b ps argVals = some impEnv →
      (∀ i (hi : i < argVals.length), st0.getReg (UInt8.ofNat (base + i)) = argVals[i]) →
      RegsAgree impEnv (initParamRegMapAux base (manyParamIds ps)) st0 := by
  intro ps
  induction ps with
  | nil =>
    intro argVals _ _ _ _ _ _ _ _ id r hlu
    simp [manyParamIds, manyParams, initParamRegMapAux, regMapLookup] at hlu
  | cons p rest ih =>
    intro argVals b base st0 impEnv hnd hle hinit hregs
    simp only [List.map_cons] at hnd
    obtain ⟨hpNotRest, hndRest⟩ := not_mem_of_noDupNat_cons hnd
    cases hq : p.qty with
    | zero | one =>
      simp only [initImpFunEnvAux, hq] at hinit
      simpa [manyParamIds, manyParams, List.filter_cons, hq] using
        ih argVals b base st0 impEnv hndRest (by simpa [manyParamIds, manyParams, List.filter_cons, hq] using hle)
          hinit hregs
    | many =>
      cases argVals with
      | nil => simp [initImpFunEnvAux, hq] at hinit
      | cons v vs =>
        simp only [initImpFunEnvAux, hq] at hinit
        have hpres : ∀ (env0 : ImpEnv) (us : List UInt64),
            initImpFunEnvAux env0 rest us = some impEnv →
            ∀ id, id ∉ manyParamIds rest → impEnv id = env0 id := by
          clear ih hregs hle hpNotRest hndRest hnd hinit
          induction rest with
          | nil =>
            intro env0 us hinit0 id _
            cases us with
            | nil => simp [initImpFunEnvAux] at hinit0; subst hinit0; rfl
            | cons _ _ => simp [initImpFunEnvAux] at hinit0
          | cons q qs ihq =>
            intro env0 us hinit0 id hid
            cases hqq : q.qty with
            | zero | one =>
              simp only [initImpFunEnvAux, hqq] at hinit0
              exact ihq env0 us hinit0 id (by simpa [manyParamIds, manyParams, List.filter_cons, hqq] using hid)
            | many =>
              cases us with
              | nil => simp [initImpFunEnvAux, hqq] at hinit0
              | cons u us' =>
                simp only [initImpFunEnvAux, hqq] at hinit0
                simp only [manyParamIds, manyParams, List.filter_cons, hqq, beq_self_eq_true,
                  ↓reduceIte, List.map_cons, List.mem_cons, not_or] at hid
                rw [ihq (env0.set q.id u) us' hinit0 id hid.2, ImpEnv.set_ne _ _ _ _ hid.1]
        have hregs' : ∀ i (hi : i < vs.length), st0.getReg (UInt8.ofNat (base + 1 + i)) = vs[i] := by
          intro i hi
          have h := hregs (i + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using h
        have hsub := ih vs (b.set p.id v) (base + 1) st0 impEnv hndRest
          (by simp only [manyParamIds, manyParams, List.filter_cons, hq, beq_self_eq_true, ↓reduceIte,
                List.map_cons, List.length_cons, List.length_map] at hle ⊢; omega) hinit hregs'
        intro id r hlu
        simp only [manyParamIds, manyParams, List.filter_cons, hq, beq_self_eq_true, ↓reduceIte,
          List.map_cons, initParamRegMapAux, regMapLookup, List.find?] at hlu
        cases hidEq : (p.id == id) with
        | true =>
          have hidP : p.id = id := beq_iff_eq.mp hidEq
          subst hidP
          simp only [hidEq, Option.map_some, Option.some.injEq] at hlu
          subst hlu
          have hpNotManyRest : p.id ∉ manyParamIds rest := fun hm => by
            obtain ⟨q, hqM, _, hqid⟩ := mem_manyParamIds_iff.mp hm
            exact hpNotRest (List.mem_map.mpr ⟨q, hqM, hqid⟩)
          have hb : base < 10 := by
            simp only [manyParamIds, manyParams, List.filter_cons, hq, beq_self_eq_true, ↓reduceIte,
              List.map_cons, List.length_cons] at hle
            omega
          have hr0 : locVal st0 base = v := by
            rw [locVal_reg hb]
            have h0 := hregs 0 (by simp)
            simpa [locReg] using h0
          exact ⟨v, by rw [hpres (b.set p.id v) vs hinit p.id hpNotManyRest]; simp, hr0⟩
        | false =>
          simp only [hidEq] at hlu
          exact hsub id r hlu

private theorem mem_zip_var {id l : Nat} : ∀ {xs ls : List Nat}, (id, l) ∈ xs.zip ls →
    (l, LcnfArg.var id) ∈ ls.zip (xs.map .var)
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ls, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (mem_zip_var h)

/-- The code at entry brings every parameter to its location. -/
private theorem exec_placeParams {prog : VerifiedProgram} {pl : AllocPlan} {ids : List Nat}
    {m : RegMap} {code : List Insn} {impEnv : ImpEnv} (hids : ids.length ≤ 6)
    (h : placeParams pl ids = .ok (m, code)) :
    RegMapWf pl.frame m ∧ ∀ st : VmState, Ready pl.frame st →
      RegsAgree impEnv (initParamRegMapAux 1 ids) st → CodeAt prog st.pc code →
      ExecSteps prog code.length st (fun st' =>
        st'.pc = st.pc + slotsLen code ∧ (∃ D, Kept pl.frame D st st') ∧ RegsAgree impEnv m st') := by
  have hwf := initParamRegMapAux_wf pl.frame 1 ids (by omega)
  simp only [placeParams, bind, Except.bind] at h
  split at h
  · rename_i locs hal
    split at h
    · cases h
    · rename_i mv hmv
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨_, hspec, hnd⟩ := allocLocs_spec hal
      refine ⟨fun p hp => ?_, fun st hr hagree hcode => ?_⟩
      · rcases List.mem_append.mp hp with hp | hp
        · exact (hspec p.2 (List.of_mem_zip hp).2).1
        · exact hwf p (List.mem_filter.mp hp).1
      refine ExecSteps.weaken (exec_emitArgMoves (impEnv := impEnv) hwf hnd
        (fun l hl => (hspec l hl).1) hmv st hr hagree hcode) fun st' hP => ?_
      obtain ⟨hpc, hk, hv⟩ := hP
      refine ⟨hpc, ⟨_, hk⟩, fun id l hlu => ?_⟩
      rcases regMapLookup_append hlu with hz | ⟨_, hz⟩
      · have hz' := regMapLookup_mem hz
        have hid : id ∈ ids := (List.mem_filter.mp (List.of_mem_zip hz').1).1
        obtain ⟨l0, hl0⟩ := initParamRegMapAux_bound 1 ids id hid
        obtain ⟨v, hev, _⟩ := hagree id l0 hl0
        exact ⟨v, hev, hv l (.var id) (mem_zip_var hz') v hev⟩
      · have hz' := (regMapLookup_filter_key _ (fun k => !(ids.filter pl.spills.contains).contains k)
          id l hz).2
        obtain ⟨v, hev, hl⟩ := hagree id l hz'
        refine ⟨v, hev, (hk.locs l (regMapLookup_ok hwf hz') fun hm => (hspec l hm).2 ?_).trans hl⟩
        exact List.mem_map.mpr ⟨(id, l), regMapLookup_mem hz', rfl⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-! ### What the compiler returned -/

theorem compileWith_spec {pl : AllocPlan} {f : LcnfFun} {code : List Insn}
    (h : compileWith pl f = .ok code) :
    checkQttLinearFun f = true ∧ (manyParamIds f.params).length ≤ 6 ∧ slotsLen code ≤ 32767 ∧
    ∃ m entry body, placeParams pl (manyParamIds f.params) = .ok (m, entry) ∧
      compileCode pl m [] none (slotsLen entry) f.body = .ok body ∧ code = entry ++ body := by
  unfold compileWith at h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hck : checkQttLinearFun f with
  | false => rw [hck] at h; cases h
  | true =>
    rw [hck] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i hlen
      split at h
      · cases h
      · rename_i q hp
        obtain ⟨m, entry⟩ := q
        dsimp only at h
        split at h
        · cases h
        · rename_i body hb
          split at h
          · cases h
          · rename_i hsz
            cases h
            exact ⟨rfl, by omega, by omega, m, entry, body, hp, hb, rfl⟩

theorem compileAlloc_spec {f : LcnfFun} {pl : AllocPlan} {code : List Insn}
    (h : compileAlloc f = .ok (pl, code)) : compileWith pl f = .ok code ∧ pl.frame ≤ 512 := by
  unfold compileAlloc at h
  dsimp only at h
  split at h
  · rename_i hc; cases h; exact ⟨hc, Nat.zero_le _⟩
  · split at h
    · cases h
    · rename_i hc
      split at h
      · rename_i hc'; cases h; exact ⟨hc', Nat.min_le_left ..⟩
      · cases h; exact ⟨hc, Nat.le_refl _⟩
  · cases h

/-- A compiled program comes from a plan whose frame has `frameWords f` words. -/
theorem compileLcnfToSbpf_spec {f : LcnfFun} {prog : VerifiedProgram}
    (h : compileLcnfToSbpf f = .ok prog) :
    ∃ (pl : AllocPlan) (code : List Insn), pl.frame = frameWords f ∧ pl.frame ≤ 512 ∧
      compileWith pl f = .ok code ∧ prog = buildVerifiedProgram code := by
  unfold compileLcnfToSbpf at h
  cases hc : compileAlloc f with
  | error _ => rw [hc] at h; cases h
  | ok r =>
    obtain ⟨pl, code⟩ := r
    rw [hc] at h
    cases h
    obtain ⟨h1, h2⟩ := compileAlloc_spec hc
    exact ⟨pl, code, by simp [frameWords, hc], h2, h1, rfl⟩

/-- A function that compiles with every variable in a register keeps nothing in the frame. -/
theorem frameWords_eq_zero {f : LcnfFun}
    (h : (compileWith { frame := 0, affine := affinity [] (eraseZeroQtyFun f).body ∅ } f).isOk = true) :
    frameWords f = 0 := by
  unfold frameWords compileAlloc
  dsimp only
  cases hc : compileWith { frame := 0, affine := affinity [] (eraseZeroQtyFun f).body ∅ } f with
  | ok _ => rfl
  | error _ => simp [hc, Except.isOk, Except.toBool] at h

/-! ### The theorems -/

/-- **The compiler theorem.** If `compileLcnfToSbpf f = .ok sbpfProg` and
    `evalLcnfFunWithGhost fuel f argVals mem0 zeroEnv` ends in `res` (`.ok`, `.abort` or
    `.trap`), there is a step count `steps ≤ (fuel + 1) * sbpfProg.numSlots` such that from every
    state at the entry with no call frames, at least 11 registers, the arguments in `r1, r2, ...`,
    at least `steps` compute units and memory `mem0` outside the `frameWords f` words the program
    keeps in its stack frame, `runFuel` with at least `steps` fuel halts with `outcomeExitCode res` in a
    state `OutcomeMatch` relates to `res`.

    When `frameWords f = 0` the memory is `mem0` itself, `FrameReady` holds of every state and
    `AccessOk` of every outcome. Otherwise the evaluation has a shorter stack than the machine, and
    a run that ends in an access fault of the source is excluded: the source may have reached for
    the private words. -/
theorem compileLcnfToSbpf_sound_outcome
    (f : LcnfFun) (sbpfProg : VerifiedProgram)
    (hcomp : compileLcnfToSbpf f = .ok sbpfProg)
    (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem)
    (zeroEnv : Nat → Option LcnfVal) (res : LcnfOutcome)
    (heval : evalLcnfFunWithGhost fuel f argVals mem0 zeroEnv = res)
    (hno : res ≠ .outOfFuel) (hnt : res ≠ .typeError) (hav : AccessOk (frameWords f) res) :
    ∃ steps : Nat, steps ≤ (fuel + 1) * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (st0 : VmState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ st0.cu.toInt →
      st0.pc = sbpfProg.entryPc →
      st0.frames = #[] →
      11 ≤ st0.regs.size →
      FrameReady (frameWords f) st0 →
      frameMask (frameWords f) st0.mem = mem0 →
      (∀ i (hi : i < argVals.length), st0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      ∃ st' : VmState,
        Sbpf.runFuel sbpfProg defaultSyscallHandler sbpfFuel st0 = .halt (outcomeExitCode res) st' ∧
        OutcomeMatch (frameWords f) res (outcomeExitCode res) st' := by
  obtain ⟨pl, code, hfr, h512, hwith, rfl⟩ := compileLcnfToSbpf_spec hcomp
  obtain ⟨hck, hids, _, m, entry, body, hplace, hbody, rfl⟩ := compileWith_spec hwith
  rw [← hfr] at hav ⊢
  rw [checkLinearToken_fun_sound f hck fuel argVals mem0 zeroEnv] at heval
  unfold evalLcnfImpFun initImpFunEnv at heval
  cases hinit : initImpFunEnvAux ImpEnv.empty f.params argVals with
  | none => simp [hinit] at heval; exact absurd heval.symm hnt
  | some impEnv =>
    simp only [hinit] at heval
    unfold checkQttLinearFun at hck
    cases hnd : noDupNat (f.params.map (·.id)) with
    | false => simp [hnd] at hck
    | true =>
      simp only [hnd, ↓reduceIte] at hck
      cases huniq : uniqueOneParamId? f.params with
      | none => simp [huniq] at hck
      | some tokId =>
        simp only [huniq] at hck
        obtain ⟨hcE, hcB⟩ := CodeAt.split_append (CodeAt.of_build (entry ++ body))
        rw [Nat.zero_add] at hcB
        obtain ⟨hwf, hrunE⟩ := exec_placeParams (prog := buildVerifiedProgram (entry ++ body))
          (impEnv := impEnv) hids hplace
        obtain ⟨s, hs, hRun⟩ := compileCode_sound (buildVerifiedProgram (entry ++ body)) pl
          fuel (manyParamIds f.params) tokId [] impEnv [] mem0 m [] (slotsLen entry) f.body body res
          none hck hwf .nil hbody hcB heval hno hnt hav (FallOk.none_ _ _)
        have hlen := CodeAt.length_le hcE
        refine ⟨entry.length + s, by rw [Nat.succ_mul]; omega,
          fun sbpfFuel st0 hfuel hcu hpc hfrm hsz hready hmem hargs => ?_⟩
        have hpc0 : st0.pc = 0 := hpc
        have hr0 : Ready pl.frame st0 := ⟨hsz, hready.imp id fun h => ⟨h512, h.1⟩, hready.imp id And.right⟩
        have hagree0 := initImpFunEnvAux_agree_params f.params argVals ImpEnv.empty 1 st0 impEnv
          hnd (by omega) hinit hargs
        refine ExecSteps.then_halt (hrunE st0 hr0 hagree0 (hpc0 ▸ hcE))
          (fun st1 hP1 hsz1 hfr1 => ?_) sbpfFuel hfuel hcu
        obtain ⟨hpc1, ⟨D, hk1⟩, hagree1⟩ := hP1
        exact hRun st1 (by rw [hpc1, hpc0, Nat.zero_add])
          ⟨hfr1.trans hfrm, hk1.ready hsz1 hr0, hk1.mask.trans hmem⟩ hagree1 trivial

#trjitt_verify_axioms Trjitt.Lcnf.compileLcnfToSbpf_sound_outcome

/-- `compileLcnfToSbpf_sound_outcome` for a source run that returns `retVal` with memory
    `mem'`: the compiled run exits `.ok` with `r0 = retVal` and memory `mem'` (outside the words the
    program keeps in the frame, as in the hypothesis). -/
theorem compileLcnfToSbpf_sound
    (f : LcnfFun) (sbpfProg : VerifiedProgram)
    (hcomp : compileLcnfToSbpf f = .ok sbpfProg)
    (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem)
    (retVal : UInt64) (mem' : GuestMem)
    (heval : evalLcnfFun fuel f argVals mem0 = .ok retVal mem') :
    ∃ steps : Nat, steps ≤ (fuel + 1) * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (st0 : VmState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ st0.cu.toInt →
      st0.pc = sbpfProg.entryPc →
      st0.frames = #[] →
      11 ≤ st0.regs.size →
      FrameReady (frameWords f) st0 →
      frameMask (frameWords f) st0.mem = mem0 →
      (∀ i (hi : i < argVals.length), st0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      ∃ st' : VmState,
        Sbpf.runFuel sbpfProg defaultSyscallHandler sbpfFuel st0 = .halt .ok st' ∧
        st'.getReg 0 = retVal ∧
        frameMask (frameWords f) st'.mem = mem' := by
  obtain ⟨steps, hstepsLe, hRun⟩ := compileLcnfToSbpf_sound_outcome f sbpfProg hcomp fuel argVals mem0
    (fun _ => some .erased) (.ok retVal mem') heval nofun nofun nofun
  refine ⟨steps, hstepsLe, fun sbpfFuel st0 hf hcu hpc hfr hsz hready hmem hargs => ?_⟩
  obtain ⟨st', hhalt, _, hr0, hm'⟩ := hRun sbpfFuel st0 hf hcu hpc hfr hsz hready hmem hargs
  exact ⟨st', hhalt, hr0, hm'⟩

#trjitt_verify_axioms Trjitt.Lcnf.compileLcnfToSbpf_sound

/-- On a source abort the compiled run exits `.ok` with `r0 = errCode`.
    Its memory agrees with `mem'` after `frameMask`. With zero frame words
    this is full equality. With `k > 0` reserved words the comparison keeps
    only the first `4096 - 8 * k` stack bytes and all non-stack regions. -/
theorem compileLcnfToSbpf_abort_sound
    (f : LcnfFun) (sbpfProg : VerifiedProgram)
    (hcomp : compileLcnfToSbpf f = .ok sbpfProg)
    (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem)
    (errCode : UInt64) (mem' : GuestMem)
    (heval : evalLcnfFun fuel f argVals mem0 = .abort errCode mem') :
    ∃ steps : Nat, steps ≤ (fuel + 1) * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (st0 : VmState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ st0.cu.toInt →
      st0.pc = sbpfProg.entryPc →
      st0.frames = #[] →
      11 ≤ st0.regs.size →
      FrameReady (frameWords f) st0 →
      frameMask (frameWords f) st0.mem = mem0 →
      (∀ i (hi : i < argVals.length), st0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      ∃ st' : VmState,
        Sbpf.runFuel sbpfProg defaultSyscallHandler sbpfFuel st0 = .halt .ok st' ∧
        st'.getReg 0 = errCode ∧
        frameMask (frameWords f) st'.mem = mem' := by
  obtain ⟨steps, hstepsLe, hRun⟩ := compileLcnfToSbpf_sound_outcome f sbpfProg hcomp fuel argVals mem0
    (fun _ => some .erased) (.abort errCode mem') heval nofun nofun nofun
  refine ⟨steps, hstepsLe, fun sbpfFuel st0 hf hcu hpc hfr hsz hready hmem hargs => ?_⟩
  obtain ⟨st', hhalt, _, hr0, hm'⟩ := hRun sbpfFuel st0 hf hcu hpc hfr hsz hready hmem hargs
  exact ⟨st', hhalt, hr0, hm'⟩

#trjitt_verify_axioms Trjitt.Lcnf.compileLcnfToSbpf_abort_sound

/-- `compileLcnfToSbpf_sound_outcome` for a source run that traps with `tc`: the compiled run
    halts with `tc`. -/
theorem compileLcnfToSbpf_trap_sound
    (f : LcnfFun) (sbpfProg : VerifiedProgram)
    (hcomp : compileLcnfToSbpf f = .ok sbpfProg)
    (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem)
    (tc : ExitCode)
    (heval : evalLcnfFun fuel f argVals mem0 = .trap tc)
    (hav : AccessOk (frameWords f) (.trap tc)) :
    ∃ steps : Nat, steps ≤ (fuel + 1) * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (st0 : VmState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ st0.cu.toInt →
      st0.pc = sbpfProg.entryPc →
      st0.frames = #[] →
      11 ≤ st0.regs.size →
      FrameReady (frameWords f) st0 →
      frameMask (frameWords f) st0.mem = mem0 →
      (∀ i (hi : i < argVals.length), st0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      ∃ st' : VmState,
        Sbpf.runFuel sbpfProg defaultSyscallHandler sbpfFuel st0 = .halt tc st' := by
  obtain ⟨steps, hstepsLe, hRun⟩ := compileLcnfToSbpf_sound_outcome f sbpfProg hcomp fuel argVals mem0
    (fun _ => some .erased) (.trap tc) heval nofun nofun hav
  refine ⟨steps, hstepsLe, fun sbpfFuel st0 hf hcu hpc hfr hsz hready hmem hargs => ?_⟩
  obtain ⟨st', hhalt, _⟩ := hRun sbpfFuel st0 hf hcu hpc hfr hsz hready hmem hargs
  exact ⟨st', hhalt⟩

#trjitt_verify_axioms Trjitt.Lcnf.compileLcnfToSbpf_trap_sound


end Trjitt.Lcnf
