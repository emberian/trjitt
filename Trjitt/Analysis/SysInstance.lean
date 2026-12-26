import Trjitt.Analysis.NonInterference

/-!
# The reference handler meets the analysis's host-call contract

`solanaBuiltin_sysContract`: for every verified program, the handler the repository defines,
`Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler (SyscallCfg.ofProgram prog)`, satisfies
`SysContract prog`. So the hypothesis `SysContract prog sys` of `analyze_run`,
`unread_input_invariant` and the account-level corollaries is inhabited.

`analyze_run_builtin` and `unread_input_invariant_builtin` are the two soundness theorems for
that handler, with no hypothesis on it left.

`Sbpf.defaultSyscallHandler` (every call aborts) does not meet the `memOps` clause: it does
not perform the memory calls (`default_not_sysContract`). A summary without host-call nodes
needs no contract at all (`pure_no_syscall_run`).

`MemCallExample` runs the analysis on a program that copies unknown input bytes with
`sol_memcpy_`, compares them with `sol_memcmp_` and branches on the result.
-/

namespace Trjitt.Analysis

open Trjitt.Sbpf Trjitt.Ir.SlotSpec Trjitt.SvmSyscalls

/-! ## UTF-8 validation reads only its slice -/

theorem utf8Go_congr (a b : ByteArray) : ∀ (rem idx : Nat),
    (∀ k, k < rem → a.get! (idx + k) = b.get! (idx + k)) →
    isValidUtf8Slice.go a rem idx = isValidUtf8Slice.go b rem idx := by
  intro rem
  induction rem using Nat.strongRecOn with
  | _ rem ih =>
    intro idx h
    cases rem with
    | zero => rw [isValidUtf8Slice.go.eq_def, isValidUtf8Slice.go.eq_def]
    | succ r =>
      have h0 : a.get! idx = b.get! idx := by
        have := h 0 (by omega); rwa [Nat.add_zero] at this
      have step : ∀ (r' j : Nat), r' + j = r + 1 → 0 < j →
          isValidUtf8Slice.go a r' (idx + j) = isValidUtf8Slice.go b r' (idx + j) := by
        intro r' j hrj hj
        exact ih r' (by omega) (idx + j) (fun k hk' => by
          have := h (j + k) (by omega)
          rwa [← Nat.add_assoc] at this)
      rw [isValidUtf8Slice.go.eq_def a (r + 1) idx, isValidUtf8Slice.go.eq_def b (r + 1) idx]
      dsimp only
      simp only [h0, step r 1 rfl (by omega)]
      rcases r with _ | _ | _ | r3
      · rfl
      · simp only [h 1 (by omega), step 0 2 rfl (by omega)] <;> rfl
      · simp only [h 1 (by omega), h 2 (by omega), step 1 2 rfl (by omega),
          step 0 3 rfl (by omega)] <;> rfl
      · simp only [h 1 (by omega), h 2 (by omega), h 3 (by omega),
          step (r3 + 2) 2 (by omega) (by omega), step (r3 + 1) 3 (by omega) (by omega),
          step r3 4 (by omega) (by omega)] <;> rfl

/-! ## The modeled calls of the reference handler, one hash at a time -/

theorem sysKind_cases {h : UInt32} {k : SysKind} (hk : sysKind h = some k) :
    (k = .abort ∧ h = SYS_ABORT) ∨ (k = .panic ∧ h = SYS_SOL_PANIC) ∨
    (k = .logMsg ∧ h = SYS_SOL_LOG) ∨
    (k = .logFixed ∧ (h = SYS_SOL_LOG_64 ∨ h = SYS_SOL_LOG_COMPUTE_UNITS)) ∨
    (k = .logPubkey ∧ h = SYS_SOL_LOG_PUBKEY) ∨ k.isMem = true := by
  unfold sysKind at hk
  repeat' (split at hk)
  all_goals first
    | (cases hk; done)
    | (injection hk with hk; subst hk; simp_all [SysKind.isMem])

theorem builtin_abort (c : SyscallCfg) (st : VmState) :
    solanaBuiltinSyscallHandler c SYS_ABORT st = .halt .syscallAbort st := by
  have a1 : (SYS_ABORT == SYS_ABORT) = true := by decide
  unfold solanaBuiltinSyscallHandler
  simp only [a1, ↓reduceIte]

theorem builtin_panic (c : SyscallCfg) (st : VmState) :
    solanaBuiltinSyscallHandler c SYS_SOL_PANIC st =
      match consumeCu st (st.getReg 2) with
      | none => .halt .outOfCompute { st with cu := -1 }
      | some st1 =>
        match resolveReadSlice c.vm st1.mem (st.getReg 1) (st.getReg 2) with
        | none => .halt .accessViolation st1
        | some _ => .halt .syscallAbort st1 := by
  have a1 : (SYS_SOL_PANIC == SYS_ABORT) = false := by decide
  have a2 : (SYS_SOL_PANIC == SYS_SOL_PANIC) = true := by decide
  unfold solanaBuiltinSyscallHandler
  simp only [a1, a2, Bool.false_eq_true, ↓reduceIte]
  try rfl

theorem builtin_log (c : SyscallCfg) (st : VmState) :
    solanaBuiltinSyscallHandler c SYS_SOL_LOG st =
      match consumeCu st (if st.getReg 2 ≥ 100 then st.getReg 2 else 100) with
      | none => .halt .outOfCompute { st with cu := -1 }
      | some st1 =>
        match resolveReadSlice c.vm st1.mem (st.getReg 1) (st.getReg 2) with
        | none => .halt .accessViolation st1
        | some (buf, off) =>
          if !isValidUtf8Slice buf off (st.getReg 2).toNat then .halt .syscallAbort st1
          else .cont (st1.setReg 0 0) := by
  have a1 : (SYS_SOL_LOG == SYS_ABORT) = false := by decide
  have a2 : (SYS_SOL_LOG == SYS_SOL_PANIC) = false := by decide
  have a3 : (SYS_SOL_LOG == SYS_SOL_LOG) = true := by decide
  unfold solanaBuiltinSyscallHandler
  simp only [a1, a2, a3, Bool.false_eq_true, ↓reduceIte]
  try rfl

theorem builtin_logFixed (c : SyscallCfg) (h : UInt32)
    (hh : h = SYS_SOL_LOG_64 ∨ h = SYS_SOL_LOG_COMPUTE_UNITS) (st : VmState) :
    solanaBuiltinSyscallHandler c h st =
      match consumeCu st 100 with
      | none => .halt .outOfCompute { st with cu := -1 }
      | some st1 => .cont (st1.setReg 0 0) := by
  rcases hh with rfl | rfl
  · have a1 : (SYS_SOL_LOG_64 == SYS_ABORT) = false := by decide
    have a2 : (SYS_SOL_LOG_64 == SYS_SOL_PANIC) = false := by decide
    have a3 : (SYS_SOL_LOG_64 == SYS_SOL_LOG) = false := by decide
    have a4 : (SYS_SOL_LOG_64 == SYS_SOL_LOG_64 || SYS_SOL_LOG_64 == SYS_SOL_LOG_COMPUTE_UNITS) =
        true := by decide
    unfold solanaBuiltinSyscallHandler
    simp only [a1, a2, a3, a4, Bool.false_eq_true, ↓reduceIte]
    try rfl
  · have a1 : (SYS_SOL_LOG_COMPUTE_UNITS == SYS_ABORT) = false := by decide
    have a2 : (SYS_SOL_LOG_COMPUTE_UNITS == SYS_SOL_PANIC) = false := by decide
    have a3 : (SYS_SOL_LOG_COMPUTE_UNITS == SYS_SOL_LOG) = false := by decide
    have a4 : (SYS_SOL_LOG_COMPUTE_UNITS == SYS_SOL_LOG_64 ||
        SYS_SOL_LOG_COMPUTE_UNITS == SYS_SOL_LOG_COMPUTE_UNITS) = true := by decide
    unfold solanaBuiltinSyscallHandler
    simp only [a1, a2, a3, a4, Bool.false_eq_true, ↓reduceIte]
    try rfl

theorem builtin_logPubkey (c : SyscallCfg) (st : VmState) :
    solanaBuiltinSyscallHandler c SYS_SOL_LOG_PUBKEY st =
      match consumeCu st 100 with
      | none => .halt .outOfCompute { st with cu := -1 }
      | some st1 =>
        match resolveReadSlice c.vm st1.mem (st.getReg 1) 32 with
        | none => .halt .accessViolation st1
        | some _ => .cont (st1.setReg 0 0) := by
  have a1 : (SYS_SOL_LOG_PUBKEY == SYS_ABORT) = false := by decide
  have a2 : (SYS_SOL_LOG_PUBKEY == SYS_SOL_PANIC) = false := by decide
  have a3 : (SYS_SOL_LOG_PUBKEY == SYS_SOL_LOG) = false := by decide
  have a4 : (SYS_SOL_LOG_PUBKEY == SYS_SOL_LOG_64 ||
      SYS_SOL_LOG_PUBKEY == SYS_SOL_LOG_COMPUTE_UNITS) = false := by decide
  have a5 : (SYS_SOL_LOG_PUBKEY == SYS_SOL_MEMCPY) = false := by decide
  have a6 : (SYS_SOL_LOG_PUBKEY == SYS_SOL_MEMMOVE) = false := by decide
  have a7 : (SYS_SOL_LOG_PUBKEY == SYS_SOL_MEMSET) = false := by decide
  have a8 : (SYS_SOL_LOG_PUBKEY == SYS_SOL_MEMCMP) = false := by decide
  have a9 : (SYS_SOL_LOG_PUBKEY == SYS_SOL_LOG_PUBKEY) = true := by decide
  unfold solanaBuiltinSyscallHandler handleMainnetSyscall
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, Bool.false_eq_true, ↓reduceIte]
  try rfl

theorem sysKind_isMem' {h : UInt32} {k : SysKind} (hk : sysKind h = some k)
    (hm : k.isMem = true) : isMemHash h = true := by
  unfold sysKind at hk
  unfold isMemHash
  repeat' (split at hk)
  all_goals first
    | (cases hk; done)
    | (injection hk with hk; subst hk; first | (cases hm; done) | simp_all)

/-! ## The clauses -/

theorem builtin_halt_ne_ok (c : SyscallCfg) (h : UInt32) (k : SysKind) (st st' : VmState)
    (e : ExitCode) (hk : sysKind h = some k)
    (hs : solanaBuiltinSyscallHandler c h st = .halt e st') : e ≠ .ok := by
  rcases sysKind_cases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, hh⟩ | ⟨_, rfl⟩ | hm
  · rw [builtin_abort] at hs
    cases hs; intro hc; cases hc
  · rw [builtin_panic] at hs
    repeat' (split at hs)
    all_goals (cases hs; try (intro hc; cases hc))
  · rw [builtin_log] at hs
    repeat' (split at hs)
    all_goals (cases hs; try (intro hc; cases hc))
  · rw [builtin_logFixed c h hh] at hs
    repeat' (split at hs)
    all_goals (cases hs; try (intro hc; cases hc))
  · rw [builtin_logPubkey] at hs
    repeat' (split at hs)
    all_goals (cases hs; try (intro hc; cases hc))
  · rw [builtin_mem_eq c h (sysKind_isMem' hk hm)] at hs
    exact memCall_halt_ne_ok hs

private theorem ret_of_consume (st st1 st' : VmState) (cost : UInt64)
    (hc : consumeCu st cost = some st1) (he : st' = st1.setReg 0 0) (n : Nat)
    (hn : cost.toNat ≤ n) :
    st' = { st with regs := st.regs.set! 0 0, cu := st'.cu } ∧
      st.cu.toInt - n ≤ st'.cu.toInt ∧ st'.cu.toInt ≤ st.cu.toInt := by
  obtain ⟨h1, _, h3⟩ := Decompile.Contract.consume_some hc
  subst he
  have hcu : (st1.setReg 0 0).cu = st1.cu := rfl
  refine ⟨?_, by rw [hcu, h3]; omega, by rw [hcu, h3]; omega⟩
  calc st1.setReg 0 0 = ({ st with cu := st1.cu } : VmState).setReg 0 0 := by rw [← h1]
    _ = _ := rfl

theorem builtin_returns (c : SyscallCfg) (h : UInt32) (k : SysKind) (st st' : VmState)
    (hk : sysKind h = some k) (hm : k.isMem = false)
    (hs : solanaBuiltinSyscallHandler c h st = .cont st') :
    st' = { st with regs := st.regs.set! 0 0, cu := st'.cu } ∧
      st.cu.toInt - sysCost k st ≤ st'.cu.toInt ∧ st'.cu.toInt ≤ st.cu.toInt := by
  rcases sysKind_cases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hh⟩ | ⟨rfl, rfl⟩ | hm'
  · rw [builtin_abort] at hs; cases hs
  · rw [builtin_panic] at hs
    repeat' (split at hs)
    all_goals cases hs
  · rw [builtin_log] at hs
    split at hs
    · cases hs
    · rename_i st1 hc
      split at hs
      · cases hs
      · split at hs
        · cases hs
        · injection hs with hs
          refine ret_of_consume st st1 st' _ hc hs.symm _ ?_
          show (if st.getReg 2 ≥ 100 then st.getReg 2 else 100).toNat ≤ max (st.getReg 2).toNat 100
          split
          · exact Nat.le_max_left _ _
          · exact Nat.le_max_right _ _
  · rw [builtin_logFixed c h hh] at hs
    split at hs
    · cases hs
    · rename_i st1 hc
      injection hs with hs
      exact ret_of_consume st st1 st' _ hc hs.symm 100 (Nat.le_refl _)
  · rw [builtin_logPubkey] at hs
    split at hs
    · cases hs
    · rename_i st1 hc
      split at hs
      · cases hs
      · injection hs with hs
        exact ret_of_consume st st1 st' _ hc hs.symm 100 (Nat.le_refl _)
  · rw [hm] at hm'; cases hm'

/-- The reference handler's `abort`, `sol_panic_` and logging calls do not look at input bytes
    outside the slice at `r1` they read. -/
theorem builtin_oblivious (c : SyscallCfg) (h : UInt32) (k : SysKind) (st : VmState)
    (d : ByteArray) (hk : sysKind h = some k) (hm : k.isMem = false)
    (hsz : d.size = st.mem.input.data.size)
    (hrd : k.reads = true → ∀ o n,
      inputReadAt c.vm st.mem (st.getReg 1) (sysReadLen k st) = some (o, n) →
      ∀ j, j < n → d.get! (o + j) = st.mem.input.data.get! (o + j)) :
    solanaBuiltinSyscallHandler c h (withInput st d) =
      mapVm (fun x => withInput x d) (solanaBuiltinSyscallHandler c h st) := by
  have hmemW : ∀ x : VmState, (withInput x d).mem = setInput x.mem d := fun _ => rfl
  have hregW : ∀ (x : VmState) (r : Reg), (withInput x d).getReg r = x.getReg r := fun _ _ => rfl
  rcases sysKind_cases hk with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hh⟩ | ⟨rfl, rfl⟩ | hm'
  · rw [builtin_abort, builtin_abort]; rfl
  · have R := resolveRead_setInput c.vm st.mem d hsz (st.getReg 1) (st.getReg 2) (hrd rfl)
    rw [builtin_panic, builtin_panic, consumeCu_withInput]
    simp only [hregW]
    cases hc : consumeCu st (st.getReg 2) with
    | none => rfl
    | some st1 =>
      have hmem : st1.mem = st.mem := by
        have := congrArg VmState.mem (Decompile.Contract.consume_some hc).1
        exact this
      simp only [Option.map_some, hmemW, hmem]
      rcases R with ⟨ha, hb⟩ | ⟨b, b', o, ha, hb, _, _⟩
      · rw [ha, hb]; rfl
      · rw [ha, hb]; rfl
  · have R := resolveRead_setInput c.vm st.mem d hsz (st.getReg 1) (st.getReg 2) (hrd rfl)
    rw [builtin_log, builtin_log, consumeCu_withInput]
    simp only [hregW]
    cases hc : consumeCu st (if st.getReg 2 ≥ 100 then st.getReg 2 else 100) with
    | none => rfl
    | some st1 =>
      have hmem : st1.mem = st.mem := by
        have := congrArg VmState.mem (Decompile.Contract.consume_some hc).1
        exact this
      simp only [Option.map_some, hmemW, hmem]
      rcases R with ⟨ha, hb⟩ | ⟨b, b', o, ha, hb, _, hg⟩
      · rw [ha, hb]; rfl
      · rw [ha, hb]
        have hu : isValidUtf8Slice b' o (st.getReg 2).toNat =
            isValidUtf8Slice b o (st.getReg 2).toNat :=
          utf8Go_congr b' b (st.getReg 2).toNat o hg
        simp only [hu]
        cases isValidUtf8Slice b o (st.getReg 2).toNat <;> rfl
  · rw [builtin_logFixed c h hh, builtin_logFixed c h hh, consumeCu_withInput]
    cases consumeCu st 100 <;> rfl
  · have R := resolveRead_setInput c.vm st.mem d hsz (st.getReg 1) 32 (hrd rfl)
    rw [builtin_logPubkey, builtin_logPubkey, consumeCu_withInput]
    simp only [hregW]
    cases hc : consumeCu st 100 with
    | none => rfl
    | some st1 =>
      have hmem : st1.mem = st.mem := by
        have := congrArg VmState.mem (Decompile.Contract.consume_some hc).1
        exact this
      simp only [Option.map_some, hmemW, hmem]
      rcases R with ⟨ha, hb⟩ | ⟨b, b', o, ha, hb, _, _⟩
      · rw [ha, hb]; rfl
      · rw [ha, hb]; rfl
  · rw [hm] at hm'; cases hm'

/-- **The reference handler meets the contract.** -/
theorem solanaBuiltin_sysContract (prog : VerifiedProgram) :
    SysContract prog (solanaBuiltinSyscallHandler (SyscallCfg.ofProgram prog)) where
  halts := by
    intro h k st hk hh
    rcases sysKind_cases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | hm
    · exact ⟨_, _, builtin_abort _ st⟩
    · rw [builtin_panic]
      cases consumeCu st (st.getReg 2) with
      | none => exact ⟨_, _, rfl⟩
      | some st1 =>
        dsimp only
        cases resolveReadSlice (SyscallCfg.ofProgram prog).vm st1.mem (st.getReg 1)
          (st.getReg 2) <;> exact ⟨_, _, rfl⟩
    · cases hh
    · cases hh
    · cases hh
    · cases k <;> first | (cases hm; done) | (cases hh; done)
  noOkHalt := fun h k st c st' hk hs => builtin_halt_ne_ok _ h k st st' c hk hs
  returns := fun h k st st' hk hm hs => builtin_returns _ h k st st' hk hm hs
  oblivious := fun h k st d hk hm hsz hrd => builtin_oblivious _ h k st d hk hm hsz hrd
  memOps := fun _ _ _ _ _ => rfl

/-- `Sbpf.defaultSyscallHandler` aborts every call, the memory calls included, so it does not
    meet the contract's `memOps` clause: the reference `sol_memset_` never stops a program with
    `ExitCode.syscallAbort`. -/
theorem default_not_sysContract (prog : VerifiedProgram) :
    ¬ SysContract prog defaultSyscallHandler := by
  intro hc
  have hk : sysKind SYS_SOL_MEMSET = some .memset := by
    have a1 : (SYS_SOL_MEMSET == SYS_ABORT) = false := by decide
    have a2 : (SYS_SOL_MEMSET == SYS_SOL_PANIC) = false := by decide
    have a3 : (SYS_SOL_MEMSET == SYS_SOL_LOG) = false := by decide
    have a4 : (SYS_SOL_MEMSET == SYS_SOL_LOG_64 || SYS_SOL_MEMSET == SYS_SOL_LOG_COMPUTE_UNITS) =
        false := by decide
    have a5 : (SYS_SOL_MEMSET == SYS_SOL_LOG_PUBKEY) = false := by decide
    have a6 : (SYS_SOL_MEMSET == SYS_SOL_MEMCPY) = false := by decide
    have a7 : (SYS_SOL_MEMSET == SYS_SOL_MEMMOVE) = false := by decide
    have a8 : (SYS_SOL_MEMSET == SYS_SOL_MEMSET) = true := by decide
    unfold sysKind
    simp only [a1, a2, a3, a4, a5, a6, a7, a8, Bool.false_eq_true, ↓reduceIte]
  have h := hc.memOps SYS_SOL_MEMSET .memset default hk rfl
  rw [builtin_mem_eq _ _ (sysKind_isMem' hk rfl)] at h
  have hd : defaultSyscallHandler SYS_SOL_MEMSET default = .halt .syscallAbort default := rfl
  rw [hd] at h
  have hset : (SYS_SOL_MEMSET == SYS_SOL_MEMSET) = true := by decide
  unfold memCall memEffect at h
  simp only [hset, ↓reduceIte] at h
  cases hcc : consumeCu (default : VmState) (memOpCuCost ((default : VmState).getReg 3)) with
  | none => rw [hcc] at h; cases h
  | some st1 =>
    rw [hcc] at h
    dsimp only at h
    cases hf : fillGuestSlice (SyscallCfg.ofProgram prog).vm st1.mem
        ((default : VmState).getReg 1) ((default : VmState).getReg 3)
        ((default : VmState).getReg 2).toUInt8 with
    | none => rw [hf] at h; cases h
    | some m' => rw [hf] at h; cases h

/-- `analyze_run` for the reference handler. -/
theorem analyze_run_builtin (prog : VerifiedProgram) (sh : EntryShape)
    (budget fuel : Nat) (res : Summary) (h : analyze prog sh budget fuel = .ok res)
    (s : VmState) (hs : sh.Holds s) (hcu : (res.maxCu : Int) ≤ s.cu.toInt)
    (n : Nat) (hn : res.maxCu ≤ n) :
    ∃ c s', runFuel prog (solanaBuiltinSyscallHandler (SyscallCfg.ofProgram prog)) n s =
        .halt c s' ∧
      (c = .ok ∨ isSyscallAt prog s'.pc = true) ∧
      (c = .ok →
        s'.cu.toInt ≤ s.cu.toInt - 1 ∧
        s'.mem.input.data.size = s.mem.input.data.size ∧
        ∀ i, res.writes.get! i = 0 → s'.mem.input.data.get! i = s.mem.input.data.get! i) :=
  analyze_run prog _ (solanaBuiltin_sysContract prog) sh budget fuel res h s hs hcu n hn

/-- `unread_input_invariant` for the reference handler. -/
theorem unread_input_invariant_builtin (prog : VerifiedProgram) (sh : EntryShape)
    (budget fuel : Nat) (res : Summary) (h : analyze prog sh budget fuel = .ok res)
    (s : VmState) (hs : sh.Holds s) (hcu : (res.maxCu : Int) ≤ s.cu.toInt)
    (d : ByteArray) (hsz : d.size = s.mem.input.data.size)
    (hag : ∀ i, res.reads.get! i ≠ 0 → d.get! i = s.mem.input.data.get! i)
    (n : Nat) (hn : res.maxCu ≤ n) :
    ∃ c s' d',
      runFuel prog (solanaBuiltinSyscallHandler (SyscallCfg.ofProgram prog)) n s = .halt c s' ∧
      runFuel prog (solanaBuiltinSyscallHandler (SyscallCfg.ofProgram prog)) n (withInput s d) =
        .halt c (withInput s' d') ∧
      (c = .ok →
        d'.size = s'.mem.input.data.size ∧
        (∀ i, res.reads.get! i ≠ 0 → d'.get! i = s'.mem.input.data.get! i) ∧
        (∀ i, d'.get! i = s'.mem.input.data.get! i ∨
          (d'.get! i = d.get! i ∧ s'.mem.input.data.get! i = s.mem.input.data.get! i))) :=
  unread_input_invariant prog _ (solanaBuiltin_sysContract prog) sh budget fuel res h s hs hcu d
    hsz hag n hn

/-! ## A program with memory calls -/

namespace MemCallExample

/-- `sol_memcpy_(input + 16, input, 8)`, then `sol_memcmp_(input + 16, input + 24, 4, stack)`,
    then a branch on the comparison result. -/
def prog : VerifiedProgram :=
  { version := .v0, entryPc := 0, numSlots := 18,
    insns := #[some (.lddw 1 0x400000010), none, some (.lddw 2 0x400000000), none,
      some (.alu64Imm .mov 3 8), some (.callSyscall SYS_SOL_MEMCPY),
      some (.lddw 1 0x400000010), none, some (.lddw 2 0x400000018), none,
      some (.alu64Imm .mov 3 4), some (.lddw 4 0x200000000), none,
      some (.callSyscall SYS_SOL_MEMCMP), some (.ldx .b4 0 4 0), some (.jcc64Imm .eq 0 1 0),
      some .exit, some .exit],
    isLeader := #[], blocks := #[], pcToBlock := #[] }

/-- 32 input bytes of which the first 8 are unknown; a 16-byte stack and heap. -/
def shape : EntryShape :=
  { tmpl := { regs := Array.replicate 11 0, pc := 0, cu := 0, frames := #[],
              mem := { rodata := { vaddr := 0x100000000, data := ByteArray.empty, writable := false }
                       stack := { vaddr := 0x200000000, data := zeroByteArray 16, writable := true }
                       heap := { vaddr := 0x300000000, data := zeroByteArray 16, writable := true }
                       input := { vaddr := 0x400000000, data := zeroByteArray 32,
                                  writable := true } } }
    marks := { regs := zeroByteArray 16, stack := zeroByteArray 16, heap := zeroByteArray 16,
               input := ⟨#[1,1,1,1,1,1,1,1, 0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,
                          0,0,0,0,0,0,0,0]⟩ } }

/-- The summary expected for `prog` from `shape`: 9 instructions and two memory calls of 10
    units each on the longest path; reads of the copied source `[0, 8)` and of both compared
    ranges `[16, 20)`, `[24, 28)`; a write of the copy destination `[16, 24)`; one fork on the
    marked comparison result. -/
def expected (r : Except Refusal Summary) : Bool :=
  match r with
  | .ok s =>
    s.maxCu == 32 && s.hostCalls == 2 && s.forks == 1 && s.exits == 2 &&
    s.reads.data.toList ==
      [1,1,1,1,1,1,1,1, 0,0,0,0,0,0,0,0, 1,1,1,1,0,0,0,0, 1,1,1,1,0,0,0,0] &&
    s.writes.data.toList ==
      [0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0, 1,1,1,1,1,1,1,1, 0,0,0,0,0,0,0,0]
  | .error _ => false

set_option maxRecDepth 100000 in
theorem analyze_expected : expected (analyze prog shape 100 100) = true := by
  decide +kernel

/-- The template itself satisfies the shape, with any number of compute units. -/
theorem shape_holds (cu : Int64) : shape.Holds { shape.tmpl with cu := cu } where
  pc := rfl
  frames := ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  regs := ⟨rfl, by decide, Nat.le_trans (by decide : 11 ≤ 16) (Nat.le_of_eq rfl), fun _ _ => rfl⟩
  mem :=
    ⟨⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩, ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩,
     ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩, rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  extT := rfl

/-- Under the reference handler, `prog` started from the template with at least 32 compute
    units halts within 32 steps, with `ExitCode.ok` or inside one of its memory calls. -/
theorem run_halts (cu : Int64) (hcu : 32 ≤ cu.toInt) (n : Nat) (hn : 32 ≤ n) :
    ∃ c s', runFuel prog (solanaBuiltinSyscallHandler (SyscallCfg.ofProgram prog)) n
        { shape.tmpl with cu := cu } = .halt c s' ∧
      (c = .ok ∨ isSyscallAt prog s'.pc = true) := by
  have he := analyze_expected
  cases h : analyze prog shape 100 100 with
  | error e => rw [h] at he; cases he
  | ok res =>
    rw [h] at he
    simp only [expected, Bool.and_eq_true, beq_iff_eq] at he
    have hmax : res.maxCu = 32 := he.1.1.1.1.1
    obtain ⟨c, s', hr, hend, _⟩ := analyze_run_builtin prog shape 100 100 res h
      { shape.tmpl with cu := cu } (shape_holds cu) (by rw [hmax]; exact hcu) n
      (by rw [hmax]; exact hn)
    exact ⟨c, s', hr, hend⟩

end MemCallExample

/-! ## Two paths of different cost that merge -/

namespace JoinExample

/-- Branch on an unknown input byte; one arm sets `r2 := 5` on the way to the common `exit`. -/
def prog : VerifiedProgram :=
  { version := .v0, entryPc := 0, numSlots := 6,
    insns := #[some (.lddw 1 0x400000000), none, some (.ldx .b1 3 1 0), some (.jcc64Imm .eq 3 1 0),
      some (.alu64Imm .mov 2 5), some .exit],
    isLeader := #[], blocks := #[], pcToBlock := #[] }

/-- The arms (4 and 5 instructions) meet at the `exit`: one merge, one exit, and the bound is that
    of the longer arm. -/
theorem merges :
    (match explore prog { soft := 4, hard := 32, late := 0 } 100 100 MemCallExample.shape.init 0
        (Summary.empty 32) with
      | .ok s => s.maxCu == 5 && s.forks == 1 && s.joins == 1 && s.exits == 1
      | .error _ => false) = true := by
  decide +kernel

end JoinExample

/-! ## Why the contract states reads through `inputReadAt` -/

private def isCont : StepOutcome → Bool
  | .cont _ => true
  | .halt _ _ => false

private def gapCfg : AgaveConfig := { enableStackFrameGaps := true, stackFrameSize := 4 }

/-- A state whose stack (with frame gaps) and input region overlap; `r1 = 4`, `r2 = 1`. -/
private def gapState (b : UInt8) : VmState :=
  { regs := #[0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0], pc := 0, cu := 1000, frames := #[],
    mem := { rodata := { vaddr := 0x100000000, data := ByteArray.empty, writable := false }
             stack := { vaddr := 0, data := zeroByteArray 8, writable := true }
             heap := { vaddr := 0x300000000, data := ByteArray.empty, writable := true }
             input := { vaddr := 0, data := ⟨#[0x41, 0x41, 0x41, 0x41, b, 0x41, 0x41, 0x41]⟩,
                        writable := true } } }

/-- The instruction-load dispatch `SlotSpec.locate` is not where a syscall reads: here
    `sol_log_` reads input byte 4 (it returns for `0x41` and aborts for `0xFF`), `locate`
    places the one-byte slice nowhere (a stack-gap fault), and `inputReadAt` reports the read.
    A contract clause "the outcome depends only on the input bytes `locate` gives" is false for
    the reference handler on such a state. -/
theorem locate_misses_syscall_read :
    locate gapCfg (gapState 0x41).mem ((gapState 0x41).getReg 2) ((gapState 0x41).getReg 1) =
      none ∧
    inputReadAt gapCfg (gapState 0x41).mem ((gapState 0x41).getReg 1)
      ((gapState 0x41).getReg 2) = some (4, 1) ∧
    gapState 0xFF =
      withInput (gapState 0x41) ⟨#[0x41, 0x41, 0x41, 0x41, 0xFF, 0x41, 0x41, 0x41]⟩ ∧
    isCont (solanaBuiltinSyscallHandler { vm := gapCfg } SYS_SOL_LOG (gapState 0x41)) = true ∧
    isCont (solanaBuiltinSyscallHandler { vm := gapCfg } SYS_SOL_LOG (gapState 0xFF)) = false :=
  ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

#trjitt_verify_axioms solanaBuiltin_sysContract
#trjitt_verify_axioms default_not_sysContract
#trjitt_verify_axioms analyze_run_builtin
#trjitt_verify_axioms unread_input_invariant_builtin
#trjitt_verify_axioms MemCallExample.analyze_expected
#trjitt_verify_axioms MemCallExample.run_halts
#trjitt_verify_axioms JoinExample.merges
#trjitt_verify_axioms locate_misses_syscall_read

end Trjitt.Analysis
