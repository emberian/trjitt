import Trjitt.Analysis.NonInterference

/-!
# Account-level contract summary (`Trjitt.Analysis.ContractSummary`)

The analysis answers in bytes of the input region. This file restates its guarantees per
serialized account, for the fields a scheduler locks:

* `never_writes_preserves_account`: an account whose owner, lamports, data-length and data
  bytes are outside the write footprint has the same owner, lamports, data length and data
  when the program halts, so a write lock on it can be treated as a read lock.
* `unobserved_u64_invariant` and its instances `unobserved_lamports_invariant`,
  `unobserved_spl_amount_invariant`: an 8-byte field outside the read footprint can be replaced
  by any value without changing the registers, return value, compute units or exit of the run,
  nor any other input byte the run leaves behind.
* `write_span_bounds_account`: the data bytes of an account outside a checked interval are
  unchanged.
* `hoisted_precond_no_fault`: with the compute bound available the run halts with `ExitCode.ok`
  or inside a modeled host call.

All are consequences of `analyze_run` and `unread_input_invariant`. The syscall handler is
assumed to meet `SysContract`, which constrains only `abort`, `sol_panic_`, the logging calls
and the memory calls (`sol_memcpy_`, `sol_memmove_`, `sol_memset_`, `sol_memcmp_`, on which it
must be the reference handler); a path that reaches any other syscall is refused by the
analysis. `Trjitt.Analysis.solanaBuiltin_sysContract` (`SysInstance.lean`) proves the contract
for `solanaBuiltinSyscallHandler (SyscallCfg.ofProgram prog)`. The footprints include the input
ranges the memory calls read and write.
-/

namespace Trjitt.Analysis

open Trjitt.Sbpf Trjitt.Ir.SlotSpec

/-- `n` markers starting at `lo` are all clear. -/
def rangeClear (b : ByteArray) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => if b.get! (lo + n) != 0 then false else rangeClear b lo n

theorem rangeClear_spec (b : ByteArray) (lo : Nat) :
    ∀ n, rangeClear b lo n = true → ∀ k, k < n → b.get! (lo + k) = 0 := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro h k hk
    simp only [rangeClear] at h
    split at h
    · cases h
    · rename_i hz
      by_cases hkn : k = n
      · subst hkn; simpa using hz
      · exact ih h k (by omega)

/-- Where one non-duplicate serialized account lives in the input region: its record starts at
    `hdr` (marker, flags, 32-byte key at `+8`, 32-byte owner at `+40`, lamports at `+72`, data
    length at `+80`, `dataLen` data bytes at `+88`). -/
structure AcctSlot where
  hdr     : Nat
  dataLen : Nat
  deriving Inhabited, Repr

/-- No explored path writes the owner, lamports, data length or data of the account. -/
def neverWrites (res : Summary) (a : AcctSlot) : Bool :=
  rangeClear res.writes (a.hdr + 40) (48 + a.dataLen)

/-- No explored path reads the 8 bytes at input offset `o`. -/
def unread8 (res : Summary) (o : Nat) : Bool := rangeClear res.reads o 8

/-- No explored path reads the lamports of the account. -/
def unobservedLamports (res : Summary) (a : AcctSlot) : Bool := unread8 res (a.hdr + 72)

/-- No explored path reads data bytes `[64, 72)` of the account (the SPL Token `amount`). -/
def unobservedSplAmount (res : Summary) (a : AcctSlot) : Bool :=
  decide (72 ≤ a.dataLen) && unread8 res (a.hdr + 88 + 64)

/-- No explored path writes data bytes of the account outside `[lo, hi)`. -/
def writeSpanOk (res : Summary) (a : AcctSlot) (lo hi : Nat) : Bool :=
  rangeClear res.writes (a.hdr + 88) (min lo a.dataLen) &&
  rangeClear res.writes (a.hdr + 88 + hi) (a.dataLen - hi)

theorem readU64LE_congr (a b : ByteArray) (o : Nat)
    (h : ∀ k, k < 8 → a.get! (o + k) = b.get! (o + k)) : readU64LE a o = readU64LE b o :=
  readRegionBytes_congr ⟨0, a, true⟩ ⟨0, b, true⟩ .b8 o h

/-- **(A) Hoisted entry precondition: no fault, bounded compute.** With `res.maxCu` compute
    units the run halts with `ExitCode.ok` or inside a modeled host call; its own instructions
    never fault and never run out of compute units. -/
theorem hoisted_precond_no_fault (prog : VerifiedProgram) (sys : SyscallHandler)
    (hsys : SysContract prog sys) (sh : EntryShape) (budget fuel : Nat) (res : Summary)
    (h : analyze prog sh budget fuel = .ok res) (s : VmState) (hs : sh.Holds s)
    (hcu : (res.maxCu : Int) ≤ s.cu.toInt) (n : Nat) (hn : res.maxCu ≤ n) :
    ∃ c s', runFuel prog sys n s = .halt c s' ∧
      (c = .ok ∨ isSyscallAt prog s'.pc = true) ∧
      (c = .ok → s'.cu.toInt ≤ s.cu.toInt - 1) := by
  obtain ⟨c, s', hr, hend, hok⟩ :=
    analyze_run prog sys hsys sh budget fuel res h s hs hcu n hn
  exact ⟨c, s', hr, hend, fun hc => (hok hc).1⟩

/-- **(B) A never-written account is unchanged.** -/
theorem never_writes_preserves_account (prog : VerifiedProgram) (sys : SyscallHandler)
    (hsys : SysContract prog sys) (sh : EntryShape) (budget fuel : Nat) (res : Summary)
    (h : analyze prog sh budget fuel = .ok res) (s : VmState) (hs : sh.Holds s)
    (hcu : (res.maxCu : Int) ≤ s.cu.toInt) (a : AcctSlot)
    (hnw : neverWrites res a = true) (n : Nat) (hn : res.maxCu ≤ n) :
    ∃ c s', runFuel prog sys n s = .halt c s' ∧
      (c = .ok ∨ isSyscallAt prog s'.pc = true) ∧
      (c = .ok →
        (∀ k, k < 32 → s'.mem.input.data.get! (a.hdr + 40 + k) =
          s.mem.input.data.get! (a.hdr + 40 + k)) ∧
        readU64LE s'.mem.input.data (a.hdr + 72) = readU64LE s.mem.input.data (a.hdr + 72) ∧
        readU64LE s'.mem.input.data (a.hdr + 80) = readU64LE s.mem.input.data (a.hdr + 80) ∧
        ∀ k, k < a.dataLen → s'.mem.input.data.get! (a.hdr + 88 + k) =
          s.mem.input.data.get! (a.hdr + 88 + k)) := by
  obtain ⟨c, s', hr, hend, hok⟩ :=
    analyze_run prog sys hsys sh budget fuel res h s hs hcu n hn
  refine ⟨c, s', hr, hend, fun hc => ?_⟩
  obtain ⟨_, _, hbytes⟩ := hok hc
  have hclear := rangeClear_spec res.writes (a.hdr + 40) _ hnw
  have hb : ∀ j, j < 48 + a.dataLen → s'.mem.input.data.get! (a.hdr + 40 + j) =
      s.mem.input.data.get! (a.hdr + 40 + j) := fun j hj => hbytes _ (hclear j hj)
  refine ⟨fun k hk => hb k (by omega), ?_, ?_, ?_⟩
  · refine readU64LE_congr _ _ _ fun k hk => ?_
    have := hb (32 + k) (by omega)
    have e : a.hdr + 40 + (32 + k) = a.hdr + 72 + k := by omega
    rw [e] at this
    exact this
  · refine readU64LE_congr _ _ _ fun k hk => ?_
    have := hb (40 + k) (by omega)
    have e : a.hdr + 40 + (40 + k) = a.hdr + 80 + k := by omega
    rw [e] at this
    exact this
  · intro k hk
    have := hb (48 + k) (by omega)
    have e : a.hdr + 40 + (48 + k) = a.hdr + 88 + k := by omega
    rw [e] at this
    exact this

/-- **(D) Bounded write footprint.** Data bytes of the account outside `[lo, hi)` are
    unchanged. -/
theorem write_span_bounds_account (prog : VerifiedProgram) (sys : SyscallHandler)
    (hsys : SysContract prog sys) (sh : EntryShape) (budget fuel : Nat) (res : Summary)
    (h : analyze prog sh budget fuel = .ok res) (s : VmState) (hs : sh.Holds s)
    (hcu : (res.maxCu : Int) ≤ s.cu.toInt) (a : AcctSlot) (lo hi : Nat)
    (hspan : writeSpanOk res a lo hi = true) (n : Nat) (hn : res.maxCu ≤ n) :
    ∃ c s', runFuel prog sys n s = .halt c s' ∧
      (c = .ok ∨ isSyscallAt prog s'.pc = true) ∧
      (c = .ok → ∀ k, k < a.dataLen → (k < lo ∨ hi ≤ k) →
        s'.mem.input.data.get! (a.hdr + 88 + k) = s.mem.input.data.get! (a.hdr + 88 + k)) := by
  obtain ⟨c, s', hr, hend, hok⟩ :=
    analyze_run prog sys hsys sh budget fuel res h s hs hcu n hn
  refine ⟨c, s', hr, hend, fun hc => ?_⟩
  obtain ⟨_, _, hbytes⟩ := hok hc
  simp only [writeSpanOk, Bool.and_eq_true] at hspan
  have h1 := rangeClear_spec res.writes (a.hdr + 88) _ hspan.1
  have h2 := rangeClear_spec res.writes (a.hdr + 88 + hi) _ hspan.2
  intro k hk hout
  refine hbytes _ ?_
  rcases hout with hlt | hge
  · exact h1 k (by omega)
  · have := h2 (k - hi) (by omega)
    have e : a.hdr + 88 + hi + (k - hi) = a.hdr + 88 + k := by omega
    rw [e] at this
    exact this

/-- **(C) An unread 8-byte input field does not influence the run.** Replacing the 8 bytes at
    input offset `o` by `v` leaves the run's exit code, registers (so its return value), compute
    units, pc, call stack, stack and heap unchanged (`withInput s' d'` differs from `s'` only in
    input bytes). On `ExitCode.ok`, at every input byte the two final images agree or both hold
    their entry value. -/
theorem unobserved_u64_invariant (prog : VerifiedProgram) (sys : SyscallHandler)
    (hsys : SysContract prog sys) (sh : EntryShape) (budget fuel : Nat) (res : Summary)
    (h : analyze prog sh budget fuel = .ok res) (s : VmState) (hs : sh.Holds s)
    (hcu : (res.maxCu : Int) ≤ s.cu.toInt) (o : Nat) (hun : unread8 res o = true)
    (v : UInt64) (n : Nat) (hn : res.maxCu ≤ n) :
    ∃ c s' d', runFuel prog sys n s = .halt c s' ∧
      runFuel prog sys n (withInput s (writeBytesLE s.mem.input.data o .b8 v)) =
        .halt c (withInput s' d') ∧
      (c = .ok →
        d'.size = s'.mem.input.data.size ∧
        (∀ i, res.reads.get! i ≠ 0 → d'.get! i = s'.mem.input.data.get! i) ∧
        (∀ i, d'.get! i = s'.mem.input.data.get! i ∨
          (d'.get! i = (writeBytesLE s.mem.input.data o .b8 v).get! i ∧
            s'.mem.input.data.get! i = s.mem.input.data.get! i))) := by
  have hclear := rangeClear_spec res.reads o 8 hun
  refine unread_input_invariant prog sys hsys sh budget fuel res h s hs hcu
    (writeBytesLE s.mem.input.data o .b8 v) (writeBytesLE_size _ _ _ _) ?_ n hn
  intro i hi
  by_cases hin : o ≤ i ∧ i < o + 8
  · have := hclear (i - o) (by omega)
    have e : o + (i - o) = i := by omega
    rw [e] at this
    exact absurd this hi
  · exact writeBytesLE_get!_out _ o .b8 v i (by simp only [bytes_toNat_b8]; omega)

/-- **(C) Unobserved lamports.** -/
theorem unobserved_lamports_invariant (prog : VerifiedProgram) (sys : SyscallHandler)
    (hsys : SysContract prog sys) (sh : EntryShape) (budget fuel : Nat) (res : Summary)
    (h : analyze prog sh budget fuel = .ok res) (s : VmState) (hs : sh.Holds s)
    (hcu : (res.maxCu : Int) ≤ s.cu.toInt) (a : AcctSlot)
    (hun : unobservedLamports res a = true) (lamports : UInt64) (n : Nat)
    (hn : res.maxCu ≤ n) :
    ∃ c s' d', runFuel prog sys n s = .halt c s' ∧
      runFuel prog sys n (withInput s (writeBytesLE s.mem.input.data (a.hdr + 72) .b8 lamports)) =
        .halt c (withInput s' d') ∧
      (c = .ok →
        d'.size = s'.mem.input.data.size ∧
        (∀ i, res.reads.get! i ≠ 0 → d'.get! i = s'.mem.input.data.get! i) ∧
        (∀ i, d'.get! i = s'.mem.input.data.get! i ∨
          (d'.get! i = (writeBytesLE s.mem.input.data (a.hdr + 72) .b8 lamports).get! i ∧
            s'.mem.input.data.get! i = s.mem.input.data.get! i))) :=
  unobserved_u64_invariant prog sys hsys sh budget fuel res h s hs hcu (a.hdr + 72) hun lamports
    n hn

/-- **(C) Unobserved SPL Token amount** (data bytes `[64, 72)`). -/
theorem unobserved_spl_amount_invariant (prog : VerifiedProgram) (sys : SyscallHandler)
    (hsys : SysContract prog sys) (sh : EntryShape) (budget fuel : Nat) (res : Summary)
    (h : analyze prog sh budget fuel = .ok res) (s : VmState) (hs : sh.Holds s)
    (hcu : (res.maxCu : Int) ≤ s.cu.toInt) (a : AcctSlot)
    (hun : unobservedSplAmount res a = true) (amount : UInt64) (n : Nat)
    (hn : res.maxCu ≤ n) :
    ∃ c s' d', runFuel prog sys n s = .halt c s' ∧
      runFuel prog sys n
          (withInput s (writeBytesLE s.mem.input.data (a.hdr + 88 + 64) .b8 amount)) =
        .halt c (withInput s' d') ∧
      (c = .ok →
        d'.size = s'.mem.input.data.size ∧
        (∀ i, res.reads.get! i ≠ 0 → d'.get! i = s'.mem.input.data.get! i) ∧
        (∀ i, d'.get! i = s'.mem.input.data.get! i ∨
          (d'.get! i = (writeBytesLE s.mem.input.data (a.hdr + 88 + 64) .b8 amount).get! i ∧
            s'.mem.input.data.get! i = s.mem.input.data.get! i))) := by
  simp only [unobservedSplAmount, Bool.and_eq_true] at hun
  exact unobserved_u64_invariant prog sys hsys sh budget fuel res h s hs hcu (a.hdr + 88 + 64)
    hun.2 amount n hn

#trjitt_verify_axioms hoisted_precond_no_fault
#trjitt_verify_axioms never_writes_preserves_account
#trjitt_verify_axioms write_span_bounds_account
#trjitt_verify_axioms unobserved_u64_invariant
#trjitt_verify_axioms unobserved_lamports_invariant
#trjitt_verify_axioms unobserved_spl_amount_invariant

end Trjitt.Analysis
