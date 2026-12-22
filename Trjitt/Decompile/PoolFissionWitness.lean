import Trjitt.Decompile.PoolFissionSlice
import Trjitt.Decompile.PoolFissionGpu

/-!
# A swap program under the slicer: one digest, a replay, and a dropped guard

A nineteen-instruction constant-product swap on two reserve words, as sBPF. The slicer runs
it with the two reserve words symbolic and the amount, the minimum output and the user's
balance concrete.

* `swap_digest`: extraction succeeds. Of the path's seventeen instructions, the digest keeps
  two guards (the divisor is not zero; the output is not below the minimum) and three
  stores (both reserves and the user's balance).
* `swap_replay`: at other reserves that satisfy the guards, the machine's final input image
  is the digest's, computed here without running the machine.
* `guard_needed`: drop the slippage guard and take reserves on the other side of it. The
  remaining guard holds, the digest says the swap went through, and the machine exits with
  the slippage code and leaves the pool as it was.
* `swap_digest_is_exactIn`: the digest reduces as `Gpu.exactInKernel` does.
* `Stale.hot_check_needed`: on a two-transaction semantics, the three-phase executor without
  its check of the hot buffer returns a different bank than sequential execution.
-/

namespace Trjitt.Decompile.PoolFission.Witness
open Sbpf SvmSyscalls
open Trjitt.Decompile.PoolFission.Slice
open Trjitt.Analysis (withInput)

/-- Input: reserve `x` at 0 and reserve `y` at 8 (the pool), the amount in at 16, the minimum
out at 24, the user's balance at 32. `r1` holds the input address. -/
def swapInsns : Array (Option Insn) := #[
  some (.ldx .b8 2 1 0),        -- 0: r2 = x
  some (.ldx .b8 3 1 8),        -- 1: r3 = y
  some (.ldx .b8 4 1 16),       -- 2: r4 = amount in
  some (.ldx .b8 5 1 24),       -- 3: r5 = minimum out
  some (.alu64Reg .add 2 4),    -- 4: x' = x + a
  some (.alu64Reg .mov 6 3),    -- 5
  some (.alu64Reg .mul 6 4),    -- 6: y * a
  some (.alu64Reg .div 6 2),    -- 7: q = y * a / x'
  some (.jcc64Reg .lt 6 5 8),   -- 8: q < minimum: go to 17
  some (.alu64Reg .sub 3 6),    -- 9: y' = y - q
  some (.stx .b8 1 2 0),        -- 10: x := x'
  some (.stx .b8 1 3 8),        -- 11: y := y'
  some (.ldx .b8 7 1 32),       -- 12: r7 = balance
  some (.alu64Reg .add 7 6),    -- 13: balance + q
  some (.stx .b8 1 7 32),       -- 14
  some (.alu64Imm .mov 0 0),    -- 15: r0 = 0
  some .exit,                   -- 16
  some (.alu64Imm .mov 0 1),    -- 17: r0 = 1, slippage
  some .exit ]                  -- 18

def swapProg : VerifiedProgram :=
  { version := .v0, entryPc := 0, numSlots := 19, insns := swapInsns, isLeader := #[],
    blocks := #[], pcToBlock := #[] }

/-- Five little-endian words, each below `2 ^ 16`. -/
def words (x y a m b : UInt8 × UInt8) : ByteArray :=
  ⟨#[x.1, x.2, 0, 0, 0, 0, 0, 0, y.1, y.2, 0, 0, 0, 0, 0, 0, a.1, a.2, 0, 0, 0, 0, 0, 0,
     m.1, m.2, 0, 0, 0, 0, 0, 0, b.1, b.2, 0, 0, 0, 0, 0, 0]⟩

/-- Reserves `(1000, 1000)`, amount 10, minimum 5, balance 7. -/
def inpA : ByteArray := words (0xE8, 0x03) (0xE8, 0x03) (10, 0) (5, 0) (7, 0)
/-- Reserves `(2000, 3000)`. -/
def inpB : ByteArray := words (0xD0, 0x07) (0xB8, 0x0B) (10, 0) (5, 0) (7, 0)
/-- Reserves `(1000, 100)`: the output is 0, below the minimum. -/
def inpC : ByteArray := words (0xE8, 0x03) (100, 0) (10, 0) (5, 0) (7, 0)
/-- After the swap at `inpB`: reserves `(2010, 2986)`, balance 21. -/
def outB : ByteArray := words (0xDA, 0x07) (0xAA, 0x0B) (10, 0) (5, 0) (21, 0)

/-- The entry state on the input image `inp`. -/
def entryOf (inp : ByteArray) : VmState :=
  { regs := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000], pc := 0, cu := 1000,
    frames := #[],
    mem := { rodata := ⟨0x100000000, ByteArray.empty, false⟩,
             stack := ⟨0x200000000, ByteArray.empty, true⟩,
             heap := ⟨0x300000000, ByteArray.empty, true⟩,
             input := ⟨0x400000000, inp, true⟩ } }

theorem entryOf_entry (inp : ByteArray) : Entry (entryOf inp) where
  nregs := rfl
  frames := rfl
  stackW := rfl
  heapW := rfl
  inputW := rfl
  stack0 := fun j => Ir.SlotSpec.get!_oob _ _ (by simp [entryOf])
  heap0 := fun j => Ir.SlotSpec.get!_oob _ _ (by simp [entryOf])
  ext := rfl

/-- The pool: the two reserve words. -/
def lens (j : Nat) : Bool := decide (j < 16)

/-- A handler is asked nothing when the path may cross no syscall. -/
theorem sysOkOn_nil (cfg : AgaveConfig) (sv : SysvarTable) (sys : SyscallHandler) :
    Sym.SysOkOn [] cfg sv 1 {} sys := by
  constructor <;> intros <;> simp_all

/-- The digest of the path `inpA` takes. -/
def digestA : ResidualDigest :=
  match extractDigest lens swapProg (entryOf inpA) [] 32 with
  | .ok d => d
  | .error _ => ⟨.v0, 0, [], [], [], .k 0, 0, 0⟩

/-- The digest of the path `inpC` takes. -/
def digestC : ResidualDigest :=
  match extractDigest lens swapProg (entryOf inpC) [] 32 with
  | .ok d => d
  | .error _ => ⟨.v0, 0, [], [], [], .k 0, 0, 0⟩

theorem extractA : extractDigest lens swapProg (entryOf inpA) [] 32 = .ok digestA := by
  unfold digestA
  have h : (extractDigest lens swapProg (entryOf inpA) [] 32).toBool = true := by decide +kernel
  cases hx : extractDigest lens swapProg (entryOf inpA) [] 32 with
  | ok d => rfl
  | error e => rw [hx] at h; cases h

theorem extractC : extractDigest lens swapProg (entryOf inpC) [] 32 = .ok digestC := by
  unfold digestC
  have h : (extractDigest lens swapProg (entryOf inpC) [] 32).toBool = true := by decide +kernel
  cases hx : extractDigest lens swapProg (entryOf inpC) [] 32 with
  | ok d => rfl
  | error e => rw [hx] at h; cases h

/-- The new `x` reserve, as the digest holds it: the reserve word plus the amount. -/
def xNew : Sym.E := .alu false false .add (.rd .b8 0) (.k 10)

/-- The quote, as the digest holds it: `y * 10 / (x + 10)`. -/
def quote : Sym.E := .alu false false .div (.alu false false .mul (.rd .b8 8) (.k 10)) xNew

/-- The new `y` reserve: the reserve word less the quote. -/
def yNew : Sym.E := .alu false false .sub (.rd .b8 8) quote

/-- The user's new balance: 7 plus the quote. -/
def balNew : Sym.E := .alu false false .add (.k 7) quote

/-- **What the digest is.** The path charges 17 compute units and exits with 0. Its guards,
newest first: the quote is not below the minimum 5 (the branch at slot 8 was not taken), and
the divisor is not zero. Its stores, newest first: the user's balance, `y`, `x`. Everything
else of the path was executed at extraction. -/
theorem swap_digest :
    digestA.guards = [.jcc false .lt quote (.k 5) false, .jcc false .ne xNew (.k 0) true] ∧
    digestA.used = 17 ∧ digestA.r0 = .k 0 ∧
    digestA.writes = [(32, .b8, balNew), (8, .b8, yNew), (0, .b8, xNew)] ∧
    digestA.ver = .v0 := by
  decide +kernel

theorem off_lens {inp : ByteArray} (hsz : inp.size = 40)
    (h : ∀ j, j < 40 → lens j = false → inp.get! j = inpA.get! j) :
    ∀ j, lens j = false → inp.get! j = inpA.get! j := by
  intro j hj
  by_cases hlt : j < 40
  · exact h j hlt hj
  · rw [Ir.SlotSpec.get!_oob _ _ (by rw [hsz]; exact hlt), Ir.SlotSpec.get!_oob _ _ hlt]

/-- **The digest replays other reserves.** With any syscall handler, the machine started on
reserves `(2000, 3000)` halts with `ExitCode.ok`, 983 compute units left, `r0 = 0` and the
input image `outB`: reserves `(2010, 2986)` and the user's balance raised by the quote 14.
The proof evaluates the digest extracted at reserves `(1000, 1000)` and never steps the
machine. -/
theorem swap_replay (sys : SyscallHandler) :
    ∃ s', (∀ n, 32 ≤ n → runFuel swapProg sys n (entryOf inpB) = .halt .ok s') ∧
      s'.cu.toInt = 983 ∧ s'.getReg 0 = 0 ∧ s'.mem.input.data = outB := by
  obtain ⟨s', hrun, hcu, hr0, himg⟩ := digest_replay_sound lens swapProg sys (entryOf inpA) [] 32
    digestA (sv := []) (entryOf_entry inpA) (sysOkOn_nil _ _ sys) extractA inpB (by decide)
    (off_lens (by decide) (by decide +kernel)) (by decide +kernel)
  refine ⟨s', hrun, ?_, ?_, ?_⟩
  · rw [hcu]
    have : digestA.used = 17 := swap_digest.2.1
    rw [this]
    decide
  · rw [hr0]
    decide +kernel
  · rw [himg]
    decide +kernel

/-- **The extracted digest is the exact-in kernel.** For any input image whose pool words
`x` and `y` keep `x + 10` and `y * 10` within `u64`, the digest extracted from the swap
program's bytecode reduces as `Gpu.exactInKernel` does on the reserves `(x, y)` with amount
10 and minimum 5: the same guard, the same new reserves, the same payout. The kernel the
parallel-reciprocal law is proved for is, on this program, what the bytecode computes. -/
theorem swap_digest_is_exactIn (inp : ByteArray)
    (hx : (readInput inp .b8 0).toNat + 10 < 2 ^ 64)
    (hy : (readInput inp .b8 8).toNat * 10 < 2 ^ 64) :
    Gpu.exactInKernel.reduce ⟨(readInput inp .b8 0).toNat, (readInput inp .b8 8).toNat⟩ ⟨10, 10, 5⟩ =
      if digestA.guardsHold inp = true then
        .fast ⟨(xNew.eval (digestA.env inp)).toNat, (yNew.eval (digestA.env inp)).toNat⟩
          (.paid (quote.eval (digestA.env inp)).toNat 0)
      else .abort .slippage := by
  obtain ⟨hguards, _, _, _, hver⟩ := swap_digest
  generalize hxv : readInput inp .b8 0 = x at hx
  generalize hyv : readInput inp .b8 8 = y at hy
  have hρ : digestA.env inp = { ver := .v0, input := inp } := by
    simp only [ResidualDigest.env, hver]
  -- The expressions' values.
  have ex : xNew.eval { ver := .v0, input := inp } = x + 10 := by
    simp only [xNew, Sym.E.eval, Sym.evalAlu, evalAlu64, hxv]
    rfl
  have hx10 : (x + 10).toNat = x.toNat + 10 := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt hx
  have hy10 : (y * 10).toNat = y.toNat * 10 := by
    rw [UInt64.toNat_mul]
    exact Nat.mod_eq_of_lt hy
  have hne : (x + 10 == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg UInt64.toNat h
    rw [hx10] at this
    simp at this
  have eq : quote.eval { ver := .v0, input := inp } = y * 10 / (x + 10) := by
    simp only [quote, Sym.E.eval, Sym.evalAlu, evalAlu64, ex, hyv]
    simp [hne]
  have hq : (y * 10 / (x + 10)).toNat = y.toNat * 10 / (x.toNat + 10) := by
    rw [UInt64.toNat_div, hx10, hy10]
  have hqle : y.toNat * 10 / (x.toNat + 10) ≤ y.toNat :=
    Nat.div_le_of_le_mul (by
      rw [Nat.add_mul]
      have := Nat.zero_le (x.toNat * y.toNat)
      omega)
  have ey : yNew.eval { ver := .v0, input := inp } = y - y * 10 / (x + 10) := by
    simp only [yNew, Sym.E.eval, Sym.evalAlu, evalAlu64, eq, hyv]
    rfl
  have hyn : (y - y * 10 / (x + 10)).toNat = y.toNat - y.toNat * 10 / (x.toNat + 10) := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hq]; exact hqle), hq]
  -- The guards.
  have hg : digestA.guardsHold inp = !decide (y.toNat * 10 / (x.toNat + 10) < 5) := by
    simp only [ResidualDigest.guardsHold, hguards, hρ, List.all_cons, List.all_nil, condCheck,
      Sym.evalJcc, evalJcc64, eq, ex, Sym.E.eval, Bool.and_true]
    have h2 : (x + 10 != 0) = true := by simp [bne, hne]
    rw [h2]
    have h1 : decide (y * 10 / (x + 10) < 5) = decide (y.toNat * 10 / (x.toNat + 10) < 5) := by
      apply decide_eq_decide.mpr
      rw [UInt64.lt_iff_toNat_lt, hq]
      exact Iff.rfl
    simp only [Bool.false_eq_true, ↓reduceIte, h1, beq_true, Bool.and_true]
    cases decide (y.toNat * 10 / (x.toNat + 10) < 5) <;> rfl
  rw [hg, hρ, ex, ey, eq, hx10, hyn, hq]
  simp only [Gpu.CpmmKernel.reduce, Gpu.exactInKernel, hx, ↓reduceIte]
  have hden : ¬ (x.toNat + 10 = 0) := by omega
  simp only [hden, ↓reduceIte]
  by_cases hlt : y.toNat * 10 / (x.toNat + 10) < 5
  · simp [hlt]
  · simp [hlt]

/-- **A guard cannot be dropped.** Take the digest of the path at reserves `(1000, 1000)`
without its slippage guard, and reserves `(1000, 100)`, which differ from the extraction's
in the pool only. The remaining guard holds there, and the digest's exit value is 0 with an
image that moves the pool. The machine exits with the slippage code 1 and leaves the input
as it was. -/
theorem guard_needed (sys : SyscallHandler) :
    inpC.size = inpA.size ∧ (∀ j, lens j = false → inpC.get! j = inpA.get! j) ∧
    ({ digestA with guards := digestA.guards.drop 1 } : ResidualDigest).guardsHold inpC = true ∧
    digestA.guardsHold inpC = false ∧
    ∃ s', (∀ n, 32 ≤ n →
        runFuel swapProg sys n (withInput (entryOf inpA) inpC) = .halt .ok s') ∧
      s'.getReg 0 = 1 ∧ digestA.r0.eval (digestA.env inpC) = 0 ∧
      s'.mem.input.data = inpC ∧ digestA.evalImage inpC ≠ inpC := by
  refine ⟨by decide, off_lens (by decide) (by decide +kernel), by decide +kernel,
    by decide +kernel, ?_⟩
  obtain ⟨s', hrun, _, hr0, himg⟩ := digest_replay_sound lens swapProg sys (entryOf inpC) [] 32
    digestC (sv := []) (entryOf_entry inpC) (sysOkOn_nil _ _ sys) extractC inpC rfl
    (fun _ _ => rfl) (by decide +kernel)
  refine ⟨s', hrun, ?_, by decide +kernel, ?_, by decide +kernel⟩
  · rw [hr0]
    decide +kernel
  · rw [himg]
    decide +kernel

/-! ## The hot-buffer check cannot be dropped

A closure digest takes everything of the hot accounts outside the lens as fixed. Two
transactions on one account: the first changes a field outside the lens and has no digest,
the second credits the lens field by an amount that depends on that field. With the
executor's check of the hot buffer replaced by `true`, the second transaction's digest is
replayed against the field's batch-start value. -/

namespace Stale
open Trjitt.Decompile.FastLane

/-- The hot account. -/
def hotKey : Pubkey := ⟨#[1]⟩

/-- `false` flips the account's `executable` flag; `true` credits its lamports by 1 when
the flag is set and by 2 otherwise. -/
def toyStep (b : BankState) (t : Bool) : BankState × Unit :=
  if t then
    (b.put hotKey { b hotKey with
      lamports := (b hotKey).lamports + (if (b hotKey).executable then 1 else 2) }, ())
  else (b.put hotKey { b hotKey with executable := !(b hotKey).executable }, ())

def toy : Sem Bool Unit where
  step := toyStep
  reads _ k := decide (k = hotKey)
  writes _ k := decide (k = hotKey)
  writes_reads _ _ h := h
  frame b t k h := by
    have hk : k ≠ hotKey := by simpa using h
    cases t <;> simp [toyStep, BankState.put, hk]
  outcome_local _ _ _ _ := rfl
  post_local b b' t h k hk := by
    have hH : b hotKey = b' hotKey := h hotKey (by simp)
    by_cases e : k = hotKey
    · subst e
      cases t <;> simp [toyStep, hH]
    · cases t <;> simp [toyStep, BankState.put, e, hk]

/-- The lens: the account's lamports. -/
def lens : Acc UInt64 := fieldAcc hotKey lamportsField

/-- The evaluator answers for the crediting transaction only, and answers what the
semantics does. -/
def ev (t : Bool) (c : BankState) : Option (BankState × Unit) :=
  if t then some (toyStep c t) else none

theorem ev_sound (t : Bool) (c : BankState) (r : BankState × Unit) (h : ev t c = some r) :
    toy.step c t = r := by
  cases t
  · simp [ev] at h
  · have h' : toyStep c true = r := by simpa [ev] using h
    exact h'

def bank0 : BankState := fun _ => ⟨0, ByteArray.empty, ByteArray.empty, false⟩

/-- **Without the check the executor is wrong.** The evaluator is sound, and sequential
execution of the flip then the credit leaves 1 lamport. The three-phase executor with the
hot-buffer check replaced by `true` leaves 2: it replays the credit's digest against the
flag's batch-start value. With the check (`onLensB`) it leaves 1, as
`closure_fission_batch_sound` says it must. -/
theorem hot_check_needed :
    ((seqExec toy bank0 [false, true]).1 hotKey).lamports = 1 ∧
    ((fissionBatchExec toy lens Acc.none DeltaAlg.none
        (closureFission lens ev (fun _ => false) [hotKey]) (fun _ => true) (fun _ _ => true)
        bank0 [false, true]).1 hotKey).lamports = 2 ∧
    ((fissionBatchExec toy lens Acc.none DeltaAlg.none
        (closureFission lens ev (fun _ => false) [hotKey])
        (onLensB lens (fun _ => true) [hotKey] bank0) (fun _ _ => true)
        bank0 [false, true]).1 hotKey).lamports = 1 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have h := closure_fission_batch_sound toy lens ev (fun _ => false) [hotKey] (fun _ => true)
    bank0 [false, true] (fun _ _ => trivial) (fun k hk => by simpa [lens, fieldAcc] using hk)
    (by simp [toy, lens, fieldAcc]) (fun t _ s r h => ev_sound t _ r h)
  rw [← h]
  decide +kernel

end Stale

#trjitt_verify_axioms swap_digest
#trjitt_verify_axioms swap_replay
#trjitt_verify_axioms swap_digest_is_exactIn
#trjitt_verify_axioms guard_needed
#trjitt_verify_axioms Stale.hot_check_needed

end Trjitt.Decompile.PoolFission.Witness
