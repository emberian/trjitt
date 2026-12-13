import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Pass.Ir
import Trjitt.Pass.Pipeline

/-!
# Verified Real-World Solana sBPF Workload & Non-Vacuity Suite (`Trjitt.Examples.SolanaVault`)

Concrete, non-vacuous `Sbpf.VerifiedProgram` workloads modeling production Solana programs,
certifying BOTH:
1. Real optimizer activity (`collectPipelineStats (optimizeSbpf prog)` fires all 3 universal
   passes: `nopEliminations > 0`, `fusedCmpBranches > 0`, `checkedWindows > 0`,
   `fastMemOps > 0`, `frameBumps > 0`, `fastStackOps > 0`!).
2. Exact Solana consensus preservation (`optimizeSbpf_sound` + concrete kernel-checked
   execution witnesses for happy paths, error/abort paths, overflow guards, and exact CU metering).

Workloads included:
1. `vaultSolventTransferProg` (sBPF v1 / SIMD-0166): SPL vault solvency, rent-reserve, and
   64-bit overflow-checked lamport transfer with `r1` input-buffer loads/stores, dynamic `r10`
   stack frame spills, and dead-temp compare-and-branch guards.
2. `fnv1aLoopProg` (sBPF v0): multi-block iterative 64-bit FNV-1a streaming hash loop with
   16-byte `LDDW` 64-bit constants, backward loop branch, byte loads, `xor`/`mul`, and exact CU.
3. `ammMulDiv64Prog` (sBPF v0): guarded constant-product AMM `dy = (y * dx) / (x + dx)` swap
   kernel with zero-divisor & 64-bit multiplication/addition overflow guards and coalesced
   reserve state updates.

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO `bv_decide`,
ZERO `native_decide`.
-/

namespace Trjitt.Examples.SolanaVault

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Peephole
open Trjitt.Pass.Pipeline

/-! ## 1. Concrete Solana VM State Construction Helpers -/

/-- Build a 4-region Solana `GuestMem` with specified writable `input` buffer and `stackSize`-byte stack. -/
def mkSolanaMem (inputData : ByteArray) (stackSize : Nat := 128) : GuestMem where
  rodata := { vaddr := 0x100000000, data := ByteArray.empty, writable := false }
  stack  := { vaddr := 0x200000000, data := ByteArray.mk (Array.replicate stackSize 0), writable := true }
  heap   := { vaddr := 0x300000000, data := ByteArray.empty, writable := true }
  input  := { vaddr := 0x400000000, data := inputData, writable := true }

/-- Build a clean architectural initial `VmState` (`r1 = 0x4_0000_0000` input pointer,
`r10 = 0x2_0000_0080` stack top, `pc = entryPc`, `cu = budget`). -/
def mkSolanaState (inputData : ByteArray) (budget : Int64 := 10000)
    (entryPc : Nat := 0) (r2Init : UInt64 := 0) : VmState where
  regs   := #[0, 0x400000000, r2Init, 0, 0, 0, 0, 0, 0, 0, 0x200000080]
  pc     := entryPc
  cu     := budget
  frames := #[]
  mem    := mkSolanaMem inputData

theorem mkSolanaState_regsWf (inputData : ByteArray) (budget : Int64)
    (entryPc : Nat) (r2Init : UInt64) :
    RegsWf (mkSolanaState inputData budget entryPc r2Init) := by
  simp [RegsWf, mkSolanaState]

/-- Append a little-endian `UInt64` onto a `ByteArray`. -/
def pushU64LE (b : ByteArray) (v : UInt64) : ByteArray :=
  b |>.push (v &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8
    |>.push ((v >>> 16) &&& 0xFF).toUInt8
    |>.push ((v >>> 24) &&& 0xFF).toUInt8
    |>.push ((v >>> 32) &&& 0xFF).toUInt8
    |>.push ((v >>> 40) &&& 0xFF).toUInt8
    |>.push ((v >>> 48) &&& 0xFF).toUInt8
    |>.push ((v >>> 56) &&& 0xFF).toUInt8

/-- Encode a list of `UInt64` fields into a little-endian Solana account input buffer. -/
def packU64Fields (xs : List UInt64) : ByteArray :=
  xs.foldl pushU64LE ByteArray.empty

/-! ## 2. Workload 1: SPL Vault Solvency & Overflow-Checked Transfer (`vaultSolventTransferProg`)

Input layout at `r1` (`0x4_0000_0000`, 40 bytes):
- `[r1 + 0]`:  `src_balance` (`u64`)
- `[r1 + 8]`:  `dst_balance` (`u64`)
- `[r1 + 16]`: `amount` (`u64`)
- `[r1 + 24]`: `min_reserve` (`u64`, rent-exempt reserve floor for `src_vault`)
- `[r1 + 32]`: `receipt_status` (`u64`: written `1` on commit, `0` on abort)

Returns `r0 = 0` on committed transfer, `r0 = 1` on insolvency, rent-floor breach, or `u64` overflow.
Uses sBPF v1 (`manualStackFrameBump = true`) so ALL 3 universal optimization passes fire! -/

def vaultSolventTransferProg : VerifiedProgram where
  version  := .v1
  entryPc  := 0
  numSlots := 26
  insns    := #[
    -- Block 0 (PC 0..9): Dynamic stack frame bump + coalesced input loads + spills + solvency check
    some (.alu64Imm .add 10 (-64)),     -- PC 0:  r10 -= 64 (SIMD-0166 dynamic frame -> `frameBump`)
    some (.ldx .b8 2 1 0),              -- PC 1:  r2 := [r1 + 0]  (src_balance -> `checkedWindow`)
    some (.ldx .b8 3 1 8),              -- PC 2:  r3 := [r1 + 8]  (dst_balance -> `fastMemLoad`)
    some (.ldx .b8 4 1 16),             -- PC 3:  r4 := [r1 + 16] (amount -> `fastMemLoad`)
    some (.ldx .b8 8 1 24),             -- PC 4:  r8 := [r1 + 24] (min_reserve -> `fastMemLoad`)
    some (.stx .b8 10 2 (-8)),          -- PC 5:  [r10 - 8]  := src_balance (`fastStackStoreReg`)
    some (.stx .b8 10 3 (-16)),         -- PC 6:  [r10 - 16] := dst_balance (`fastStackStoreReg`)
    some (.endian .le64 4),             -- PC 7:  le64 r4 (identity -> `nop 1`)
    some (.alu64Reg .mov 6 2),          -- PC 8:  r6 := src_balance (dead temp -> `fusedCmpBranch` #1)
    some (.jcc64Reg .lt 6 4 12),        -- PC 9:  if r6 < amount goto PC 22 (abort)
    -- Block 1 (PC 10..12): Debit source & verify rent-exempt reserve floor
    some (.alu64Reg .sub 2 4),          -- PC 10: r2 := src_balance - amount
    some (.alu64Reg .mov 6 2),          -- PC 11: r6 := new_src (dead temp -> `fusedCmpBranch` #2)
    some (.jcc64Reg .lt 6 8 9),         -- PC 12: if new_src < min_reserve goto PC 22 (abort)
    -- Block 2 (PC 13..16): Credit destination & verify 64-bit addition overflow guard
    some (.alu64Reg .mov 5 3),          -- PC 13: r5 := dst_balance
    some (.alu64Reg .add 5 4),          -- PC 14: r5 := dst_balance + amount
    some (.alu64Reg .mov 7 5),          -- PC 15: r7 := new_dst (dead temp -> `fusedCmpBranch` #3)
    some (.jcc64Reg .lt 7 3 5),         -- PC 16: if new_dst < dst_balance goto PC 22 (overflow abort!)
    -- Block 3 (PC 17..21): Coalesced commit stores + return 0
    some (.stx .b8 1 2 0),              -- PC 17: [r1 + 0]  := new_src (`checkedWindow` #2)
    some (.stx .b8 1 5 8),              -- PC 18: [r1 + 8]  := new_dst (`fastMemStoreReg`)
    some (.stImm .b8 1 32 1),           -- PC 19: [r1 + 32] := 1 (`fastMemStoreImm`)
    some (.alu64Imm .mov 0 0),          -- PC 20: r0 := 0 (success)
    some .exit,                         -- PC 21: exit
    -- Block 4 (PC 22..25): Abort path (balances untouched, receipt = 0, return 1)
    some (.ldx .b8 2 10 (-8)),          -- PC 22: reload saved src_balance from stack
    some (.stImm .b8 1 32 0),           -- PC 23: [r1 + 32] := 0 (abort receipt)
    some (.alu64Imm .mov 0 1),          -- PC 24: r0 := 1 (rejected)
    some .exit                          -- PC 25: exit
  ]
  isLeader := #[
    true,  false, false, false, false, false, false, false, false, false,
    true,  false, false,
    true,  false, false, false,
    true,  false, false, false, false,
    true,  false, false, false
  ]
  blocks := #[
    { startPc := 0,  endPc := 10, insnCount := 10 },
    { startPc := 10, endPc := 13, insnCount := 3 },
    { startPc := 13, endPc := 17, insnCount := 4 },
    { startPc := 17, endPc := 22, insnCount := 5 },
    { startPc := 22, endPc := 26, insnCount := 4 }
  ]
  pcToBlock := #[
    some 0, none, none, none, none, none, none, none, none, none,
    some 1, none, none,
    some 2, none, none, none,
    some 3, none, none, none, none,
    some 4, none, none, none
  ]

/-- Exact pipeline transformation telemetry for `vaultSolventTransferProg`. -/
theorem vaultSolventTransfer_exact_stats :
    collectPipelineStats (optimizeSbpf vaultSolventTransferProg) =
      { totalSlots       := 26
        nopEliminations  := 1
        fusedCmpBranches := 3
        checkedWindows   := 2
        fastMemOps       := 5
        frameBumps       := 1
        fastStackOps     := 2 } := by
  decide +kernel

/-- **All-3-Passes Active Witness (`vaultSolventTransfer_all_passes_fire`):**
Kernel-verified proof that `optimizeSbpf vaultSolventTransferProg` activates EVERY pass in the
pipeline: identity elimination (`nopEliminations = 1`), dead-temp branch fusion
(`fusedCmpBranches = 3`), coalesced windowed RCE (`checkedWindows = 2`, `fastMemOps = 5`),
and dynamic `r10` stack-frame hoisting (`frameBumps = 1`, `fastStackOps = 2`)! -/
theorem vaultSolventTransfer_all_passes_fire :
    let stats := collectPipelineStats (optimizeSbpf vaultSolventTransferProg)
    stats.nopEliminations > 0 ∧
    stats.fusedCmpBranches > 0 ∧
    stats.checkedWindows > 0 ∧
    stats.fastMemOps > 0 ∧
    stats.frameBumps > 0 ∧
    stats.fastStackOps > 0 := by
  dsimp only
  rw [vaultSolventTransfer_exact_stats]
  decide

/-- Universal consensus-equivalence specialization for `vaultSolventTransferProg`. -/
theorem vaultSolventTransfer_optimize_sound {sys : SyscallHandler} (hsys : SyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq
      (runIrFuel (optimizeSbpf vaultSolventTransferProg) sys fuel st)
      (Sbpf.runFuel vaultSolventTransferProg sys fuel st) :=
  optimizeSbpf_sound vaultSolventTransferProg hsys fuel st hwf

/-- Concrete solvent transfer witness: `src = 5000`, `dst = 1200`, `amount = 1500`, `reserve = 1000`
commits `src' = 3500`, `dst' = 2700`, `receipt = 1`, `r0 = 0`, consuming exactly 22 CUs on BOTH
baseline `Sbpf.runFuel` and `optimizeSbpf`! -/
theorem vaultSolventTransfer_commit_witness :
    let init := mkSolanaState (packU64Fields [5000, 1200, 1500, 1000, 0]) 100
    ∃ sOrig sOpt : VmState,
      Sbpf.runFuel vaultSolventTransferProg defaultSyscallHandler 64 init = .halt .ok sOrig ∧
      runIrFuel (optimizeSbpf vaultSolventTransferProg) defaultSyscallHandler 64 init = .halt .ok sOpt ∧
      sOrig.getReg 0 = 0 ∧
      sOpt.getReg 0 = 0 ∧
      sOrig.cu = 78 ∧
      sOpt.cu = 78 ∧
      sOrig.mem.load .b8 0x400000000 = some 3500 ∧
      sOrig.mem.load .b8 0x400000008 = some 2700 ∧
      sOrig.mem.load .b8 0x400000020 = some 1 ∧
      sOpt.mem = sOrig.mem := by
  let init := mkSolanaState (packU64Fields [5000, 1200, 1500, 1000, 0]) 100
  have hbase :
      (match Sbpf.runFuel vaultSolventTransferProg defaultSyscallHandler 64 init with
      | .halt .ok s =>
        s.getReg 0 == 0 && s.cu == 78 &&
        s.mem.load .b8 0x400000000 == some 3500 &&
        s.mem.load .b8 0x400000008 == some 2700 &&
        s.mem.load .b8 0x400000020 == some 1
      | _ => false) = true := by
    decide +kernel
  cases hrun : Sbpf.runFuel vaultSolventTransferProg defaultSyscallHandler 64 init with
  | cont _ => simp [hrun] at hbase
  | halt code sOrig =>
    cases code with
    | ok =>
      simp only [hrun, Bool.and_eq_true, beq_iff_eq] at hbase
      obtain ⟨⟨⟨⟨hr0, hcu⟩, hsrc⟩, hdst⟩, hrec⟩ := hbase
      obtain ⟨sOpt, hopt, _, hcuEq, _, hmemEq, hr0Eq⟩ :=
        optimizeSbpf_preserves_halt vaultSolventTransferProg defaultSyscallHandler_wf
          64 init (mkSolanaState_regsWf _ _ _ _) hrun
      exact ⟨sOrig, sOpt, hrun, hopt, hr0, (hr0Eq rfl).trans hr0, hcu, hcuEq.trans hcu,
        hsrc, hdst, hrec, hmemEq⟩
    | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
    | invalidCallTarget | executionOverrun | syscallAbort =>
      simp [hrun] at hbase

/-- Concrete 64-bit overflow-abort witness: `src = 5000`, `dst = 0xFFFFFFFFFFFFF000`, `amount = 5000`,
`reserve = 0` triggers the overflow guard (`new_dst < dst`), returns `r0 = 1`, leaves both vault
balances untouched, and sets `receipt = 0` on BOTH baseline and optimized IR! -/
theorem vaultSolventTransfer_overflow_abort_witness :
    let init := mkSolanaState (packU64Fields [5000, 0xFFFFFFFFFFFFF000, 5000, 0, 99]) 100
    ∃ sOrig sOpt : VmState,
      Sbpf.runFuel vaultSolventTransferProg defaultSyscallHandler 64 init = .halt .ok sOrig ∧
      runIrFuel (optimizeSbpf vaultSolventTransferProg) defaultSyscallHandler 64 init = .halt .ok sOpt ∧
      sOrig.getReg 0 = 1 ∧
      sOpt.getReg 0 = 1 ∧
      sOrig.mem.load .b8 0x400000000 = some 5000 ∧
      sOrig.mem.load .b8 0x400000008 = some 0xFFFFFFFFFFFFF000 ∧
      sOrig.mem.load .b8 0x400000020 = some 0 ∧
      sOpt.cu = sOrig.cu ∧
      sOpt.mem = sOrig.mem := by
  let init := mkSolanaState (packU64Fields [5000, 0xFFFFFFFFFFFFF000, 5000, 0, 99]) 100
  have hbase :
      (match Sbpf.runFuel vaultSolventTransferProg defaultSyscallHandler 64 init with
      | .halt .ok s =>
        s.getReg 0 == 1 &&
        s.mem.load .b8 0x400000000 == some 5000 &&
        s.mem.load .b8 0x400000008 == some 0xFFFFFFFFFFFFF000 &&
        s.mem.load .b8 0x400000020 == some 0
      | _ => false) = true := by
    decide +kernel
  cases hrun : Sbpf.runFuel vaultSolventTransferProg defaultSyscallHandler 64 init with
  | cont _ => simp [hrun] at hbase
  | halt code sOrig =>
    cases code with
    | ok =>
      simp only [hrun, Bool.and_eq_true, beq_iff_eq] at hbase
      obtain ⟨⟨⟨hr0, hsrc⟩, hdst⟩, hrec⟩ := hbase
      obtain ⟨sOpt, hopt, _, hcuEq, _, hmemEq, hr0Eq⟩ :=
        optimizeSbpf_preserves_halt vaultSolventTransferProg defaultSyscallHandler_wf
          64 init (mkSolanaState_regsWf _ _ _ _) hrun
      exact ⟨sOrig, sOpt, hrun, hopt, hr0, (hr0Eq rfl).trans hr0, hsrc, hdst, hrec, hcuEq, hmemEq⟩
    | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
    | invalidCallTarget | executionOverrun | syscallAbort =>
      simp [hrun] at hbase

/-! ## 3. Workload 2: Iterative 64-bit FNV-1a Streaming Hash Loop (`fnv1aLoopProg`)

Computes standard 64-bit FNV-1a over `r2` bytes at `[r1 .. r1 + r2)`:
- Offset basis: `0xcbf29ce484222325` (`LDDW`, 2 sBPF slots = 1 CU)
- Prime:        `0x00000100000001b3` (`LDDW`, 2 sBPF slots = 1 CU)
- Loop body:    `h := (h ^^^ byte[ptr]) * prime; ptr += 1; len -= 1; if len != 0 goto loop`

Exercises 16-byte `LDDW`, byte loads (`ldx .b1`), 64-bit `xor` & `mul`, backward branch edge,
and exact per-iteration Solana CU metering (`6 * len + 4` CUs for `len > 0`). -/

/-- Reference pure-Lean 64-bit FNV-1a specification over a `ByteArray`. -/
def fnv1a64Ref (bs : ByteArray) : UInt64 :=
  bs.data.foldl (fun h b => (h ^^^ b.toUInt64) * 0x00000100000001b3) 0xcbf29ce484222325

def fnv1aLoopProg : VerifiedProgram where
  version  := .v0
  entryPc  := 0
  numSlots := 12
  insns    := #[
    -- Block 0 (PC 0..4): Initialize FNV-1a basis & prime, guard empty buffer
    some (.lddw 0 0xcbf29ce484222325), -- PC 0..1: r0 := FNV-1a offset basis
    none,                               -- PC 1:    LDDW slot 2
    some (.lddw 3 0x00000100000001b3), -- PC 2..3: r3 := FNV-1a 64-bit prime
    none,                               -- PC 3:    LDDW slot 2
    some (.jcc64Imm .eq 2 6 0),         -- PC 4:    if r2 == 0 goto PC 11 (exit)
    -- Block 1 (PC 5..10): Byte-wise FNV-1a loop body with backward loop edge
    some (.ldx .b1 4 1 0),              -- PC 5:    r4 := *(u8*)r1
    some (.alu64Reg .xor 0 4),          -- PC 6:    r0 ^= r4
    some (.alu64Reg .mul 0 3),          -- PC 7:    r0 *= FNV_PRIME
    some (.alu64Imm .add 1 1),          -- PC 8:    r1 += 1
    some (.alu64Imm .sub 2 1),          -- PC 9:    r2 -= 1
    some (.jcc64Imm .ne 2 (-6) 0),      -- PC 10:   if r2 != 0 goto PC 5 (10 + 1 - 6 = 5)
    -- Block 2 (PC 11): Exit with 64-bit digest in r0
    some .exit                          -- PC 11:   exit
  ]
  isLeader := #[
    true, false, false, false, false,
    true, false, false, false, false, false,
    true
  ]
  blocks := #[
    { startPc := 0,  endPc := 5,  insnCount := 3 },
    { startPc := 5,  endPc := 11, insnCount := 6 },
    { startPc := 11, endPc := 12, insnCount := 1 }
  ]
  pcToBlock := #[
    some 0, none, none, none, none,
    some 1, none, none, none, none, none,
    some 2
  ]

/-- Universal consensus-equivalence specialization for `fnv1aLoopProg`. -/
theorem fnv1aLoop_optimize_sound {sys : SyscallHandler} (hsys : SyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq
      (runIrFuel (optimizeSbpf fnv1aLoopProg) sys fuel st)
      (Sbpf.runFuel fnv1aLoopProg sys fuel st) :=
  optimizeSbpf_sound fnv1aLoopProg hsys fuel st hwf

/-- Concrete multi-iteration FNV-1a witness on `"SOL!"` (`[0x53, 0x4F, 0x4C, 0x21]`):
both baseline sBPF and `optimizeSbpf` match `fnv1a64Ref` bit-for-bit and consume exactly
`3 + 4 * 6 + 1 = 28` CUs! -/
theorem fnv1aLoop_sol_witness :
    let payload : ByteArray := ByteArray.mk #[0x53, 0x4F, 0x4C, 0x21]
    let init := mkSolanaState payload 100 0 4
    ∃ sOrig sOpt : VmState,
      Sbpf.runFuel fnv1aLoopProg defaultSyscallHandler 64 init = .halt .ok sOrig ∧
      runIrFuel (optimizeSbpf fnv1aLoopProg) defaultSyscallHandler 64 init = .halt .ok sOpt ∧
      sOrig.getReg 0 = fnv1a64Ref payload ∧
      sOpt.getReg 0 = fnv1a64Ref payload ∧
      sOrig.cu = 72 ∧
      sOpt.cu = 72 := by
  let payload : ByteArray := ByteArray.mk #[0x53, 0x4F, 0x4C, 0x21]
  let init := mkSolanaState payload 100 0 4
  have hbase :
      (match Sbpf.runFuel fnv1aLoopProg defaultSyscallHandler 64 init with
      | .halt .ok s => s.getReg 0 == fnv1a64Ref payload && s.cu == 72
      | _ => false) = true := by
    decide +kernel
  cases hrun : Sbpf.runFuel fnv1aLoopProg defaultSyscallHandler 64 init with
  | cont _ => simp [hrun] at hbase
  | halt code sOrig =>
    cases code with
    | ok =>
      simp only [hrun, Bool.and_eq_true, beq_iff_eq] at hbase
      obtain ⟨hr0, hcu⟩ := hbase
      obtain ⟨sOpt, hopt, _, hcuEq, _, _, hr0Eq⟩ :=
        optimizeSbpf_preserves_halt fnv1aLoopProg defaultSyscallHandler_wf
          64 init (mkSolanaState_regsWf _ _ _ _) hrun
      exact ⟨sOrig, sOpt, hrun, hopt, hr0, (hr0Eq rfl).trans hr0, hcu, hcuEq.trans hcu⟩
    | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
    | invalidCallTarget | executionOverrun | syscallAbort =>
      simp [hrun] at hbase

/-! ## 4. Workload 3: Guarded 64-bit Constant-Product AMM Swap (`ammMulDiv64Prog`)

Computes `dy = (y * dx) / (x + dx)` with full zero-divisor and 64-bit addition & multiplication
overflow protection (`y * dx` verified via `(y * dx) / dx == y` so wrapping never silently
drains the pool!):

Input layout at `r1` (`0x4_0000_0000`, 32 bytes):
- `[r1 + 0]`:  `x`  (reserve in, updated to `x + dx` on valid swap)
- `[r1 + 8]`:  `y`  (reserve out, updated to `y - dy` on valid swap)
- `[r1 + 16]`: `dx` (input amount)
- `[r1 + 24]`: `dy` (output amount written on valid swap)

Returns `r0 = dy` on valid swap, `r0 = 0` on zero input, or `r0 = 0xFFFFFFFFFFFFFFFF` on
overflow / zero-divisor guard abort (never traps with `divByZeroOrOverflow`!). -/

def ammMulDiv64Prog : VerifiedProgram where
  version  := .v0
  entryPc  := 0
  numSlots := 26
  insns    := #[
    -- Block 0 (PC 0..4): Coalesced reserve load + zero-input guard
    some (.ldx .b8 2 1 0),              -- PC 0:  r2 := x (`checkedWindow`)
    some (.ldx .b8 3 1 8),              -- PC 1:  r3 := y (`fastMemLoad`)
    some (.ldx .b8 4 1 16),             -- PC 2:  r4 := dx (`fastMemLoad`)
    some (.alu64Reg .mov 6 4),          -- PC 3:  r6 := dx (dead temp -> `fusedCmpBranch` #1)
    some (.jcc64Imm .eq 6 19 0),        -- PC 4:  if dx == 0 goto PC 24 (return 0)
    -- Block 1 (PC 5..8): Compute denom = x + dx and guard u64 overflow (`denom < x`)
    some (.alu64Reg .mov 5 2),          -- PC 5:  r5 := x
    some (.alu64Reg .add 5 4),          -- PC 6:  r5 := x + dx (denom)
    some (.alu64Reg .mov 6 5),          -- PC 7:  r6 := denom (dead temp -> `fusedCmpBranch` #2)
    some (.jcc64Reg .lt 6 2 13),        -- PC 8:  if denom < x goto PC 22 (overflow abort!)
    -- Block 2 (PC 9..10): Explicit zero-divisor guard (`denom == 0`)
    some (.alu64Reg .mov 6 5),          -- PC 9:  r6 := denom (dead temp -> `fusedCmpBranch` #3)
    some (.jcc64Imm .eq 6 11 0),        -- PC 10: if denom == 0 goto PC 22 (zero-div abort!)
    -- Block 3 (PC 11..15): Compute `num = y * dx` and verify exact `num / dx == y` (no u64 wrap!)
    some (.alu64Reg .mov 0 3),          -- PC 11: r0 := y
    some (.alu64Reg .mul 0 4),          -- PC 12: r0 := y * dx (num)
    some (.alu64Reg .mov 7 0),          -- PC 13: r7 := num
    some (.alu64Reg .div 7 4),          -- PC 14: r7 := num / dx (safe: dx != 0!)
    some (.jcc64Reg .ne 7 3 6),         -- PC 15: if num / dx != y goto PC 22 (mul overflow abort!)
    -- Block 4 (PC 16..21): Compute `dy = num / denom`, update pool reserves, return `dy`
    some (.alu64Reg .div 0 5),          -- PC 16: r0 := dy = num / denom (safe: denom != 0!)
    some (.alu64Reg .sub 3 0),          -- PC 17: r3 := y - dy
    some (.stx .b8 1 5 0),              -- PC 18: [r1 + 0] := x + dx (`checkedWindow` #2)
    some (.stx .b8 1 3 8),              -- PC 19: [r1 + 8] := y - dy (`fastMemStoreReg`)
    some (.stx .b8 1 0 24),             -- PC 20: [r1 + 24] := dy (`fastMemStoreReg`)
    some .exit,                         -- PC 21: exit (returns dy in r0)
    -- Block 5 (PC 22..23): Error sentinel abort (`r0 = -1`)
    some (.alu64Imm .mov 0 (-1)),       -- PC 22: r0 := 0xFFFFFFFFFFFFFFFF (abort sentinel)
    some .exit,                         -- PC 23: exit
    -- Block 6 (PC 24..25): Zero-input no-op return (`r0 = 0`)
    some (.alu64Imm .mov 0 0),          -- PC 24: r0 := 0
    some .exit                          -- PC 25: exit
  ]
  isLeader := #[
    true,  false, false, false, false,
    true,  false, false, false,
    true,  false,
    true,  false, false, false, false,
    true,  false, false, false, false, false,
    true,  false,
    true,  false
  ]
  blocks := #[
    { startPc := 0,  endPc := 5,  insnCount := 5 },
    { startPc := 5,  endPc := 9,  insnCount := 4 },
    { startPc := 9,  endPc := 11, insnCount := 2 },
    { startPc := 11, endPc := 16, insnCount := 5 },
    { startPc := 16, endPc := 22, insnCount := 6 },
    { startPc := 22, endPc := 24, insnCount := 2 },
    { startPc := 24, endPc := 26, insnCount := 2 }
  ]
  pcToBlock := #[
    some 0, none, none, none, none,
    some 1, none, none, none,
    some 2, none,
    some 3, none, none, none, none,
    some 4, none, none, none, none, none,
    some 5, none,
    some 6, none
  ]

/-- Optimizer activity proof for `ammMulDiv64Prog`: both `fusedCmpBranch` AND `checkedWindow` +
`fastMemOps` fire! -/
theorem ammMulDiv64_passes_fire :
    let stats := collectPipelineStats (optimizeSbpf ammMulDiv64Prog)
    stats.fusedCmpBranches > 0 ∧ stats.checkedWindows > 0 ∧ stats.fastMemOps > 0 := by
  decide +kernel

/-- Universal consensus-equivalence specialization for `ammMulDiv64Prog`. -/
theorem ammMulDiv64_optimize_sound {sys : SyscallHandler} (hsys : SyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq
      (runIrFuel (optimizeSbpf ammMulDiv64Prog) sys fuel st)
      (Sbpf.runFuel ammMulDiv64Prog sys fuel st) :=
  optimizeSbpf_sound ammMulDiv64Prog hsys fuel st hwf

/-- Concrete constant-product AMM swap witness:
`x = 1_000_000`, `y = 2_000_000`, `dx = 250_000` produces `dy = 400_000`, `x' = 1_250_000`,
`y' = 1_600_000` (exact `x' * y' = 2_000_000_000_000 = x * y`) identically on baseline & optimized IR! -/
theorem ammMulDiv64_swap_witness :
    let init := mkSolanaState (packU64Fields [1000000, 2000000, 250000, 0]) 100
    ∃ sOrig sOpt : VmState,
      Sbpf.runFuel ammMulDiv64Prog defaultSyscallHandler 64 init = .halt .ok sOrig ∧
      runIrFuel (optimizeSbpf ammMulDiv64Prog) defaultSyscallHandler 64 init = .halt .ok sOpt ∧
      sOrig.getReg 0 = 400000 ∧
      sOpt.getReg 0 = 400000 ∧
      sOrig.mem.load .b8 0x400000000 = some 1250000 ∧
      sOrig.mem.load .b8 0x400000008 = some 1600000 ∧
      sOrig.mem.load .b8 0x400000018 = some 400000 ∧
      sOpt.cu = sOrig.cu ∧
      sOpt.mem = sOrig.mem := by
  let init := mkSolanaState (packU64Fields [1000000, 2000000, 250000, 0]) 100
  have hbase :
      (match Sbpf.runFuel ammMulDiv64Prog defaultSyscallHandler 64 init with
      | .halt .ok s =>
        s.getReg 0 == 400000 &&
        s.mem.load .b8 0x400000000 == some 1250000 &&
        s.mem.load .b8 0x400000008 == some 1600000 &&
        s.mem.load .b8 0x400000018 == some 400000
      | _ => false) = true := by
    decide +kernel
  cases hrun : Sbpf.runFuel ammMulDiv64Prog defaultSyscallHandler 64 init with
  | cont _ => simp [hrun] at hbase
  | halt code sOrig =>
    cases code with
    | ok =>
      simp only [hrun, Bool.and_eq_true, beq_iff_eq] at hbase
      obtain ⟨⟨⟨hr0, hx⟩, hy⟩, hdy⟩ := hbase
      obtain ⟨sOpt, hopt, _, hcuEq, _, hmemEq, hr0Eq⟩ :=
        optimizeSbpf_preserves_halt ammMulDiv64Prog defaultSyscallHandler_wf
          64 init (mkSolanaState_regsWf _ _ _ _) hrun
      exact ⟨sOrig, sOpt, hrun, hopt, hr0, (hr0Eq rfl).trans hr0, hx, hy, hdy, hcuEq, hmemEq⟩
    | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
    | invalidCallTarget | executionOverrun | syscallAbort =>
      simp [hrun] at hbase

/-- Concrete overflow-guard witness on `ammMulDiv64Prog`: `x = 0xFFFFFFFFFFFFFFF6`, `dx = 20`
triggers the addition-overflow guard cleanly with sentinel `0xFFFFFFFFFFFFFFFF` (zero traps!). -/
theorem ammMulDiv64_overflow_guard_witness :
    let init := mkSolanaState (packU64Fields [0xFFFFFFFFFFFFFFF6, 1000, 20, 0]) 100
    ∃ sOrig sOpt : VmState,
      Sbpf.runFuel ammMulDiv64Prog defaultSyscallHandler 64 init = .halt .ok sOrig ∧
      runIrFuel (optimizeSbpf ammMulDiv64Prog) defaultSyscallHandler 64 init = .halt .ok sOpt ∧
      sOrig.getReg 0 = 0xFFFFFFFFFFFFFFFF ∧
      sOpt.getReg 0 = 0xFFFFFFFFFFFFFFFF ∧
      sOpt.cu = sOrig.cu ∧
      sOpt.mem = sOrig.mem := by
  let init := mkSolanaState (packU64Fields [0xFFFFFFFFFFFFFFF6, 1000, 20, 0]) 100
  have hbase :
      (match Sbpf.runFuel ammMulDiv64Prog defaultSyscallHandler 64 init with
      | .halt .ok s => s.getReg 0 == 0xFFFFFFFFFFFFFFFF
      | _ => false) = true := by
    decide +kernel
  cases hrun : Sbpf.runFuel ammMulDiv64Prog defaultSyscallHandler 64 init with
  | cont _ => simp [hrun] at hbase
  | halt code sOrig =>
    cases code with
    | ok =>
      simp only [hrun, beq_iff_eq] at hbase
      obtain ⟨sOpt, hopt, _, hcuEq, _, hmemEq, hr0Eq⟩ :=
        optimizeSbpf_preserves_halt ammMulDiv64Prog defaultSyscallHandler_wf
          64 init (mkSolanaState_regsWf _ _ _ _) hrun
      exact ⟨sOrig, sOpt, hrun, hopt, hbase, (hr0Eq rfl).trans hbase, hcuEq, hmemEq⟩
    | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
    | invalidCallTarget | executionOverrun | syscallAbort =>
      simp [hrun] at hbase

/-! ## 5. Compile-Time 3-Axiom Allowlist Gates -/

#trjitt_verify_axioms vaultSolventTransfer_all_passes_fire
#trjitt_verify_axioms vaultSolventTransfer_exact_stats
#trjitt_verify_axioms vaultSolventTransfer_optimize_sound
#trjitt_verify_axioms vaultSolventTransfer_commit_witness
#trjitt_verify_axioms vaultSolventTransfer_overflow_abort_witness
#trjitt_verify_axioms fnv1aLoop_optimize_sound
#trjitt_verify_axioms fnv1aLoop_sol_witness
#trjitt_verify_axioms ammMulDiv64_passes_fire
#trjitt_verify_axioms ammMulDiv64_optimize_sound
#trjitt_verify_axioms ammMulDiv64_swap_witness
#trjitt_verify_axioms ammMulDiv64_overflow_guard_witness

end Trjitt.Examples.SolanaVault
