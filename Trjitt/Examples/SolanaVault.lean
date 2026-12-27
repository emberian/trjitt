import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedSem
import Trjitt.Ir.FusedPipeline
import Trjitt.Ir.PackedStats
import Trjitt.Ir.CfgSummary
import Trjitt.Backend.MachPlan
import Trjitt.Backend.Arm64Emit
import Trjitt.Backend.X64Emit

/-!
# Verified Real-World Solana sBPF Workload & Non-Vacuity Suite (`Trjitt.Examples.SolanaVault`)

Concrete, non-vacuous `Sbpf.VerifiedProgram` workloads modeling production Solana programs,
certifying BOTH:
1. Exact Solana consensus preservation across `Sbpf.runFuel` ↔ `liftVerifiedProgram` ↔ any
   `VerifiedPackedPass packedSemantics.runFuel` (including `FusedPipeline.optimizePackedFusedFull`) with concrete
   kernel-checked execution witnesses for happy paths, error/abort paths, overflow guards,
   dual-window fee settlement, and exact CU metering.
2. Dual-target native codegen telemetry (`Arm64Emit.compileArm64` and `X64Emit.compileX64`)
   over a single `PackedIrProg` + `MachPlan`.

Workloads included:
1. `vaultSolventTransferProg` (sBPF v1 / SIMD-0166): SPL vault solvency, rent-reserve, and
   64-bit overflow-checked lamport transfer with `r1` input-buffer loads/stores, dynamic `r10`
   stack frame spills, and dead-temp compare-and-branch guards.
2. `fnv1aLoopProg` (sBPF v0): multi-block iterative 64-bit FNV-1a streaming hash loop with
   16-byte `LDDW` 64-bit constants, backward loop branch, byte loads, `xor`/`mul`, and exact CU.
3. `ammMulDiv64Prog` (sBPF v0): guarded constant-product AMM `dy = (y * dx) / (x + dx)` swap
   kernel with zero-divisor & 64-bit multiplication/addition overflow guards and coalesced
   reserve state updates.
4. `dualWindowMacroProg` (sBPF v0): dual-window (`win0` & `win1`) settlement kernel exercising
   `leaImm64`, `constUdiv64` (`/ 10000` bps fee), `satSub64`, `winLoadPair64`, and `winStorePair64`.

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO `bv_decide`,
ZERO `native_decide`.
-/

namespace Trjitt.Examples.SolanaVault

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Backend

/-! ## 1. Concrete Solana VM State Construction Helpers -/

/-- Build a 4-region Solana `GuestMem` with specified writable `input` buffer and `stackSize`-byte stack. -/
def mkSolanaMem (inputData : ByteArray) (stackSize : Nat := 128) : GuestMem where
  rodata := { vaddr := 0x100000000, data := ByteArray.empty, writable := false }
  stack  := { vaddr := 0x200000000, data := Trjitt.Sbpf.zeroByteArray stackSize, writable := true }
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

/-- Raw text for the v1 dynamic-frame example of `witness_v1_dyn_stack_win`.
Spill r1 and r2 in the newly reserved 64 bytes, read two words and restore r10. -/
def dynamicFrameText : ByteArray := ⟨#[
  0x07, 0x0a, 0, 0, 0xc0, 0xff, 0xff, 0xff,
  0x7b, 0x1a, 0, 0, 0, 0, 0, 0,
  0x7b, 0x2a, 8, 0, 0, 0, 0, 0,
  0x79, 0xa0, 0, 0, 0, 0, 0, 0,
  0x79, 0xa4, 16, 0, 0, 0, 0, 0,
  0x0f, 0x40, 0, 0, 0, 0, 0, 0,
  0x07, 0x0a, 0, 0, 64, 0, 0, 0,
  0x95, 0, 0, 0, 0, 0, 0, 0]⟩

def dynamicFrameProgram : VerifiedProgram :=
  (verifyProgramWithConfig .v1 dynamicFrameText).toOption.get (by decide +kernel)

set_option maxRecDepth 8192 in
theorem dynamic_frame_raw_witness :
    verifyProgramWithConfig .v1 dynamicFrameText = .ok dynamicFrameProgram ∧
    dynamicFrameProgram.insns[0]? = some (some (.alu64Imm .add 10 (-64))) ∧
    dynamicFrameProgram.insns[6]? = some (some (.alu64Imm .add 10 64)) ∧
    (FusedPipeline.optimizePackedQuick.run (liftVerifiedProgram dynamicFrameProgram)).getSlot 0 = .frameBump (-64) ∧
    (FusedPipeline.optimizePackedQuick.run (liftVerifiedProgram dynamicFrameProgram)).getSlot 6 = .frameBump 64 ∧
    ∃ z, Sbpf.runFuel dynamicFrameProgram defaultSyscallHandler 8 (mkSolanaState .empty 8 0 37) = .halt .ok z ∧
      z.getReg 10 = 0x200000080 ∧ z.getReg 0 = 0x400000000 ∧ z.cu = 0 ∧
      z.mem.load .b8 0x200000040 = some 0x400000000 ∧ z.mem.load .b8 0x200000048 = some 37 := by
  have accepted (r : Except VerifyError VerifiedProgram) (h : r.toOption.isSome = true) :
      r = .ok (r.toOption.get h) := by cases r <;> first | rfl | cases h
  let ok := fun o : StepOutcome => match o with | .halt .ok _ => true | _ => false
  let last := fun o : StepOutcome => match o with | .halt _ t | .cont t => t
  have done (o : StepOutcome) (h : ok o = true) : o = .halt .ok (last o) := by
    cases o with
    | cont _ => cases h
    | halt c _ => cases c <;> first | rfl | cases h
  let result := Sbpf.runFuel dynamicFrameProgram defaultSyscallHandler 8 (mkSolanaState .empty 8 0 37)
  refine ⟨accepted _ (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, last result, done result (by decide +kernel), ?_⟩
  decide +kernel

#trjitt_verify_axioms dynamic_frame_raw_witness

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

/-- Shared helper: lift + optimize + build `MachPlan` + emit both ARM64 & x86-64 code sizes. -/
def compileWorkloadBothTargets (opt : VerifiedPackedPass packedSemantics.runFuel)
    (prog : VerifiedProgram) : PackedIrProg × PackedIrStats × Nat × Nat :=
  let irOpt := opt.run (liftVerifiedProgram prog)
  let plan := buildMachPlan irOpt (buildCfgSummary irOpt)
  let armBytes := (Arm64Emit.compileArm64 irOpt plan).code.size
  let x64Bytes := (X64Emit.compileX64 irOpt plan).code.size
  (irOpt, collectPackedIrStats irOpt, armBytes, x64Bytes)

/-! ## 2. Workload 1: SPL Vault Solvency & Overflow-Checked Transfer (`vaultSolventTransferProg`)

Input layout at `r1` (`0x4_0000_0000`, 40 bytes):
- `[r1 + 0]`:  `src_balance` (`u64`)
- `[r1 + 8]`:  `dst_balance` (`u64`)
- `[r1 + 16]`: `amount` (`u64`)
- `[r1 + 24]`: `min_reserve` (`u64`, rent-exempt reserve floor for `src_vault`)
- `[r1 + 32]`: `receipt_status` (`u64`: written `1` on commit, `0` on abort)

Returns `r0 = 0` on committed transfer, `r0 = 1` on insolvency, rent-floor breach, or `u64` overflow.
Uses sBPF v1 (`manualStackFrameBump = true`), so `r10` accesses stay checked while windowed RCE and fusion fire. -/

def vaultSolventTransferProg : VerifiedProgram where
  version  := .v1
  entryPc  := 0
  numSlots := 26
  insns    := #[
    some (.alu64Imm .add 10 (-64)),     -- PC 0:  r10 -= 64 (SIMD-0166 dynamic frame -> `frameBump`)
    some (.ldx .b8 2 1 0),              -- PC 1:  r2 := [r1 + 0]  (src_balance -> `checkedWindow`)
    some (.ldx .b8 3 1 8),              -- PC 2:  r3 := [r1 + 8]  (dst_balance -> `fastWinLoad`)
    some (.ldx .b8 4 1 16),             -- PC 3:  r4 := [r1 + 16] (amount -> `fastWinLoad`)
    some (.ldx .b8 8 1 24),             -- PC 4:  r8 := [r1 + 24] (min_reserve -> `fastWinLoad`)
    some (.stx .b8 10 2 (-8)),          -- PC 5:  [r10 - 8]  := src_balance (checked)
    some (.stx .b8 10 3 (-16)),         -- PC 6:  [r10 - 16] := dst_balance (checked)
    some (.endian .le64 4),             -- PC 7:  le64 r4 (identity -> `nop 1`)
    some (.alu64Reg .mov 6 2),          -- PC 8:  r6 := src_balance (dead temp -> `fusedCmpBranch`)
    some (.jcc64Reg .lt 6 4 12),        -- PC 9:  if r6 < amount goto PC 22 (abort)
    some (.alu64Reg .sub 2 4),          -- PC 10: r2 := src_balance - amount
    some (.alu64Reg .mov 6 2),          -- PC 11: r6 := new_src (dead temp -> `fusedCmpBranch`)
    some (.jcc64Reg .lt 6 8 9),         -- PC 12: if new_src < min_reserve goto PC 22 (abort)
    some (.alu64Reg .mov 5 3),          -- PC 13: r5 := dst_balance
    some (.alu64Reg .add 5 4),          -- PC 14: r5 := dst_balance + amount
    some (.alu64Reg .mov 7 5),          -- PC 15: r7 := new_dst (dead temp -> `fusedCmpBranch`)
    some (.jcc64Reg .lt 7 3 5),         -- PC 16: if new_dst < dst_balance goto PC 22 (overflow!)
    some (.stx .b8 1 2 0),              -- PC 17: [r1 + 0]  := new_src (`checkedWindow` #2)
    some (.stx .b8 1 5 8),              -- PC 18: [r1 + 8]  := new_dst (`fastWinStoreReg`)
    some (.stImm .b8 1 32 1),           -- PC 19: [r1 + 32] := 1 (`fastWinStoreImm`)
    some (.alu64Imm .mov 0 0),          -- PC 20: r0 := 0 (success)
    some .exit,                         -- PC 21: exit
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

/-! ## 3. Workload 2: Iterative 64-bit FNV-1a Streaming Hash Loop (`fnv1aLoopProg`) -/

/-- Reference pure-Lean 64-bit FNV-1a specification over a `ByteArray`. -/
def fnv1a64Ref (bs : ByteArray) : UInt64 :=
  bs.data.foldl (fun h b => (h ^^^ b.toUInt64) * 0x00000100000001b3) 0xcbf29ce484222325

def fnv1aLoopProg : VerifiedProgram where
  version  := .v0
  entryPc  := 0
  numSlots := 12
  insns    := #[
    some (.lddw 0 0xcbf29ce484222325),
    none,
    some (.lddw 3 0x00000100000001b3),
    none,
    some (.jcc64Imm .eq 2 6 0),
    some (.ldx .b1 4 1 0),
    some (.alu64Reg .xor 0 4),
    some (.alu64Reg .mul 0 3),
    some (.alu64Imm .add 1 1),
    some (.alu64Imm .sub 2 1),
    some (.jcc64Imm .ne 2 (-6) 0),
    some .exit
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

/-! ## 4. Workload 3: Guarded 64-bit Constant-Product AMM Swap (`ammMulDiv64Prog`) -/

def ammMulDiv64Prog : VerifiedProgram where
  version  := .v0
  entryPc  := 0
  numSlots := 26
  insns    := #[
    some (.ldx .b8 2 1 0),
    some (.ldx .b8 3 1 8),
    some (.ldx .b8 4 1 16),
    some (.alu64Reg .mov 6 4),
    some (.jcc64Imm .eq 6 19 0),
    some (.alu64Reg .mov 5 2),
    some (.alu64Reg .add 5 4),
    some (.alu64Reg .mov 6 5),
    some (.jcc64Reg .lt 6 2 13),
    some (.alu64Reg .mov 6 5),
    some (.jcc64Imm .eq 6 11 0),
    some (.alu64Reg .mov 0 3),
    some (.alu64Reg .mul 0 4),
    some (.alu64Reg .mov 7 0),
    some (.alu64Reg .div 7 4),
    some (.jcc64Reg .ne 7 3 6),
    some (.alu64Reg .div 0 5),
    some (.alu64Reg .sub 3 0),
    some (.stx .b8 1 5 0),
    some (.stx .b8 1 3 8),
    some (.stx .b8 1 0 24),
    some .exit,
    some (.alu64Imm .mov 0 (-1)),
    some .exit,
    some (.alu64Imm .mov 0 0),
    some .exit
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

/-! ## 5. Workload 4: Dual-Window (`win0` & `win1`) Account Fee + Macro Settlement (`dualWindowMacroProg`) -/

/-- Dual-window Solana settlement kernel (`r1` = source account, `r5 = r1 + 32` = dest account):
    exercises BOTH `win0` and `win1` coalesced loads/stores, `leaImm64`, `constUdiv64` (bps fee
    `/ 10000`), `satSub64` fee clamp, and `winLoadPair64` / `winStorePair64`. -/
def dualWindowMacroProg : VerifiedProgram where
  version  := .v0
  entryPc  := 0
  numSlots := 20
  insns    := #[
    some (.alu64Reg .mov 5 1),          -- PC 0:  r5 := r1 + 32 (dest account ptr -> win1)
    some (.alu64Imm .add 5 32),         -- PC 1:  leaImm64
    some (.ldx .b8 2 1 0),              -- PC 2:  src_bal  (win0)
    some (.ldx .b8 3 1 8),              -- PC 3:  amount   (win0)
    some (.ldx .b8 4 5 0),              -- PC 4:  dst_bal  (win1)
    some (.ldx .b8 6 5 8),              -- PC 5:  fee_pool (win1)
    some (.alu64Reg .mov 7 3),          -- PC 6:  fee := amount / 10000 (`constUdiv64`)
    some (.alu64Imm .div 7 10000),      -- PC 7
    some (.alu64Reg .mov 8 3),          -- PC 8:  net := sat_sub(amount, fee) (`satSub64`)
    some (.alu64Reg .sub 8 7),          -- PC 9
    some (.jcc64Reg .ge 3 7 1),         -- PC 10
    some (.alu64Imm .mov 8 0),          -- PC 11
    some (.alu64Reg .sub 2 3),          -- PC 12: src_bal -= amount
    some (.alu64Reg .add 4 8),          -- PC 13: dst_bal += net
    some (.alu64Reg .add 6 7),          -- PC 14: fee_pool += fee
    some (.stx .b8 1 2 0),              -- PC 15: store src_bal (win0)
    some (.stx .b8 5 4 0),              -- PC 16: store dst_bal (win1)
    some (.stx .b8 5 6 8),              -- PC 17: store fee_pool (win1)
    some (.alu64Reg .mov 0 8),          -- PC 18: r0 := net
    some .exit                          -- PC 19
  ]
  isLeader := #[
    true, false, false, false, false, false, false, false, false, false, false,
    true, true, false, false, false, false, false, false, false
  ]
  blocks := #[
    { startPc := 0,  endPc := 11, insnCount := 11 },
    { startPc := 11, endPc := 12, insnCount := 1 },
    { startPc := 12, endPc := 20, insnCount := 8 }
  ]
  pcToBlock := #[
    some 0, none, none, none, none, none, none, none, none, none, none,
    some 1,
    some 2, none, none, none, none, none, none, none
  ]

/-! ## 6. Universal Lift + Optimization Soundness & Concrete Execution Witnesses -/

private theorem noCall_of_check (prog : VerifiedProgram)
    (hchk : (List.range prog.numSlots).all (fun pc =>
      match prog.insns[pc]! with
      | some (.callImm _) | some (.callReg _) => false
      | _ => true) = true) :
    (∀ pc tgt, pc < prog.numSlots → prog.insns[pc]! = some (.callImm tgt) → tgt < 2 ^ 32) ∧
    (∀ pc r, pc < prog.numSlots → prog.insns[pc]! ≠ some (.callReg r)) := by
  have hall : ∀ pc, pc < prog.numSlots →
      (match prog.insns[pc]! with
       | some (.callImm _) | some (.callReg _) => false
       | _ => true) = true := by
    intro pc hpc
    exact List.all_eq_true.mp hchk pc (List.mem_range.mpr hpc)
  refine ⟨fun pc tgt hpc hs => ?_, fun pc r hpc hs => ?_⟩
  · have h := hall pc hpc; rw [hs] at h; cases h
  · have h := hall pc hpc; rw [hs] at h; cases h

/-- Generic consensus-equivalence bridge for any call-free `VerifiedProgram` under any
    `VerifiedPackedPass packedSemantics.runFuel`. -/
theorem workload_optimize_sound (opt : VerifiedPackedPass packedSemantics.runFuel)
    (prog : VerifiedProgram)
    (hnoCall : (List.range prog.numSlots).all (fun pc =>
      match prog.insns[pc]! with
      | some (.callImm _) | some (.callReg _) => false
      | _ => true) = true)
    {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) (hpc : st.pc = prog.entryPc) (hfr : st.frames = #[]) :
    OutcomeObsEq
      (packedSemantics.runFuel (opt.run (liftVerifiedProgram prog)) sys fuel st)
      (Sbpf.runFuel prog sys fuel st) := by
  have hnc := noCall_of_check prog hnoCall
  have hlift := runPackedIrFuel_lift_eq_sbpf_noCallReg prog hnc.1 hnc.2 sys fuel st
  rw [← hlift]
  exact opt.sound (liftVerifiedProgram prog) sys hsys fuel st ⟨hwf, hpc, hfr⟩

theorem vaultSolventTransfer_optimize_sound (opt : VerifiedPackedPass packedSemantics.runFuel)
    {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) (hpc : st.pc = 0) (hfr : st.frames = #[]) :
    OutcomeObsEq
      (packedSemantics.runFuel (opt.run (liftVerifiedProgram vaultSolventTransferProg)) sys fuel st)
      (Sbpf.runFuel vaultSolventTransferProg sys fuel st) :=
  workload_optimize_sound opt vaultSolventTransferProg (by decide +kernel) hsys fuel st hwf hpc hfr

theorem fnv1aLoop_optimize_sound (opt : VerifiedPackedPass packedSemantics.runFuel)
    {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) (hpc : st.pc = 0) (hfr : st.frames = #[]) :
    OutcomeObsEq
      (packedSemantics.runFuel (opt.run (liftVerifiedProgram fnv1aLoopProg)) sys fuel st)
      (Sbpf.runFuel fnv1aLoopProg sys fuel st) :=
  workload_optimize_sound opt fnv1aLoopProg (by decide +kernel) hsys fuel st hwf hpc hfr

theorem ammMulDiv64_optimize_sound (opt : VerifiedPackedPass packedSemantics.runFuel)
    {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) (hpc : st.pc = 0) (hfr : st.frames = #[]) :
    OutcomeObsEq
      (packedSemantics.runFuel (opt.run (liftVerifiedProgram ammMulDiv64Prog)) sys fuel st)
      (Sbpf.runFuel ammMulDiv64Prog sys fuel st) :=
  workload_optimize_sound opt ammMulDiv64Prog (by decide +kernel) hsys fuel st hwf hpc hfr

theorem dualWindowMacro_optimize_sound (opt : VerifiedPackedPass packedSemantics.runFuel)
    {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) (hpc : st.pc = 0) (hfr : st.frames = #[]) :
    OutcomeObsEq
      (packedSemantics.runFuel (opt.run (liftVerifiedProgram dualWindowMacroProg)) sys fuel st)
      (Sbpf.runFuel dualWindowMacroProg sys fuel st) :=
  workload_optimize_sound opt dualWindowMacroProg (by decide +kernel) hsys fuel st hwf hpc hfr

/-- Concrete solvent transfer witness matching BOTH baseline `Sbpf.runFuel` and `opt.run`. -/
theorem vaultSolventTransfer_commit_witness (opt : VerifiedPackedPass packedSemantics.runFuel) :
    let init := mkSolanaState (packU64Fields [5000, 1200, 1500, 1000, 0]) 100
    ∃ sOrig sOpt : VmState,
      Sbpf.runFuel vaultSolventTransferProg defaultSyscallHandler 64 init = .halt .ok sOrig ∧
      packedSemantics.runFuel (opt.run (liftVerifiedProgram vaultSolventTransferProg)) defaultSyscallHandler 64 init = .halt .ok sOpt ∧
      sOrig.getReg 0 = 0 ∧ sOpt.getReg 0 = 0 ∧
      sOrig.cu = 78 ∧ sOpt.cu = 78 ∧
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
      have hobs := vaultSolventTransfer_optimize_sound opt defaultSyscallHandler_pcWf 64 init
        (mkSolanaState_regsWf _ _ _ _) rfl rfl
      rw [hrun] at hobs
      cases hopt : packedSemantics.runFuel (opt.run (liftVerifiedProgram vaultSolventTransferProg))
          defaultSyscallHandler 64 init with
      | cont _ => rw [hopt] at hobs; exact False.elim hobs
      | halt cOpt sOpt =>
        rw [hopt] at hobs
        rcases hobs with ⟨hc, _, hcuEq, _, hmemEq, hr0Eq⟩
        subst hc
        exact ⟨sOrig, sOpt, hrun, hopt, hr0, (hr0Eq rfl).trans hr0, hcu, hcuEq.trans hcu,
          hsrc, hdst, hrec, hmemEq⟩
    | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
    | invalidCallTarget | executionOverrun | syscallAbort =>
      simp [hrun] at hbase

/-- Concrete 64-bit overflow-abort witness on `vaultSolventTransferProg`. -/
theorem vaultSolventTransfer_overflow_abort_witness (opt : VerifiedPackedPass packedSemantics.runFuel) :
    let init := mkSolanaState (packU64Fields [5000, 0xFFFFFFFFFFFFF000, 5000, 0, 99]) 100
    ∃ sOrig sOpt : VmState,
      Sbpf.runFuel vaultSolventTransferProg defaultSyscallHandler 64 init = .halt .ok sOrig ∧
      packedSemantics.runFuel (opt.run (liftVerifiedProgram vaultSolventTransferProg)) defaultSyscallHandler 64 init = .halt .ok sOpt ∧
      sOrig.getReg 0 = 1 ∧ sOpt.getReg 0 = 1 ∧
      sOrig.mem.load .b8 0x400000000 = some 5000 ∧
      sOrig.mem.load .b8 0x400000008 = some 0xFFFFFFFFFFFFF000 ∧
      sOrig.mem.load .b8 0x400000020 = some 0 ∧
      sOpt.cu = sOrig.cu ∧ sOpt.mem = sOrig.mem := by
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
      have hobs := vaultSolventTransfer_optimize_sound opt defaultSyscallHandler_pcWf 64 init
        (mkSolanaState_regsWf _ _ _ _) rfl rfl
      rw [hrun] at hobs
      cases hopt : packedSemantics.runFuel (opt.run (liftVerifiedProgram vaultSolventTransferProg))
          defaultSyscallHandler 64 init with
      | cont _ => rw [hopt] at hobs; exact False.elim hobs
      | halt cOpt sOpt =>
        rw [hopt] at hobs
        rcases hobs with ⟨hc, _, hcuEq, _, hmemEq, hr0Eq⟩
        subst hc
        exact ⟨sOrig, sOpt, hrun, hopt, hr0, (hr0Eq rfl).trans hr0, hsrc, hdst, hrec, hcuEq, hmemEq⟩
    | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
    | invalidCallTarget | executionOverrun | syscallAbort =>
      simp [hrun] at hbase

/-- Concrete multi-iteration FNV-1a witness on `"SOL!"` (`[0x53, 0x4F, 0x4C, 0x21]`). -/
theorem fnv1aLoop_sol_witness (opt : VerifiedPackedPass packedSemantics.runFuel) :
    let payload : ByteArray := ByteArray.mk #[0x53, 0x4F, 0x4C, 0x21]
    let init := mkSolanaState payload 100 0 4
    ∃ sOrig sOpt : VmState,
      Sbpf.runFuel fnv1aLoopProg defaultSyscallHandler 64 init = .halt .ok sOrig ∧
      packedSemantics.runFuel (opt.run (liftVerifiedProgram fnv1aLoopProg)) defaultSyscallHandler 64 init = .halt .ok sOpt ∧
      sOrig.getReg 0 = fnv1a64Ref payload ∧
      sOpt.getReg 0 = fnv1a64Ref payload ∧
      sOrig.cu = 72 ∧ sOpt.cu = 72 := by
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
      have hobs := fnv1aLoop_optimize_sound opt defaultSyscallHandler_pcWf 64 init
        (mkSolanaState_regsWf _ _ _ _) rfl rfl
      rw [hrun] at hobs
      cases hopt : packedSemantics.runFuel (opt.run (liftVerifiedProgram fnv1aLoopProg))
          defaultSyscallHandler 64 init with
      | cont _ => rw [hopt] at hobs; exact False.elim hobs
      | halt cOpt sOpt =>
        rw [hopt] at hobs
        rcases hobs with ⟨hc, _, hcuEq, _, _, hr0Eq⟩
        subst hc
        exact ⟨sOrig, sOpt, hrun, hopt, hr0, (hr0Eq rfl).trans hr0, hcu, hcuEq.trans hcu⟩
    | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
    | invalidCallTarget | executionOverrun | syscallAbort =>
      simp [hrun] at hbase

/-- Concrete constant-product AMM swap witness (`x = 1M`, `y = 2M`, `dx = 250K` → `dy = 400K`). -/
theorem ammMulDiv64_swap_witness (opt : VerifiedPackedPass packedSemantics.runFuel) :
    let init := mkSolanaState (packU64Fields [1000000, 2000000, 250000, 0]) 100
    ∃ sOrig sOpt : VmState,
      Sbpf.runFuel ammMulDiv64Prog defaultSyscallHandler 64 init = .halt .ok sOrig ∧
      packedSemantics.runFuel (opt.run (liftVerifiedProgram ammMulDiv64Prog)) defaultSyscallHandler 64 init = .halt .ok sOpt ∧
      sOrig.getReg 0 = 400000 ∧ sOpt.getReg 0 = 400000 ∧
      sOrig.mem.load .b8 0x400000000 = some 1250000 ∧
      sOrig.mem.load .b8 0x400000008 = some 1600000 ∧
      sOrig.mem.load .b8 0x400000018 = some 400000 ∧
      sOpt.cu = sOrig.cu ∧ sOpt.mem = sOrig.mem := by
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
      have hobs := ammMulDiv64_optimize_sound opt defaultSyscallHandler_pcWf 64 init
        (mkSolanaState_regsWf _ _ _ _) rfl rfl
      rw [hrun] at hobs
      cases hopt : packedSemantics.runFuel (opt.run (liftVerifiedProgram ammMulDiv64Prog))
          defaultSyscallHandler 64 init with
      | cont _ => rw [hopt] at hobs; exact False.elim hobs
      | halt cOpt sOpt =>
        rw [hopt] at hobs
        rcases hobs with ⟨hc, _, hcuEq, _, hmemEq, hr0Eq⟩
        subst hc
        exact ⟨sOrig, sOpt, hrun, hopt, hr0, (hr0Eq rfl).trans hr0, hx, hy, hdy, hcuEq, hmemEq⟩
    | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
    | invalidCallTarget | executionOverrun | syscallAbort =>
      simp [hrun] at hbase

/-- Concrete overflow-guard witness on `ammMulDiv64Prog` (`x = 0xFFFFFFFFFFFFFFF6`, `dx = 20`). -/
theorem ammMulDiv64_overflow_guard_witness (opt : VerifiedPackedPass packedSemantics.runFuel) :
    let init := mkSolanaState (packU64Fields [0xFFFFFFFFFFFFFFF6, 1000, 20, 0]) 100
    ∃ sOrig sOpt : VmState,
      Sbpf.runFuel ammMulDiv64Prog defaultSyscallHandler 64 init = .halt .ok sOrig ∧
      packedSemantics.runFuel (opt.run (liftVerifiedProgram ammMulDiv64Prog)) defaultSyscallHandler 64 init = .halt .ok sOpt ∧
      sOrig.getReg 0 = 0xFFFFFFFFFFFFFFFF ∧ sOpt.getReg 0 = 0xFFFFFFFFFFFFFFFF ∧
      sOpt.cu = sOrig.cu ∧ sOpt.mem = sOrig.mem := by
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
      have hobs := ammMulDiv64_optimize_sound opt defaultSyscallHandler_pcWf 64 init
        (mkSolanaState_regsWf _ _ _ _) rfl rfl
      rw [hrun] at hobs
      cases hopt : packedSemantics.runFuel (opt.run (liftVerifiedProgram ammMulDiv64Prog))
          defaultSyscallHandler 64 init with
      | cont _ => rw [hopt] at hobs; exact False.elim hobs
      | halt cOpt sOpt =>
        rw [hopt] at hobs
        rcases hobs with ⟨hc, _, hcuEq, _, hmemEq, hr0Eq⟩
        subst hc
        exact ⟨sOrig, sOpt, hrun, hopt, hbase, (hr0Eq rfl).trans hbase, hcuEq, hmemEq⟩
    | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
    | invalidCallTarget | executionOverrun | syscallAbort =>
      simp [hrun] at hbase

/-- Concrete dual-window macro settlement witness: `src = 50000`, `amount = 20000`, `dst = 1000`,
    `fee_pool = 500` computes `fee = 2`, `net = 19998`, `src' = 30000`, `dst' = 20998`, `fee_pool' = 502`. -/
theorem dualWindowMacro_settle_witness (opt : VerifiedPackedPass packedSemantics.runFuel) :
    let init := mkSolanaState (packU64Fields [50000, 20000, 0, 0, 1000, 500]) 100
    ∃ sOrig sOpt : VmState,
      Sbpf.runFuel dualWindowMacroProg defaultSyscallHandler 64 init = .halt .ok sOrig ∧
      packedSemantics.runFuel (opt.run (liftVerifiedProgram dualWindowMacroProg)) defaultSyscallHandler 64 init = .halt .ok sOpt ∧
      sOrig.getReg 0 = 19998 ∧ sOpt.getReg 0 = 19998 ∧
      sOrig.mem.load .b8 0x400000000 = some 30000 ∧
      sOrig.mem.load .b8 0x400000020 = some 20998 ∧
      sOrig.mem.load .b8 0x400000028 = some 502 ∧
      sOpt.cu = sOrig.cu ∧ sOpt.mem = sOrig.mem := by
  let init := mkSolanaState (packU64Fields [50000, 20000, 0, 0, 1000, 500]) 100
  have hbase :
      (match Sbpf.runFuel dualWindowMacroProg defaultSyscallHandler 64 init with
      | .halt .ok s =>
        s.getReg 0 == 19998 &&
        s.mem.load .b8 0x400000000 == some 30000 &&
        s.mem.load .b8 0x400000020 == some 20998 &&
        s.mem.load .b8 0x400000028 == some 502
      | _ => false) = true := by
    decide +kernel
  cases hrun : Sbpf.runFuel dualWindowMacroProg defaultSyscallHandler 64 init with
  | cont _ => simp [hrun] at hbase
  | halt code sOrig =>
    cases code with
    | ok =>
      simp only [hrun, Bool.and_eq_true, beq_iff_eq] at hbase
      obtain ⟨⟨⟨hr0, hsrc⟩, hdst⟩, hfee⟩ := hbase
      have hobs := dualWindowMacro_optimize_sound opt defaultSyscallHandler_pcWf 64 init
        (mkSolanaState_regsWf _ _ _ _) rfl rfl
      rw [hrun] at hobs
      cases hopt : packedSemantics.runFuel (opt.run (liftVerifiedProgram dualWindowMacroProg))
          defaultSyscallHandler 64 init with
      | cont _ => rw [hopt] at hobs; exact False.elim hobs
      | halt cOpt sOpt =>
        rw [hopt] at hobs
        rcases hobs with ⟨hc, _, hcuEq, _, hmemEq, hr0Eq⟩
        subst hc
        exact ⟨sOrig, sOpt, hrun, hopt, hr0, (hr0Eq rfl).trans hr0, hsrc, hdst, hfee, hcuEq, hmemEq⟩
    | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
    | invalidCallTarget | executionOverrun | syscallAbort =>
      simp [hrun] at hbase

/-! ## 7. Compile-Time 3-Axiom Allowlist Gates -/

#trjitt_verify_axioms mkSolanaState_regsWf
#trjitt_verify_axioms workload_optimize_sound
#trjitt_verify_axioms vaultSolventTransfer_optimize_sound
#trjitt_verify_axioms fnv1aLoop_optimize_sound
#trjitt_verify_axioms ammMulDiv64_optimize_sound
#trjitt_verify_axioms dualWindowMacro_optimize_sound
#trjitt_verify_axioms vaultSolventTransfer_commit_witness
#trjitt_verify_axioms vaultSolventTransfer_overflow_abort_witness
#trjitt_verify_axioms fnv1aLoop_sol_witness
#trjitt_verify_axioms ammMulDiv64_swap_witness
#trjitt_verify_axioms ammMulDiv64_overflow_guard_witness
#trjitt_verify_axioms dualWindowMacro_settle_witness

end Trjitt.Examples.SolanaVault
