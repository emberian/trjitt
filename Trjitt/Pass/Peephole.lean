/-
  Trjitt.Pass.Peephole
  Universal (`∀ prog`) Peephole Optimization Pass:
  1. Identity ALU64 & Endian Elimination → `IrOp.nop 1` (preserving exact Solana CU metering!).
  2. Dead-Temp `[mov/alu dst ..., jcc dst ...]` → `IrOp.fusedCmpBranch` (2 CU, slot-preserving,
     never breaking jump targets or indirect `callReg` targets!).

  Verified universally for ALL sBPF v0..v3 programs (`∀ prog sys fuel st`) using
  `trjitt_dead_reg` and `trjitt_ir_sim` from `Trjitt.Tactics.PassSim`.
  Zero `sorry`, zero `bv_decide`, zero `native_decide` — strictly standard Lean axioms.
-/

import Trjitt.Pass.Ir
import Trjitt.Tactics.PassSim

namespace Trjitt.Pass.Peephole

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Tactics.PassSim

/-! ### 1. Identity ALU64 & Endian Elimination (`elimIdentities`) -/

/-- Check whether an sBPF instruction is a pure 1-slot register identity (zero mutation,
    zero possibility of faulting, exact 1 CU cost) under sBPF version `ver`. -/
def isIdentityInsn (ver : Version) : Insn → Bool
  | .alu64Imm .add _ imm   => imm == 0
  | .alu64Imm .sub _ imm   => !ver.swapSubImm && imm == 0
  | .alu64Imm .or _ imm    => imm == 0
  | .alu64Imm .xor _ imm   => imm == 0
  | .alu64Imm .lsh _ imm   => imm == 0
  | .alu64Imm .rsh _ imm   => imm == 0
  | .alu64Imm .arsh _ imm  => imm == 0
  | .alu64Imm .hor64 _ imm => imm == 0
  | .alu64Imm .mul _ imm   => imm == 1
  | .alu64Imm .and _ imm   => imm == (-1 : Int32)
  | .alu64Reg .mov dst src => dst == src
  | .endian .le64 _        => true
  | _                      => false

/-- Replace identity instructions with `IrOp.nop 1` (exact 1 CU, zero register mutation). -/
def elimIdentityOp (ver : Version) : IrOp → IrOp
  | .sbpf insn => if isIdentityInsn ver insn then .nop 1 else .sbpf insn
  | op         => op

/-- Pure total identity-ALU elimination pass over an `IrProg`. -/
def elimIdentities (prog : IrProg) : IrProg :=
  { prog with ops := prog.ops.map (Option.map (elimIdentityOp prog.version)) }

/-! #### Pure-Kernel 64-bit Algebraic Identity Lemmas (Zero `bv_decide`) -/

private theorem sext32To64_zero : sext32To64 0 = 0 := by decide
private theorem sext32To64_one : sext32To64 1 = 1 := by decide
private theorem sext32To64_neg_one : sext32To64 (-1 : Int32) = 0xFFFFFFFFFFFFFFFF := by decide

private theorem u64_add_zero (a : UInt64) : a + 0 = a := by
  apply UInt64.eq_of_toBitVec_eq; simp

private theorem u64_sub_zero (a : UInt64) : a - 0 = a := by
  apply UInt64.eq_of_toBitVec_eq; simp

private theorem u64_mul_one (a : UInt64) : a * 1 = a := by
  apply UInt64.eq_of_toBitVec_eq; simp

private theorem u64_or_zero (a : UInt64) : a ||| 0 = a := by
  apply UInt64.eq_of_toBitVec_eq; simp

private theorem u64_xor_zero (a : UInt64) : a ^^^ 0 = a := by
  apply UInt64.eq_of_toBitVec_eq; simp

private theorem u64_and_allOnes (a : UInt64) : a &&& 0xFFFFFFFFFFFFFFFF = a := by
  apply UInt64.eq_of_toBitVec_eq
  change a.toBitVec &&& BitVec.allOnes 64 = a.toBitVec
  exact BitVec.and_allOnes

private theorem u64_shl_zero (a : UInt64) : a <<< (0 &&& 63) = a := by
  apply UInt64.eq_of_toBitVec_eq
  change a.toBitVec <<< 0 = a.toBitVec
  simp

private theorem u64_shr_zero (a : UInt64) : a >>> (0 &&& 63) = a := by
  apply UInt64.eq_of_toBitVec_eq
  change a.toBitVec >>> 0 = a.toBitVec
  simp

private theorem arsh64_zero (a : UInt64) : arsh64 a 0 = a := by
  unfold arsh64
  have h0 : ((0 : UInt64) &&& 63).toNat = 0 := by decide
  simp only [h0, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  apply UInt64.eq_of_toBitVec_eq
  change a.toBitVec >>> 0 = a.toBitVec
  simp

private theorem hor64_zero (a : UInt64) : a ||| ((zext32 0) <<< 32) = a := by
  have hz : (zext32 0) <<< 32 = (0 : UInt64) := by decide
  rw [hz]
  exact u64_or_zero a

private theorem int64_ofInt_one : Int64.ofInt (1 : Nat) = (1 : Int64) := by decide

private theorem array_map_get_bang_opt {α β : Type} (arr : Array (Option α)) (f : α → β) (i : Nat) :
    (arr.map (Option.map f))[i]! = Option.map f (arr[i]!) := by
  by_cases hi : i < arr.size
  · have hi' : i < (arr.map (Option.map f)).size := by simp [hi]
    rw [getElem!_pos _ i hi', getElem!_pos _ i hi, Array.getElem_map]
  · have hi' : ¬ i < (arr.map (Option.map f)).size := by simp [hi]
    rw [getElem!_neg _ i hi', getElem!_neg _ i hi]
    rfl

/-- Single-step exact bisimulation for `elimIdentities`. -/
theorem elimIdentities_sameVmStep (prog : IrProg) (sys : SyscallHandler) :
    SameVmStep (elimIdentities prog) prog sys := by
  have hnone : ∀ pc : Nat, (elimIdentities prog).ops[pc]!.isNone = prog.ops[pc]!.isNone := by
    intro pc; simp [elimIdentities, array_map_get_bang_opt]
  intro st1 st2 hv1 hv2 hvm
  cases hcur : prog.ops[st1.vm.pc]! with
  | none =>
    exact stepIr_same_op_eq (prog1 := elimIdentities prog) (prog2 := prog) sys rfl rfl hnone hv1 hv2 hvm
      (by simp [elimIdentities, array_map_get_bang_opt, ← hvm, hcur])
  | some op =>
    cases op with
    | sbpf insn =>
      by_cases hid : isIdentityInsn prog.version insn = true
      · cases st1 with | mk vm1 win1 swin1 =>
        cases st2 with | mk vm2 win2 swin2 =>
        simp only at hvm hcur; subst hvm
        unfold stepIr
        by_cases hcu : vm1.cu ≤ 0
        · simp [hcu]
        · by_cases hpc : vm1.pc ≥ prog.numSlots
          · simp [elimIdentities, hcu, hpc]
          · simp only [elimIdentities, hcu, hpc, ↓reduceIte, array_map_get_bang_opt, hcur,
              Option.map_some, elimIdentityOp, hid, stepSbpfIr, int64_ofInt_one]
            cases insn with
            | alu64Imm aop dst imm =>
              cases aop <;> simp [isIdentityInsn] at hid
              · subst hid
                simp [evalAlu64, sext32To64_zero, u64_add_zero, IrState.setReg,
                  vmState_setReg_getReg_self, Insn.slots]
              · obtain ⟨hns, rfl⟩ := hid
                simp [evalAlu64, hns, sext32To64_zero, u64_sub_zero, IrState.setReg,
                  vmState_setReg_getReg_self, Insn.slots]
              · subst hid
                simp [evalAlu64, sext32To64_one, u64_mul_one, IrState.setReg,
                  vmState_setReg_getReg_self, Insn.slots]
              · subst hid
                simp [evalAlu64, sext32To64_zero, u64_or_zero, IrState.setReg,
                  vmState_setReg_getReg_self, Insn.slots]
              · subst hid
                simp [evalAlu64, sext32To64_neg_one, u64_and_allOnes, IrState.setReg,
                  vmState_setReg_getReg_self, Insn.slots]
              · subst hid
                simp [evalAlu64, sext32To64_zero, u64_shl_zero, IrState.setReg,
                  vmState_setReg_getReg_self, Insn.slots]
              · subst hid
                simp [evalAlu64, sext32To64_zero, u64_shr_zero, IrState.setReg,
                  vmState_setReg_getReg_self, Insn.slots]
              · subst hid
                simp [evalAlu64, sext32To64_zero, u64_xor_zero, IrState.setReg,
                  vmState_setReg_getReg_self, Insn.slots]
              · subst hid
                simp [evalAlu64, sext32To64_zero, arsh64_zero, IrState.setReg,
                  vmState_setReg_getReg_self, Insn.slots]
              · subst hid
                simp [evalAlu64, sext32To64_zero, hor64_zero, IrState.setReg,
                  vmState_setReg_getReg_self, Insn.slots]
            | alu64Reg aop dst src =>
              cases aop <;> simp [isIdentityInsn] at hid
              subst hid
              simp [evalAlu64, IrState.setReg, vmState_setReg_getReg_self, Insn.slots]
            | endian k dst =>
              cases k <;> simp [isIdentityInsn] at hid
              simp [evalEndian, IrState.setReg, vmState_setReg_getReg_self, Insn.slots]
            | _ => simp [isIdentityInsn] at hid
      · exact stepIr_same_op_eq (prog1 := elimIdentities prog) (prog2 := prog) sys rfl rfl hnone hv1 hv2 hvm
          (by simp [elimIdentities, array_map_get_bang_opt, ← hvm, hcur, elimIdentityOp, hid])
    | _ =>
      exact stepIr_same_op_eq (prog1 := elimIdentities prog) (prog2 := prog) sys rfl rfl hnone hv1 hv2 hvm
        (by simp [elimIdentities, array_map_get_bang_opt, ← hvm, hcur, elimIdentityOp])

/-- **Universal Exact Soundness of Identity ALU Elimination:**
    Replacing identity ALU64/endian ops with `IrOp.nop 1` preserves `runIrFuel` bit-for-bit! -/
theorem elimIdentities_exact (prog : IrProg) (sys : SyscallHandler)
    (fuel : Nat) (st : VmState) :
    runIrFuel (elimIdentities prog) sys fuel st = runIrFuel prog sys fuel st :=
  runIrFuel_eq_of_sameVmStep (elimIdentities_sameVmStep prog sys) fuel st

/-! ### 2. Sound Dead-Register Liveness Analyzer (`regDeadAt`) -/

/-- Conservative register-read predicate on `FusedBranch`. -/
def fusedBranchReadsReg (fb : FusedBranch) (d : Reg) : Bool :=
  match fb with
  | .movJcc64Imm _ src _ _ _       => src == d
  | .movJcc64Reg _ lhs rhs _ _     => lhs == d || rhs == d
  | .movJcc32Imm _ src _ _ _       => src == d
  | .movJcc32Reg _ lhs rhs _ _     => lhs == d || rhs == d
  | .aluImmJcc64Imm op lhs _ _ _ _ _ => op != .mov && lhs == d
  | .aluRegJcc64Imm op lhs rhs _ _ _ _ => (op != .mov && lhs == d) || rhs == d
  | .aluImmJcc64Reg op lhs _ _ rhs _ _ => (op != .mov && lhs == d) || rhs == d
  | .aluRegJcc64Reg op lhs rhs1 _ rhs2 _ _ => (op != .mov && lhs == d) || rhs1 == d || rhs2 == d

/-- Successor PCs of a `FusedBranch`. -/
def fusedBranchSuccs : FusedBranch → List Nat
  | .movJcc64Imm _ _ tgt ft _       => [tgt, ft]
  | .movJcc64Reg _ _ _ tgt ft       => [tgt, ft]
  | .movJcc32Imm _ _ tgt ft _       => [tgt, ft]
  | .movJcc32Reg _ _ _ tgt ft       => [tgt, ft]
  | .aluImmJcc64Imm _ _ _ _ tgt ft _ => [tgt, ft]
  | .aluRegJcc64Imm _ _ _ _ tgt ft _ => [tgt, ft]
  | .aluImmJcc64Reg _ _ _ _ _ tgt ft => [tgt, ft]
  | .aluRegJcc64Reg _ _ _ _ _ tgt ft => [tgt, ft]

/-- Whether `d` is an sBPF callee-saved register (`r6..r9`), restored from `CallFrame` on
    internal `exit` and unobservable on top-level `.halt .ok` (which returns `r0`). -/
@[inline] def isCalleeSaved (d : Reg) : Bool :=
  d == 6 || d == 7 || d == 8 || d == 9

/-- Conservative register-read predicate on `FastMemOp`. -/
def fastMemReadsReg (body : FastMemOp) (d : Reg) : Bool :=
  match body with
  | .load _ _ base _     => base == d
  | .storeReg _ base src _ => base == d || src == d
  | .storeImm _ base _ _ => base == d

/-- Conservative register-read predicate on canonical sBPF instructions (flat 1-level match). -/
def insnReadsReg (insn : Insn) (d : Reg) : Bool :=
  match insn with
  | .alu64Imm op dst _       => op != .mov && dst == d
  | .alu64Reg op dst src     => (op != .mov && dst == d) || src == d
  | .alu32Imm op dst _       => op != .mov && dst == d
  | .alu32Reg op dst src     => (op != .mov && dst == d) || src == d
  | .endian _ dst            => dst == d
  | .lddw _ _                => false
  | .ldx _ _ src _           => src == d
  | .stx _ dst src _         => dst == d || src == d
  | .stImm _ dst _ _         => dst == d
  | .ja _                    => false
  | .jcc64Imm _ dst _ _      => dst == d
  | .jcc64Reg _ dst src _    => dst == d || src == d
  | .jcc32Imm _ dst _ _      => dst == d
  | .jcc32Reg _ dst src _    => dst == d || src == d
  | .callImm _               => true
  | .callSyscall _           => true
  | .callReg _               => true
  | .exit                    => !isCalleeSaved d

/-- Conservative register-read predicate on `IrOp`: returns `true` whenever `op` may inspect `d`. -/
def opReadsReg (op : IrOp) (d : Reg) : Bool :=
  match op with
  | .sbpf insn                 => insnReadsReg insn d
  | .nop _                     => false
  | .fusedCmpBranch fb _       => fusedBranchReadsReg fb d
  | .checkedWindow base _ _ _ body => base == d || fastMemReadsReg body d
  | .fastMemLoad _ _ base _    => base == d
  | .fastMemStoreReg _ base src _ => base == d || src == d
  | .fastMemStoreImm _ base _ _ => base == d
  | .frameBump _ _ _ _         => d == 10
  | .fastStackLoad _ _ _       => d == 10
  | .fastStackStoreReg _ src _ => d == 10 || src == d
  | .fastStackStoreImm _ _ _   => d == 10

/-- Definite register-kill predicate on canonical sBPF instructions (flat 1-level match). -/
def insnKillsReg (insn : Insn) (d : Reg) : Bool :=
  match insn with
  | .alu64Imm aop dst _   => aop == .mov && dst == d
  | .alu64Reg aop dst src => aop == .mov && dst == d && src != d
  | .alu32Imm aop dst _   => aop == .mov && dst == d
  | .alu32Reg aop dst src => aop == .mov && dst == d && src != d
  | .lddw dst _           => dst == d
  | .ldx _ dst src _      => dst == d && src != d
  | .exit                 => isCalleeSaved d
  | .endian _ _ | .stx _ _ _ _ | .stImm _ _ _ _ | .ja _
  | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .callImm _ | .callSyscall _ | .callReg _ => false

/-- Definite register-kill predicate on `FastMemOp` (flat 1-level match). -/
def fastMemKillsReg (body : FastMemOp) (d : Reg) : Bool :=
  match body with
  | .load _ dst b _ => dst == d && b != d
  | .storeReg _ _ _ _ | .storeImm _ _ _ _ => false

/-- Definite register-kill predicate on `IrOp`: returns `true` ONLY when executing `op`
    unconditionally overwrites `d` (or discards callee-saved `d ∈ {6..9}` at `exit`)
    restoring exact equality `VmState` on continuation and `OutcomeObsEq` on halt! -/
def opKillsReg (op : IrOp) (d : Reg) : Bool :=
  match op with
  | .sbpf insn => insnKillsReg insn d
  | .checkedWindow base _ _ _ body => base != d && fastMemKillsReg body d
  | .fastMemLoad _ dst base _ => dst == d && base != d
  | .fastStackLoad _ dst _    => dst == d && d != 10
  | .nop _ | .fusedCmpBranch _ _ | .fastMemStoreReg _ _ _ _ | .fastMemStoreImm _ _ _ _
  | .frameBump _ _ _ _ | .fastStackStoreReg _ _ _ | .fastStackStoreImm _ _ _ => false

/-- Static successor PCs for canonical sBPF instructions (flat 1-level match). -/
def insnSuccPcs (insn : Insn) (pc : Nat) : Option (List Nat) :=
  match insn with
  | .lddw _ _ => some [pc + 2]
  | .ja off   => some [jumpTargetPc pc off]
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
  | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off => some [jumpTargetPc pc off, pc + 1]
  | .callImm _ | .callSyscall _ | .callReg _ | .exit => none
  | .alu64Imm _ _ _ | .alu64Reg _ _ _ | .alu32Imm _ _ _ | .alu32Reg _ _ _
  | .endian _ _ | .ldx _ _ _ _ | .stx _ _ _ _ | .stImm _ _ _ _ => some [pc + 1]

/-- Static successor PCs for non-call/exit `IrOp`s (returns `none` at call/exit boundaries). -/
def opSuccPcs (op : IrOp) (pc : Nat) : Option (List Nat) :=
  match op with
  | .sbpf insn           => insnSuccPcs insn pc
  | .fusedCmpBranch fb _ => some (fusedBranchSuccs fb)
  | .nop _ | .checkedWindow _ _ _ _ _ | .fastMemLoad _ _ _ _ | .fastMemStoreReg _ _ _ _
  | .fastMemStoreImm _ _ _ _ | .frameBump _ _ _ _ | .fastStackLoad _ _ _
  | .fastStackStoreReg _ _ _ | .fastStackStoreImm _ _ _ => some [pc + 1]

/-- Bounded-depth CFG dead-register analyzer (pure total recursion on `depth`).
    If `regDeadAt ops d depth pc = true`, then along EVERY path from `pc`, `d` is
    overwritten (or discarded at `exit` for `r6..r9`) BEFORE `d` is ever read and
    BEFORE any call, syscall, or top-level return of `r0`! -/
def regDeadAt (ops : Array (Option IrOp)) (d : Reg) : Nat → Nat → Bool
  | 0, _ => false
  | depth + 1, pc =>
    match ops[pc]! with
    | none => false
    | some op =>
      if opReadsReg op d then false
      else if opKillsReg op d then true
      else
        match opSuccPcs op pc with
        | none => false
        | some succs => succs.all (fun p' => regDeadAt ops d depth p')

/-! ### 3. Dead-Temp `CmpBranch` Fusion (`tryFuseAt` & `fuseCmpBranch`) -/

/-- Default lookahead depth for CFG dead-register verification. -/
abbrev deadCheckDepth : Nat := 32

/-- Flat canonical instruction-pair fusion helper. -/
def tryFuseSbpfPair (ops : Array (Option IrOp)) (idx : Nat) (insn0 insn1 : Insn) :
    Option (Reg × FusedBranch) :=
  let deadBoth (d : Reg) (off : Int16) : Bool :=
    let tgt := jumpTargetPc (idx + 1) off
    d < 11 && regDeadAt ops d deadCheckDepth tgt && regDeadAt ops d deadCheckDepth (idx + 2)
  match insn0 with
  | .alu64Reg aop dst src =>
    if aop == .mov then
      match insn1 with
      | .jcc64Imm cond jdst off imm =>
        if jdst == dst && src != dst && deadBoth dst off then
          some (dst, .movJcc64Imm cond src (jumpTargetPc (idx + 1) off) (idx + 2) imm)
        else none
      | .jcc64Reg cond jdst rhs off =>
        if jdst == dst && src != dst && rhs != dst && deadBoth dst off then
          some (dst, .movJcc64Reg cond src rhs (jumpTargetPc (idx + 1) off) (idx + 2))
        else none
      | .jcc32Imm cond jdst off imm =>
        if jdst == dst && src != dst && deadBoth dst off then
          some (dst, .movJcc32Imm cond src (jumpTargetPc (idx + 1) off) (idx + 2) imm)
        else none
      | .jcc32Reg cond jdst rhs off =>
        if jdst == dst && src != dst && rhs != dst && deadBoth dst off then
          some (dst, .movJcc32Reg cond src rhs (jumpTargetPc (idx + 1) off) (idx + 2))
        else none
      | _ => none
    else
      match insn1 with
      | .jcc64Imm cond jdst off cmpImm =>
        if isTotalAlu64 aop && jdst == dst && deadBoth dst off then
          some (dst, .aluRegJcc64Imm aop dst src cond (jumpTargetPc (idx + 1) off) (idx + 2) cmpImm)
        else none
      | .jcc64Reg cond jdst rhs off =>
        if isTotalAlu64 aop && jdst == dst && rhs != dst && deadBoth dst off then
          some (dst, .aluRegJcc64Reg aop dst src cond rhs (jumpTargetPc (idx + 1) off) (idx + 2))
        else none
      | _ => none
  | .alu64Imm aop dst aluImm =>
    match insn1 with
    | .jcc64Imm cond jdst off cmpImm =>
      if isTotalAlu64 aop && jdst == dst && deadBoth dst off then
        some (dst, .aluImmJcc64Imm aop dst aluImm cond (jumpTargetPc (idx + 1) off) (idx + 2) cmpImm)
      else none
    | .jcc64Reg cond jdst rhs off =>
      if isTotalAlu64 aop && jdst == dst && rhs != dst && deadBoth dst off then
        some (dst, .aluImmJcc64Reg aop dst aluImm cond rhs (jumpTargetPc (idx + 1) off) (idx + 2))
      else none
    | _ => none
  | _ => none

/-- Attempt to fuse `[op0, op1]` at `(idx, idx + 1)` into a single 2-CU `IrOp.fusedCmpBranch`
    when `dst < 11` (architectural sBPF register) is provably dead on BOTH branch targets
    (`target` and `idx + 2`).
    Slot `idx + 1` is preserved verbatim so external jumps and indirect `callReg` targeting
    `idx + 1` remain 100% sound without any extra preconditions! -/
def tryFusePair (ops : Array (Option IrOp)) (idx : Nat) (op0 op1 : IrOp) : Option (Reg × FusedBranch) :=
  match op0 with
  | .sbpf insn0 =>
    match op1 with
    | .sbpf insn1 => tryFuseSbpfPair ops idx insn0 insn1
    | _ => none
  | _ => none

/-- Single-site fusion rewrite at `idx`. -/
def tryFuseAt (prog : IrProg) (idx : Nat) : Option IrProg :=
  if idx + 1 < prog.numSlots && idx + 1 < prog.ops.size then
    match prog.ops[idx]!, prog.ops[idx + 1]! with
    | some op0, some op1 =>
      match tryFusePair prog.ops idx op0 op1 with
      | some (_, fb) =>
        some { prog with ops := prog.ops.set! idx (some (.fusedCmpBranch fb 2)) }
      | none => none
    | _, _ => none
  else none

/-- Backward sweep applying `tryFuseAt` from `k - 1` down to `0` (index-preserving!). -/
def fuseCmpBranchAux : Nat → IrProg → IrProg
  | 0, prog => prog
  | k + 1, prog =>
    let prog1 := match tryFuseAt prog k with | some p' => p' | none => prog
    fuseCmpBranchAux k prog1

/-- Dead-temp `CmpBranch` fusion pass. -/
def fuseCmpBranch (prog : IrProg) : IrProg :=
  fuseCmpBranchAux prog.ops.size prog

/-- **Pass 1 (`peephole`):** Full universal peephole pass (Identity ALU elimination +
    Dead-Temp `CmpBranch` fusion). -/
def peephole (prog : IrProg) : IrProg :=
  fuseCmpBranch (elimIdentities prog)

/-- Count `(nopCount, fusedBranchCount)` emitted by `peephole`. -/
def countPeepholeOps (prog : IrProg) : Nat × Nat :=
  prog.ops.foldl (fun (ns, fs) slot =>
    match slot with
    | some (.nop _)              => (ns + 1, fs)
    | some (.fusedCmpBranch _ _) => (ns, fs + 1)
    | _                          => (ns, fs)) (0, 0)

/-! ### 4. Universal Dead-Register Simulation & Soundness Proof (`peephole_sound`) -/

private theorem aluOp_bne_mov_false {op : AluOp} (h : (op != .mov) = false) : op = .mov := by
  cases op <;> first | rfl | exact absurd h (by decide)

private theorem aluOp_beq_mov_true {op : AluOp} (h : (op == .mov) = true) : op = .mov := by
  cases op <;> first | rfl | exact absurd h (by decide)

private theorem aluOp_beq_mov_false_bne {op : AluOp} (h : (op == .mov) = false) : (op != .mov) = true := by
  cases op <;> first | exact absurd h (by decide) | decide

private theorem evalFusedBranch_mem_succs (ver : Version) (fb : FusedBranch) (vm : VmState) (tgtPc : Nat)
    (hfb : evalFusedBranch ver fb vm = some tgtPc) : tgtPc ∈ fusedBranchSuccs fb := by
  cases fb with
  | movJcc64Imm _ _ _ _ _ | movJcc64Reg _ _ _ _ _ | movJcc32Imm _ _ _ _ _ | movJcc32Reg _ _ _ _ _ =>
    simp only [evalFusedBranch, Option.some.injEq] at hfb; subst hfb
    simp only [fusedBranchSuccs]; split <;> simp
  | aluImmJcc64Imm _ _ _ _ _ _ _ | aluRegJcc64Imm _ _ _ _ _ _ _
  | aluImmJcc64Reg _ _ _ _ _ _ _ | aluRegJcc64Reg _ _ _ _ _ _ _ =>
    simp only [evalFusedBranch] at hfb
    split at hfb
    · cases hfb
    · simp only [Option.some.injEq] at hfb; subst hfb
      simp only [fusedBranchSuccs]; split <;> simp

private theorem fusedBranch_eq_of_eqExcept (ver : Version) (fb : FusedBranch) (d : Reg)
    {s1 s2 : VmState} (heq : EqExcept (· == d) s1 s2)
    (hnotr : fusedBranchReadsReg fb d = false) :
    evalFusedBranch ver fb s1 = evalFusedBranch ver fb s2 := by
  cases fb with
  | movJcc64Imm cond src tgt ft imm =>
    simp only [fusedBranchReadsReg, beq_eq_false_iff_ne] at hnotr
    simp only [evalFusedBranch, eqExcept_getReg_ne heq hnotr]
  | movJcc64Reg cond lhs rhs tgt ft =>
    simp only [fusedBranchReadsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotr
    simp only [evalFusedBranch, eqExcept_getReg_ne heq hnotr.1, eqExcept_getReg_ne heq hnotr.2]
  | movJcc32Imm cond src tgt ft imm =>
    simp only [fusedBranchReadsReg, beq_eq_false_iff_ne] at hnotr
    simp only [evalFusedBranch, eqExcept_getReg_ne heq hnotr]
  | movJcc32Reg cond lhs rhs tgt ft =>
    simp only [fusedBranchReadsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotr
    simp only [evalFusedBranch, eqExcept_getReg_ne heq hnotr.1, eqExcept_getReg_ne heq hnotr.2]
  | aluImmJcc64Imm op lhs aluImm cond tgt ft cmpImm =>
    simp only [fusedBranchReadsReg, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hnotr
    cases hnotr with
    | inl hmov => have := aluOp_bne_mov_false hmov; subst this; simp [evalFusedBranch, evalAlu64]
    | inr hne => simp only [evalFusedBranch, eqExcept_getReg_ne heq hne]
  | aluRegJcc64Imm op lhs rhs cond tgt ft cmpImm =>
    simp only [fusedBranchReadsReg, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne] at hnotr
    obtain ⟨h1, hne2⟩ := hnotr
    cases h1 with
    | inl hmov => have := aluOp_bne_mov_false hmov; subst this; simp only [evalFusedBranch, evalAlu64, eqExcept_getReg_ne heq hne2]
    | inr hne1 => simp only [evalFusedBranch, eqExcept_getReg_ne heq hne1, eqExcept_getReg_ne heq hne2]
  | aluImmJcc64Reg op lhs aluImm cond rhs tgt ft =>
    simp only [fusedBranchReadsReg, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne] at hnotr
    obtain ⟨h1, hne2⟩ := hnotr
    cases h1 with
    | inl hmov => have := aluOp_bne_mov_false hmov; subst this; simp only [evalFusedBranch, evalAlu64, eqExcept_getReg_ne heq hne2]
    | inr hne1 => simp only [evalFusedBranch, eqExcept_getReg_ne heq hne1, eqExcept_getReg_ne heq hne2]
  | aluRegJcc64Reg op lhs rhs1 cond rhs2 tgt ft =>
    simp only [fusedBranchReadsReg, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne] at hnotr
    obtain ⟨⟨h1, hne2⟩, hne3⟩ := hnotr
    cases h1 with
    | inl hmov =>
      have := aluOp_bne_mov_false hmov; subst this
      simp only [evalFusedBranch, evalAlu64, eqExcept_getReg_ne heq hne2, eqExcept_getReg_ne heq hne3]
    | inr hne1 =>
      simp only [evalFusedBranch, eqExcept_getReg_ne heq hne1, eqExcept_getReg_ne heq hne2, eqExcept_getReg_ne heq hne3]

/-- Helper (kill case): when `opKillsReg op d = true`, stepping `op` on two `EqExcept (· == d)`
    valid states either halts with `OutcomeObsEq` or restores EXACT `VmState` equality! -/
private theorem stepIr_eqExcept_kill (prog1 prog2 : IrProg) (sys : SyscallHandler)
    (d : Reg) (op : IrOp)
    (hver : prog1.version = prog2.version)
    (hslots : prog1.numSlots = prog2.numSlots)
    {st1 st2 : IrState} (hv1 : IrStateValid st1) (hv2 : IrStateValid st2)
    (heq : EqExcept (· == d) st1.vm st2.vm)
    (hop1 : prog1.ops[st1.vm.pc]! = some op)
    (hop2 : prog2.ops[st2.vm.pc]! = some op)
    (hkill : opKillsReg op d = true) :
    match stepIr prog1 sys st1, stepIr prog2 sys st2 with
    | .halt c1 vm1, .halt c2 vm2 => OutcomeObsEq (.halt c1 vm1) (.halt c2 vm2)
    | .cont st1',   .cont st2'   => st1'.vm = st2'.vm
    | _,            _            => False := by
  have hpc_eq : st1.vm.pc = st2.vm.pc := heq.1
  have hcu_eq : st1.vm.cu = st2.vm.cu := heq.2.1
  have hfr_eq : st1.vm.frames = st2.vm.frames := heq.2.2.1
  have hmem_eq : st1.vm.mem = st2.vm.mem := heq.2.2.2.1
  have heq1 : EqExcept (· == d) { st1.vm with cu := st1.vm.cu - 1 } { st2.vm with cu := st2.vm.cu - 1 } := by
    rw [hcu_eq]; exact EqExcept.with_cu heq (st2.vm.cu - 1)
  have hv1' : IrStateValid { st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } } :=
    irStateValid_with_cu_pc hv1 (st1.vm.cu - 1) st1.vm.pc
  have hv2' : IrStateValid { st2 with vm := { st2.vm with cu := st2.vm.cu - 1 } } :=
    irStateValid_with_cu_pc hv2 (st2.vm.cu - 1) st2.vm.pc
  by_cases hcu : st1.vm.cu ≤ 0
  · have hcu2 : st2.vm.cu ≤ 0 := by rw [← hcu_eq]; exact hcu
    simp only [stepIr, hcu, hcu2, ↓reduceIte]; trjitt_dead_reg
  · have hcu2 : ¬ (st2.vm.cu ≤ 0) := by rw [← hcu_eq]; exact hcu
    by_cases hpc : st1.vm.pc ≥ prog1.numSlots
    · have hpc2 : st2.vm.pc ≥ prog2.numSlots := by rw [← hpc_eq, ← hslots]; exact hpc
      simp only [stepIr, hcu, hcu2, hpc, hpc2, ↓reduceIte]; trjitt_dead_reg
    · have hpc2 : ¬ (st2.vm.pc ≥ prog2.numSlots) := by rw [← hpc_eq, ← hslots]; exact hpc
      cases op with
      | sbpf insn =>
        cases insn with
        | alu64Imm aop dst imm =>
          simp only [opKillsReg, insnKillsReg, Bool.and_eq_true, beq_iff_eq] at hkill
          obtain ⟨hmov, rfl⟩ := hkill
          have hmov' := aluOp_beq_mov_true hmov; subst hmov'
          simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver,
            evalAlu64, IrState.setReg, Insn.slots]
          rw [← hpc_eq]
          exact EqExcept.setReg_kill_pc heq1 (sext32To64 imm) (st1.vm.pc + 1)
        | alu64Reg aop dst src =>
          simp only [opKillsReg, insnKillsReg, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hkill
          obtain ⟨⟨hmov, rfl⟩, hne⟩ := hkill
          have hmov' := aluOp_beq_mov_true hmov; subst hmov'
          have hr := eqExcept_getReg_ne heq1 hne
          simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver,
            evalAlu64, IrState.setReg, Insn.slots, hr]
          rw [← hpc_eq]
          exact EqExcept.setReg_kill_pc heq1 ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) (st1.vm.pc + 1)
        | alu32Imm aop dst imm =>
          simp only [opKillsReg, insnKillsReg, Bool.and_eq_true, beq_iff_eq] at hkill
          obtain ⟨hmov, rfl⟩ := hkill
          have hmov' := aluOp_beq_mov_true hmov; subst hmov'
          simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver,
            evalAlu32, IrState.setReg, Insn.slots]
          rw [← hpc_eq]
          exact EqExcept.setReg_kill_pc heq1 (sext32To64 imm).toUInt32.toUInt64 (st1.vm.pc + 1)
        | alu32Reg aop dst src =>
          simp only [opKillsReg, insnKillsReg, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hkill
          obtain ⟨⟨hmov, rfl⟩, hne⟩ := hkill
          have hmov' := aluOp_beq_mov_true hmov; subst hmov'
          have hr := eqExcept_getReg_ne heq1 hne
          simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver,
            evalAlu32, IrState.setReg, Insn.slots, hr, Bool.not_false, Bool.true_and]
          by_cases hse : prog2.version.explicitSignExt
          · simp only [hse, ↓reduceIte]; rw [← hpc_eq]; exact EqExcept.setReg_kill_pc heq1 _ (st1.vm.pc + 1)
          · simp only [hse, ↓reduceIte]; rw [← hpc_eq]; exact EqExcept.setReg_kill_pc heq1 _ (st1.vm.pc + 1)
        | lddw dst imm =>
          simp only [opKillsReg, insnKillsReg, beq_iff_eq] at hkill; subst hkill
          simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver,
            IrState.setReg, Insn.slots]
          rw [← hpc_eq]
          exact EqExcept.setReg_kill_pc heq1 imm (st1.vm.pc + 2)
        | ldx w dst src off =>
          simp only [opKillsReg, insnKillsReg, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hkill
          obtain ⟨rfl, hne⟩ := hkill
          have hr := eqExcept_getReg_ne heq1 hne
          have hld : st1.vm.mem.load w ({ st1.vm with cu := st1.vm.cu - 1 }.getReg src + sextInt64 off.toInt) =
              st2.vm.mem.load w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src + sextInt64 off.toInt) := by
            rw [hmem_eq, hr]
          simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver,
            hld, IrState.setReg, Insn.slots]
          cases st2.vm.mem.load w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src + sextInt64 off.toInt) with
          | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
          | some v => rw [← hpc_eq]; exact EqExcept.setReg_kill_pc heq1 v (st1.vm.pc + 1)
        | exit =>
          simp only [opKillsReg, insnKillsReg, isCalleeSaved, Bool.or_eq_true, beq_iff_eq] at hkill
          have hcs : d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by
            rcases hkill with ((h | h) | h) | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
          have hd0 : (0 == d) = false := by
            rcases hcs with rfl | rfl | rfl | rfl <;> decide
          simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver]
          by_cases hf : st2.vm.frames.size > 0
          · have hf1 : st1.vm.frames.size > 0 := by rw [hfr_eq]; exact hf
            have hfb : st1.vm.frames.back! = st2.vm.frames.back! := congrArg Array.back! hfr_eq
            have hfp : st1.vm.frames.pop = st2.vm.frames.pop := congrArg Array.pop hfr_eq
            simp only [hf, hf1, ↓reduceIte, IrState.clearWins, hfb, hfp]
            exact eqExcept_exit_callee_saved_restore heq1 hcs _ _ _ _ _ _ _
          · have hf1 : ¬ (st1.vm.frames.size > 0) := by rw [hfr_eq]; exact hf
            simp only [hf, hf1, ↓reduceIte]
            exact OutcomeObsEq.of_halt_ok heq1 hd0
        | _ => simp only [opKillsReg, insnKillsReg] at hkill; cases hkill
      | checkedWindow base minOff span wr body =>
        cases body with
        | load w dst b off =>
          simp only [opKillsReg, fastMemKillsReg, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hkill
          obtain ⟨hne1, rfl, hne2⟩ := hkill
          have hr2 := eqExcept_getReg_ne heq1 hne2
          have hvw1 : ∀ lw, checkWindow st1.vm.mem base (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg base) minOff span wr = some lw →
              WinValid { st1.vm with cu := st1.vm.cu - 1 } lw :=
            fun lw hlw => checkWindow_valid { st1.vm with cu := st1.vm.cu - 1 } base minOff span wr hlw
          have hvw2 : ∀ lw, checkWindow st2.vm.mem base (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base) minOff span wr = some lw →
              WinValid { st2.vm with cu := st2.vm.cu - 1 } lw :=
            fun lw hlw => checkWindow_valid { st2.vm with cu := st2.vm.cu - 1 } base minOff span wr hlw
          simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte, stepFastMemOp]
          rw [fastMemLoad_eq_slow _ _ hvw1, fastMemLoad_eq_slow _ _ hvw2]
          have hld : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.load w
              (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) =
              ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) := by
            rw [hr2]; dsimp only; rw [hmem_eq]
          simp only [hld, IrState.setReg]
          cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) with
          | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
          | some v => rw [← hpc_eq]; exact EqExcept.setReg_kill_pc heq1 v (st1.vm.pc + 1)
        | _ => simp only [opKillsReg, fastMemKillsReg, Bool.and_false] at hkill; cases hkill
      | fastMemLoad w dst base off =>
        simp only [opKillsReg, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hkill
        obtain ⟨rfl, hne⟩ := hkill
        have hr := eqExcept_getReg_ne heq1 hne
        simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte, stepFastMemOp]
        rw [fastMemLoad_eq_slow _ st1.win hv1'.1, fastMemLoad_eq_slow _ st2.win hv2'.1]
        have hld : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.load w
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) =
            ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) := by
          rw [hr]; dsimp only; rw [hmem_eq]
        simp only [hld, IrState.setReg]
        cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) with
        | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
        | some v => rw [← hpc_eq]; exact EqExcept.setReg_kill_pc heq1 v (st1.vm.pc + 1)
      | fastStackLoad w dst off =>
        simp only [opKillsReg, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hkill
        obtain ⟨rfl, hne⟩ := hkill
        have hr10 := eqExcept_getReg_ne heq1 (Ne.symm hne)
        simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte]
        rw [fastStackLoad_eq_slow _ st1.stackWin hv1'.2, fastStackLoad_eq_slow _ st2.stackWin hv2'.2]
        have hld : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.load w
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) =
            ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) := by
          rw [hr10]; dsimp only; rw [hmem_eq]
        simp only [hld, IrState.setReg]
        cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) with
        | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
        | some v => rw [← hpc_eq]; exact EqExcept.setReg_kill_pc heq1 v (st1.vm.pc + 1)
      | _ => simp only [opKillsReg] at hkill; cases hkill

/-- Helper (propagation case for `.sbpf insn`): stepping a non-reading canonical instruction
    preserves `EqExcept (· == d)` and lands in `succs`. -/
private theorem stepSbpfIr_eqExcept_prop (prog1 prog2 : IrProg) (sys : SyscallHandler)
    (d : Reg) (insn : Insn) (succs : List Nat)
    (hver : prog1.version = prog2.version)
    {st1 st2 : IrState}
    (heq : EqExcept (· == d) st1.vm st2.vm)
    (hcu1 : ¬ (st1.vm.cu ≤ 0)) (hcu2 : ¬ (st2.vm.cu ≤ 0))
    (hpc1 : ¬ (st1.vm.pc ≥ prog1.numSlots)) (hpc2 : ¬ (st2.vm.pc ≥ prog2.numSlots))
    (hop1 : prog1.ops[st1.vm.pc]! = some (.sbpf insn))
    (hop2 : prog2.ops[st2.vm.pc]! = some (.sbpf insn))
    (hnotr : opReadsReg (.sbpf insn) d = false)
    (hsucc : opSuccPcs (.sbpf insn) st1.vm.pc = some succs) :
    match stepIr prog1 sys st1, stepIr prog2 sys st2 with
    | .halt c1 vm1,       .halt c2 vm2       => OutcomeObsEq (.halt c1 vm1) (.halt c2 vm2)
    | .cont st1',         .cont st2'         => EqExcept (· == d) st1'.vm st2'.vm ∧ st1'.vm.pc ∈ succs
    | .contFused2 st1',   .contFused2 st2'   => EqExcept (· == d) st1'.vm st2'.vm ∧ st1'.vm.pc ∈ succs
    | _,                  _                  => False := by
  have hpc_eq : st1.vm.pc = st2.vm.pc := heq.1
  have hcu_eq : st1.vm.cu = st2.vm.cu := heq.2.1
  have hmem_eq : st1.vm.mem = st2.vm.mem := heq.2.2.2.1
  have heq1 : EqExcept (· == d) { st1.vm with cu := st1.vm.cu - 1 } { st2.vm with cu := st2.vm.cu - 1 } := by
    rw [hcu_eq]; exact EqExcept.with_cu heq (st2.vm.cu - 1)
  simp only [opReadsReg] at hnotr
  simp only [opSuccPcs] at hsucc
  cases insn with
  | alu64Imm aop dst imm =>
    simp only [insnSuccPcs, Option.some.injEq] at hsucc; subst hsucc
    simp only [insnReadsReg, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hnotr
    have hval : evalAlu64 prog2.version aop true ({ st1.vm with cu := st1.vm.cu - 1 }.getReg dst) (sext32To64 imm) =
        evalAlu64 prog2.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) := by
      rcases hnotr with hmov | hne
      · have := aluOp_bne_mov_false hmov; subst this; rfl
      · rw [eqExcept_getReg_ne heq1 hne]
    simp only [stepIr, hcu1, hcu2, hpc1, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver, hval,
      IrState.setReg, Insn.slots]
    cases evalAlu64 prog2.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) with
    | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
    | some v => rw [← hpc_eq]; exact ⟨eqExcept_setReg_same_pc heq1 dst v (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
  | alu64Reg aop dst src =>
    simp only [insnSuccPcs, Option.some.injEq] at hsucc; subst hsucc
    simp only [insnReadsReg, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hnotr
    obtain ⟨h1, hne2⟩ := hnotr
    have hr2 := eqExcept_getReg_ne heq1 hne2
    have hval : evalAlu64 prog2.version aop false ({ st1.vm with cu := st1.vm.cu - 1 }.getReg dst) ({ st1.vm with cu := st1.vm.cu - 1 }.getReg src) =
        evalAlu64 prog2.version aop false ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) := by
      rcases h1 with hmov | hne1
      · have := aluOp_bne_mov_false hmov; subst this; simp [evalAlu64, hr2]
      · rw [eqExcept_getReg_ne heq1 hne1, hr2]
    simp only [stepIr, hcu1, hcu2, hpc1, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver, hval,
      IrState.setReg, Insn.slots]
    cases evalAlu64 prog2.version aop false ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) with
    | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
    | some v => rw [← hpc_eq]; exact ⟨eqExcept_setReg_same_pc heq1 dst v (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
  | alu32Imm aop dst imm =>
    simp only [insnSuccPcs, Option.some.injEq] at hsucc; subst hsucc
    simp only [insnReadsReg, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hnotr
    have hval : evalAlu32 prog2.version aop true ({ st1.vm with cu := st1.vm.cu - 1 }.getReg dst) (sext32To64 imm) =
        evalAlu32 prog2.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) := by
      rcases hnotr with hmov | hne
      · have := aluOp_bne_mov_false hmov; subst this; rfl
      · rw [eqExcept_getReg_ne heq1 hne]
    simp only [stepIr, hcu1, hcu2, hpc1, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver, hval,
      IrState.setReg, Insn.slots]
    cases evalAlu32 prog2.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) with
    | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
    | some v => rw [← hpc_eq]; exact ⟨eqExcept_setReg_same_pc heq1 dst v (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
  | alu32Reg aop dst src =>
    simp only [insnSuccPcs, Option.some.injEq] at hsucc; subst hsucc
    simp only [insnReadsReg, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hnotr
    obtain ⟨h1, hne2⟩ := hnotr
    have hr2 := eqExcept_getReg_ne heq1 hne2
    have hval : evalAlu32 prog2.version aop false ({ st1.vm with cu := st1.vm.cu - 1 }.getReg dst) ({ st1.vm with cu := st1.vm.cu - 1 }.getReg src) =
        evalAlu32 prog2.version aop false ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) := by
      rcases h1 with hmov | hne1
      · have := aluOp_bne_mov_false hmov; subst this; simp [evalAlu32, hr2]
      · rw [eqExcept_getReg_ne heq1 hne1, hr2]
    simp only [stepIr, hcu1, hcu2, hpc1, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver, hval,
      IrState.setReg, Insn.slots]
    cases evalAlu32 prog2.version aop false ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) with
    | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
    | some v => rw [← hpc_eq]; exact ⟨eqExcept_setReg_same_pc heq1 dst v (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
  | endian k dst =>
    simp only [insnSuccPcs, Option.some.injEq] at hsucc; subst hsucc
    simp only [insnReadsReg, beq_eq_false_iff_ne] at hnotr
    simp only [stepIr, hcu1, hcu2, hpc1, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver,
      eqExcept_getReg_ne heq1 hnotr, IrState.setReg, Insn.slots]
    rw [← hpc_eq]
    exact ⟨eqExcept_setReg_same_pc heq1 dst _ (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
  | lddw dst imm =>
    simp only [insnSuccPcs, Option.some.injEq] at hsucc; subst hsucc
    simp only [stepIr, hcu1, hcu2, hpc1, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver,
      IrState.setReg, Insn.slots]
    rw [← hpc_eq]
    exact ⟨eqExcept_setReg_same_pc heq1 dst imm (st1.vm.pc + 2), List.mem_singleton.mpr rfl⟩
  | ldx w dst src off =>
    simp only [insnSuccPcs, Option.some.injEq] at hsucc; subst hsucc
    simp only [insnReadsReg, beq_eq_false_iff_ne] at hnotr
    have hr := eqExcept_getReg_ne heq1 hnotr
    have hld : st1.vm.mem.load w ({ st1.vm with cu := st1.vm.cu - 1 }.getReg src + sextInt64 off.toInt) =
        st2.vm.mem.load w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src + sextInt64 off.toInt) := by
      rw [hmem_eq, hr]
    simp only [stepIr, hcu1, hcu2, hpc1, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver,
      hld, IrState.setReg, Insn.slots]
    cases st2.vm.mem.load w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src + sextInt64 off.toInt) with
    | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
    | some v => rw [← hpc_eq]; exact ⟨eqExcept_setReg_same_pc heq1 dst v (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
  | stx w dst src off =>
    simp only [insnSuccPcs, Option.some.injEq] at hsucc; subst hsucc
    simp only [insnReadsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotr
    have hst : st1.vm.mem.store w ({ st1.vm with cu := st1.vm.cu - 1 }.getReg dst + sextInt64 off.toInt) ({ st1.vm with cu := st1.vm.cu - 1 }.getReg src) =
        st2.vm.mem.store w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst + sextInt64 off.toInt) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) := by
      rw [hmem_eq, eqExcept_getReg_ne heq1 hnotr.1, eqExcept_getReg_ne heq1 hnotr.2]
    simp only [stepIr, hcu1, hcu2, hpc1, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver,
      hst, Insn.slots]
    cases st2.vm.mem.store w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst + sextInt64 off.toInt) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) with
    | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
    | some m' => rw [← hpc_eq]; exact ⟨EqExcept.with_mem_pc heq1 m' (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
  | stImm w dst off imm =>
    simp only [insnSuccPcs, Option.some.injEq] at hsucc; subst hsucc
    simp only [insnReadsReg, beq_eq_false_iff_ne] at hnotr
    have hst : st1.vm.mem.store w ({ st1.vm with cu := st1.vm.cu - 1 }.getReg dst + sextInt64 off.toInt) (sext32To64 imm) =
        st2.vm.mem.store w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst + sextInt64 off.toInt) (sext32To64 imm) := by
      rw [hmem_eq, eqExcept_getReg_ne heq1 hnotr]
    simp only [stepIr, hcu1, hcu2, hpc1, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver,
      hst, Insn.slots]
    cases st2.vm.mem.store w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst + sextInt64 off.toInt) (sext32To64 imm) with
    | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
    | some m' => rw [← hpc_eq]; exact ⟨EqExcept.with_mem_pc heq1 m' (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
  | ja off =>
    simp only [insnSuccPcs, Option.some.injEq] at hsucc; subst hsucc
    simp only [stepIr, hcu1, hcu2, hpc1, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver,
      IrState.clearWins]
    rw [← hpc_eq]
    exact ⟨EqExcept.with_pc heq1 (jumpTargetPc st1.vm.pc off), List.mem_singleton.mpr rfl⟩
  | jcc64Imm cond dst off imm =>
    simp only [insnSuccPcs, Option.some.injEq] at hsucc; subst hsucc
    simp only [insnReadsReg, beq_eq_false_iff_ne] at hnotr
    simp only [stepIr, hcu1, hcu2, hpc1, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver,
      IrState.clearWins, eqExcept_getReg_ne heq1 hnotr, Insn.slots]
    by_cases ht : evalJcc64 cond ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) = true
    · simp only [ht, ↓reduceIte]; rw [← hpc_eq]; exact ⟨EqExcept.with_pc heq1 _, by simp⟩
    · simp only [ht, ↓reduceIte]; rw [← hpc_eq]; exact ⟨EqExcept.with_pc heq1 _, by simp⟩
  | jcc64Reg cond dst src off =>
    simp only [insnSuccPcs, Option.some.injEq] at hsucc; subst hsucc
    simp only [insnReadsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotr
    simp only [stepIr, hcu1, hcu2, hpc1, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver,
      IrState.clearWins, eqExcept_getReg_ne heq1 hnotr.1, eqExcept_getReg_ne heq1 hnotr.2, Insn.slots]
    by_cases ht : evalJcc64 cond ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) = true
    · simp only [ht, ↓reduceIte]; rw [← hpc_eq]; exact ⟨EqExcept.with_pc heq1 _, by simp⟩
    · simp only [ht, ↓reduceIte]; rw [← hpc_eq]; exact ⟨EqExcept.with_pc heq1 _, by simp⟩
  | jcc32Imm cond dst off imm =>
    simp only [insnSuccPcs, Option.some.injEq] at hsucc; subst hsucc
    simp only [insnReadsReg, beq_eq_false_iff_ne] at hnotr
    simp only [stepIr, hcu1, hcu2, hpc1, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver,
      IrState.clearWins, eqExcept_getReg_ne heq1 hnotr, Insn.slots]
    by_cases ht : evalJcc32 cond ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) = true
    · simp only [ht, ↓reduceIte]; rw [← hpc_eq]; exact ⟨EqExcept.with_pc heq1 _, by simp⟩
    · simp only [ht, ↓reduceIte]; rw [← hpc_eq]; exact ⟨EqExcept.with_pc heq1 _, by simp⟩
  | jcc32Reg cond dst src off =>
    simp only [insnSuccPcs, Option.some.injEq] at hsucc; subst hsucc
    simp only [insnReadsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotr
    simp only [stepIr, hcu1, hcu2, hpc1, hpc2, hop1, hop2, ↓reduceIte, stepSbpfIr, hver,
      IrState.clearWins, eqExcept_getReg_ne heq1 hnotr.1, eqExcept_getReg_ne heq1 hnotr.2, Insn.slots]
    by_cases ht : evalJcc32 cond ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) = true
    · simp only [ht, ↓reduceIte]; rw [← hpc_eq]; exact ⟨EqExcept.with_pc heq1 _, by simp⟩
    · simp only [ht, ↓reduceIte]; rw [← hpc_eq]; exact ⟨EqExcept.with_pc heq1 _, by simp⟩
  | callImm _ | callSyscall _ | callReg _ | exit => simp only [insnSuccPcs] at hsucc; cases hsucc

/-- Helper (propagation case): when `op` does not read `d` and has static successors `succs`,
    stepping `op` on two `EqExcept (· == d)` valid states preserves `EqExcept (· == d)`
    and lands in `succs` (or halts with `OutcomeObsEq`). -/
private theorem stepIr_eqExcept_prop (prog1 prog2 : IrProg) (sys : SyscallHandler)
    (d : Reg) (op : IrOp) (succs : List Nat)
    (hver : prog1.version = prog2.version)
    (hslots : prog1.numSlots = prog2.numSlots)
    {st1 st2 : IrState} (hv1 : IrStateValid st1) (hv2 : IrStateValid st2)
    (heq : EqExcept (· == d) st1.vm st2.vm)
    (hop1 : prog1.ops[st1.vm.pc]! = some op)
    (hop2 : prog2.ops[st2.vm.pc]! = some op)
    (hnotr : opReadsReg op d = false)
    (hsucc : opSuccPcs op st1.vm.pc = some succs) :
    match stepIr prog1 sys st1, stepIr prog2 sys st2 with
    | .halt c1 vm1,       .halt c2 vm2       => OutcomeObsEq (.halt c1 vm1) (.halt c2 vm2)
    | .cont st1',         .cont st2'         => EqExcept (· == d) st1'.vm st2'.vm ∧ st1'.vm.pc ∈ succs
    | .contFused2 st1',   .contFused2 st2'   => EqExcept (· == d) st1'.vm st2'.vm ∧ st1'.vm.pc ∈ succs
    | _,                  _                  => False := by
  have hpc_eq : st1.vm.pc = st2.vm.pc := heq.1
  have hcu_eq : st1.vm.cu = st2.vm.cu := heq.2.1
  have hmem_eq : st1.vm.mem = st2.vm.mem := heq.2.2.2.1
  have heq1 : EqExcept (· == d) { st1.vm with cu := st1.vm.cu - 1 } { st2.vm with cu := st2.vm.cu - 1 } := by
    rw [hcu_eq]; exact EqExcept.with_cu heq (st2.vm.cu - 1)
  have hv1' : IrStateValid { st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } } :=
    irStateValid_with_cu_pc hv1 (st1.vm.cu - 1) st1.vm.pc
  have hv2' : IrStateValid { st2 with vm := { st2.vm with cu := st2.vm.cu - 1 } } :=
    irStateValid_with_cu_pc hv2 (st2.vm.cu - 1) st2.vm.pc
  by_cases hcu : st1.vm.cu ≤ 0
  · have hcu2 : st2.vm.cu ≤ 0 := by rw [← hcu_eq]; exact hcu
    simp only [stepIr, hcu, hcu2, ↓reduceIte]; trjitt_dead_reg
  · have hcu2 : ¬ (st2.vm.cu ≤ 0) := by rw [← hcu_eq]; exact hcu
    by_cases hpc : st1.vm.pc ≥ prog1.numSlots
    · have hpc2 : st2.vm.pc ≥ prog2.numSlots := by rw [← hpc_eq, ← hslots]; exact hpc
      simp only [stepIr, hcu, hcu2, hpc, hpc2, ↓reduceIte]; trjitt_dead_reg
    · have hpc2 : ¬ (st2.vm.pc ≥ prog2.numSlots) := by rw [← hpc_eq, ← hslots]; exact hpc
      cases op with
      | sbpf insn =>
        exact stepSbpfIr_eqExcept_prop prog1 prog2 sys d insn succs hver heq hcu hcu2 hpc hpc2 hop1 hop2 hnotr hsucc
      | nop cost =>
        simp only [opSuccPcs, Option.some.injEq] at hsucc; subst hsucc
        simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte]
        rw [← hpc_eq, hcu_eq]
        exact ⟨eqExcept_with_cu_pc heq (st2.vm.cu - Int64.ofInt cost) (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
      | fusedCmpBranch fb c =>
        simp only [opSuccPcs, Option.some.injEq] at hsucc; subst hsucc
        simp only [opReadsReg] at hnotr
        simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte, hver,
          fusedBranch_eq_of_eqExcept prog2.version fb d heq1 hnotr]
        cases hfb : evalFusedBranch prog2.version fb { st2.vm with cu := st2.vm.cu - 1 } with
        | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
        | some tgtPc =>
          have hmem_succ : tgtPc ∈ fusedBranchSuccs fb := evalFusedBranch_mem_succs _ _ _ _ hfb
          by_cases hc1 : st1.vm.cu - 1 ≤ 0
          · have hc2 : st2.vm.cu - 1 ≤ 0 := by rw [← hcu_eq]; exact hc1
            simp only [hc1, hc2, ↓reduceIte]
            rw [← hpc_eq]
            exact OutcomeObsEq.of_halt_ne_ok (by decide) (EqExcept.with_pc heq1 (st1.vm.pc + 1))
          · have hc2 : ¬ (st2.vm.cu - 1 ≤ 0) := by rw [← hcu_eq]; exact hc1
            simp only [hc1, hc2, ↓reduceIte, IrState.clearWins]
            rw [hcu_eq]
            exact ⟨eqExcept_with_cu_pc heq1 (st2.vm.cu - 1 - 1) tgtPc, hmem_succ⟩
      | checkedWindow base minOff span wr body =>
        simp only [opSuccPcs, Option.some.injEq] at hsucc; subst hsucc
        simp only [opReadsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotr
        have hvw1 : ∀ lw, checkWindow st1.vm.mem base (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg base) minOff span wr = some lw →
            WinValid { st1.vm with cu := st1.vm.cu - 1 } lw :=
          fun lw hlw => checkWindow_valid { st1.vm with cu := st1.vm.cu - 1 } base minOff span wr hlw
        have hvw2 : ∀ lw, checkWindow st2.vm.mem base (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base) minOff span wr = some lw →
            WinValid { st2.vm with cu := st2.vm.cu - 1 } lw :=
          fun lw hlw => checkWindow_valid { st2.vm with cu := st2.vm.cu - 1 } base minOff span wr hlw
        cases body with
        | load w dst b off =>
          simp only [fastMemReadsReg, beq_eq_false_iff_ne] at hnotr
          simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte, stepFastMemOp]
          rw [fastMemLoad_eq_slow _ _ hvw1, fastMemLoad_eq_slow _ _ hvw2]
          have hld : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.load w
              (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) =
              ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) := by
            rw [eqExcept_getReg_ne heq1 hnotr.2]; dsimp only; rw [hmem_eq]
          simp only [hld, IrState.setReg]
          cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) with
          | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
          | some v => rw [← hpc_eq]; exact ⟨eqExcept_setReg_same_pc heq1 dst v (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
        | storeReg w b src off =>
          simp only [fastMemReadsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotr
          simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte, stepFastMemOp]
          rw [fastMemStore_eq_slow _ _ hvw1, fastMemStore_eq_slow _ _ hvw2]
          have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
              (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt)
              (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg src) =
              ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt)
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) := by
            rw [eqExcept_getReg_ne heq1 hnotr.2.1, eqExcept_getReg_ne heq1 hnotr.2.2]; dsimp only; rw [hmem_eq]
          simp only [hst]
          cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt)
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) with
          | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
          | some m' => rw [← hpc_eq]; exact ⟨EqExcept.with_mem_pc heq1 m' (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
        | storeImm w b off imm =>
          simp only [fastMemReadsReg, beq_eq_false_iff_ne] at hnotr
          simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte, stepFastMemOp]
          rw [fastMemStore_eq_slow _ _ hvw1, fastMemStore_eq_slow _ _ hvw2]
          have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
              (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) (sext32To64 imm) =
              ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) (sext32To64 imm) := by
            rw [eqExcept_getReg_ne heq1 hnotr.2]; dsimp only; rw [hmem_eq]
          simp only [hst]
          cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
              (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) (sext32To64 imm) with
          | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
          | some m' => rw [← hpc_eq]; exact ⟨EqExcept.with_mem_pc heq1 m' (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
      | fastMemLoad w dst base off =>
        simp only [opSuccPcs, Option.some.injEq] at hsucc; subst hsucc
        simp only [opReadsReg, beq_eq_false_iff_ne] at hnotr
        simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte, stepFastMemOp]
        rw [fastMemLoad_eq_slow _ st1.win hv1'.1, fastMemLoad_eq_slow _ st2.win hv2'.1]
        have hld : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.load w
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) =
            ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) := by
          rw [eqExcept_getReg_ne heq1 hnotr]; dsimp only; rw [hmem_eq]
        simp only [hld, IrState.setReg]
        cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) with
        | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
        | some v => rw [← hpc_eq]; exact ⟨eqExcept_setReg_same_pc heq1 dst v (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
      | fastMemStoreReg w base src off =>
        simp only [opSuccPcs, Option.some.injEq] at hsucc; subst hsucc
        simp only [opReadsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotr
        simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte, stepFastMemOp]
        rw [fastMemStore_eq_slow _ st1.win hv1'.1, fastMemStore_eq_slow _ st2.win hv2'.1]
        have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt)
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg src) =
            ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt)
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) := by
          rw [eqExcept_getReg_ne heq1 hnotr.1, eqExcept_getReg_ne heq1 hnotr.2]; dsimp only; rw [hmem_eq]
        simp only [hst]
        cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt)
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) with
        | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
        | some m' => rw [← hpc_eq]; exact ⟨EqExcept.with_mem_pc heq1 m' (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
      | fastMemStoreImm w base off imm =>
        simp only [opSuccPcs, Option.some.injEq] at hsucc; subst hsucc
        simp only [opReadsReg, beq_eq_false_iff_ne] at hnotr
        simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte, stepFastMemOp]
        rw [fastMemStore_eq_slow _ st1.win hv1'.1, fastMemStore_eq_slow _ st2.win hv2'.1]
        have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) (sext32To64 imm) =
            ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) (sext32To64 imm) := by
          rw [eqExcept_getReg_ne heq1 hnotr]; dsimp only; rw [hmem_eq]
        simp only [hst]
        cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) (sext32To64 imm) with
        | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
        | some m' => rw [← hpc_eq]; exact ⟨EqExcept.with_mem_pc heq1 m' (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
      | frameBump delta minOff span wr =>
        simp only [opSuccPcs, Option.some.injEq] at hsucc; subst hsucc
        simp only [opReadsReg, beq_eq_false_iff_ne] at hnotr
        simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte,
          eqExcept_getReg_ne heq1 (Ne.symm hnotr), IrState.setReg]
        rw [← hpc_eq]
        exact ⟨eqExcept_setReg_same_pc heq1 10 _ (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
      | fastStackLoad w dst off =>
        simp only [opSuccPcs, Option.some.injEq] at hsucc; subst hsucc
        simp only [opReadsReg, beq_eq_false_iff_ne] at hnotr
        simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte]
        rw [fastStackLoad_eq_slow _ st1.stackWin hv1'.2, fastStackLoad_eq_slow _ st2.stackWin hv2'.2]
        have hld : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.load w
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) =
            ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) := by
          rw [eqExcept_getReg_ne heq1 (Ne.symm hnotr)]; dsimp only; rw [hmem_eq]
        simp only [hld, IrState.setReg]
        cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) with
        | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
        | some v => rw [← hpc_eq]; exact ⟨eqExcept_setReg_same_pc heq1 dst v (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
      | fastStackStoreReg w src off =>
        simp only [opSuccPcs, Option.some.injEq] at hsucc; subst hsucc
        simp only [opReadsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotr
        simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte]
        rw [fastStackStore_eq_slow _ st1.stackWin hv1'.2, fastStackStore_eq_slow _ st2.stackWin hv2'.2]
        have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt)
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg src) =
            ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt)
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) := by
          rw [eqExcept_getReg_ne heq1 (Ne.symm hnotr.1), eqExcept_getReg_ne heq1 hnotr.2]; dsimp only; rw [hmem_eq]
        simp only [hst]
        cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt)
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) with
        | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
        | some m' => rw [← hpc_eq]; exact ⟨EqExcept.with_mem_pc heq1 m' (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩
      | fastStackStoreImm w off imm =>
        simp only [opSuccPcs, Option.some.injEq] at hsucc; subst hsucc
        simp only [opReadsReg, beq_eq_false_iff_ne] at hnotr
        simp only [stepIr, hcu, hcu2, hpc, hpc2, hop1, hop2, ↓reduceIte]
        rw [fastStackStore_eq_slow _ st1.stackWin hv1'.2, fastStackStore_eq_slow _ st2.stackWin hv2'.2]
        have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
            (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) (sext32To64 imm) =
            ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) (sext32To64 imm) := by
          rw [eqExcept_getReg_ne heq1 (Ne.symm hnotr)]; dsimp only; rw [hmem_eq]
        simp only [hst]
        cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
            (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) (sext32To64 imm) with
        | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
        | some m' => rw [← hpc_eq]; exact ⟨EqExcept.with_mem_pc heq1 m' (st1.vm.pc + 1), List.mem_singleton.mpr rfl⟩

/-- Architectural register-file well-formedness: all 11 sBPF registers `r0..r10` are present. -/
def RegsWf (st : VmState) : Prop :=
  11 ≤ st.regs.size

/-- Syscall well-formedness: any continuing syscall preserves the 11-register sBPF register file. -/
def SyscallWf (sys : SyscallHandler) : Prop :=
  ∀ hash st st', RegsWf st → sys hash st = .cont st' → RegsWf st'

theorem defaultSyscallHandler_wf : SyscallWf defaultSyscallHandler :=
  fun _ _ _ _ h => nomatch h

theorem vmState_getReg_setReg_self (vm : VmState) (r : Reg) (v : UInt64)
    (hlt : r.toNat < vm.regs.size) :
    (vm.setReg r v).getReg r = v :=
  getElem_bang_set_bang_self vm.regs r.toNat v hlt

theorem stepIr_preserves_regsWf (prog : IrProg) {sys : SyscallHandler} (hsys : SyscallWf sys)
    {st st' : IrState} (hwf : RegsWf st.vm) :
    (stepIr prog sys st = .cont st' → RegsWf st'.vm) ∧
    (stepIr prog sys st = .contFused2 st' → RegsWf st'.vm) := by
  have hset : ∀ (vm : VmState) (r : Reg) (v : UInt64), RegsWf vm → RegsWf (vm.setReg r v) := by
    intro vm r v h; simpa [RegsWf, VmState.setReg, array_set_bang_size] using h
  constructor
  · intro hstep
    unfold stepIr at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hop : prog.ops[st.vm.pc]! with
        | none => simp [hop] at hstep
        | some op =>
          simp only [hop] at hstep
          cases op with
          | sbpf insn =>
            unfold stepSbpfIr at hstep
            cases insn with
            | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ =>
              simp only at hstep; split at hstep
              · cases hstep
              · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep
                exact hset _ _ _ hwf
            | endian _ _ | lddw _ _ =>
              simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep
              exact hset _ _ _ hwf
            | ldx _ _ _ _ =>
              simp only at hstep; split at hstep
              · cases hstep
              · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep
                exact hset _ _ _ hwf
            | stx _ _ _ _ | stImm _ _ _ _ =>
              simp only at hstep; split at hstep
              · cases hstep
              · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep; exact hwf
            | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
              simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep; exact hwf
            | callImm _ =>
              simp only at hstep; split at hstep
              · cases hstep
              · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep
                exact hset _ _ _ hwf
            | callSyscall hash =>
              simp only at hstep; split at hstep
              · rename_i vm' hsy
                simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep
                exact hsys hash _ vm' (by simpa [RegsWf] using hwf) hsy
              · cases hstep
            | callReg _ =>
              simp only at hstep
              split at hstep
              · cases hstep
              · split at hstep
                · cases hstep
                · split at hstep
                  · cases hstep
                  · split at hstep
                    · cases hstep
                    · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep
                      exact hset _ _ _ hwf
            | exit =>
              simp only at hstep; split at hstep
              · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep
                exact hset _ _ _ (hset _ _ _ (hset _ _ _ (hset _ _ _ (hset _ _ _ hwf))))
              · cases hstep
          | nop _ =>
            simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep; exact hwf
          | fusedCmpBranch _ _ =>
            simp only at hstep; split at hstep
            · cases hstep
            · split at hstep <;> cases hstep
          | checkedWindow _ _ _ _ body =>
            cases body with
            | load _ _ _ _ =>
              simp only [stepFastMemOp] at hstep; split at hstep
              · cases hstep
              · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep; exact hset _ _ _ hwf
            | storeReg _ _ _ _ | storeImm _ _ _ _ =>
              simp only [stepFastMemOp] at hstep; split at hstep
              · cases hstep
              · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep; exact hwf
          | fastMemLoad _ _ _ _ =>
            simp only [stepFastMemOp] at hstep; split at hstep
            · cases hstep
            · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep; exact hset _ _ _ hwf
          | fastMemStoreReg _ _ _ _ | fastMemStoreImm _ _ _ _ =>
            simp only [stepFastMemOp] at hstep; split at hstep
            · cases hstep
            · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep; exact hwf
          | frameBump _ _ _ _ =>
            simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep; exact hset _ _ _ hwf
          | fastStackLoad _ _ _ =>
            simp only at hstep; split at hstep
            · cases hstep
            · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep; exact hset _ _ _ hwf
          | fastStackStoreReg _ _ _ | fastStackStoreImm _ _ _ =>
            simp only at hstep; split at hstep
            · cases hstep
            · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep; exact hwf
  · intro hstep
    unfold stepIr at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hop : prog.ops[st.vm.pc]! with
        | none => simp [hop] at hstep
        | some op =>
          simp only [hop] at hstep
          cases op with
          | fusedCmpBranch _ _ =>
            simp only at hstep; split at hstep
            · cases hstep
            · split at hstep
              · cases hstep
              · simp only [IrStepOutcome.contFused2.injEq] at hstep; subst hstep; exact hwf
          | sbpf insn =>
            unfold stepSbpfIr at hstep
            cases insn <;> simp only at hstep
            all_goals try cases hstep
            all_goals try (split at hstep <;> cases hstep)
            · split at hstep
              · cases hstep
              · split at hstep
                · cases hstep
                · split at hstep
                  · cases hstep
                  · split at hstep <;> cases hstep
          | checkedWindow _ _ _ _ body =>
            cases body <;> simp only [stepFastMemOp] at hstep <;> (split at hstep <;> cases hstep)
          | fastMemLoad _ _ _ _ | fastMemStoreReg _ _ _ _ | fastMemStoreImm _ _ _ _ =>
            simp only [stepFastMemOp] at hstep; split at hstep <;> cases hstep
          | fastStackLoad _ _ _ | fastStackStoreReg _ _ _ | fastStackStoreImm _ _ _ =>
            simp only at hstep; split at hstep <;> cases hstep
          | nop _ | frameBump _ _ _ _ => cases hstep

private theorem vmState_getReg_set_bang_self (regs : Array UInt64) (d : Reg) (v : UInt64)
    (pc : Nat) (cu : Int64) (frames : Array CallFrame) (mem : GuestMem)
    (hdl : d.toNat < regs.size) :
    ({ regs := regs.set! d.toNat v, pc := pc, cu := cu, frames := frames, mem := mem } : VmState).getReg d = v :=
  getElem_bang_set_bang_self regs d.toNat v hdl

private theorem vmState_getReg_set_bang_ne (regs : Array UInt64) (d r : Reg) (v : UInt64)
    (pc : Nat) (cu : Int64) (frames : Array CallFrame) (mem : GuestMem)
    (hne : r ≠ d) :
    ({ regs := regs.set! d.toNat v, pc := pc, cu := cu, frames := frames, mem := mem } : VmState).getReg r =
      regs[r.toNat]! :=
  getElem_bang_set_bang_ne regs d.toNat r.toNat v (fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))

/-- Core 2-step vs 1-fused-step simulation at fusion site `idx`:
    when `tryFusePair prog.ops idx op0 op1 = some (d, fb)`, executing `fusedCmpBranch fb 2`
    on `st2` simulates `[op0, op1]` at `(idx, idx + 1)` on `st1` identically up to dead
    register `d` with exact CU and exact fuel! -/
private theorem tryFusePair_exec_sim {prog : IrProg} {idx : Nat} {op0 op1 : IrOp}
    {d : Reg} {fb : FusedBranch}
    (hidx_slots : idx + 1 < prog.numSlots)
    (hidx_sz : idx + 1 < prog.ops.size)
    (h0 : prog.ops[idx]! = some op0)
    (h1 : prog.ops[idx + 1]! = some op1)
    (hpair : tryFusePair prog.ops idx op0 op1 = some (d, fb))
    (sys : SyscallHandler)
    {st1 st2 : IrState}
    (hwf1 : RegsWf st1.vm)
    (hpc1 : st1.vm.pc = idx)
    (heq : EqExcept (· == d) st1.vm st2.vm)
    (hagree : opReadsReg op0 d = false ∨ st1.vm = st2.vm)
    (hcu : ¬ (st1.vm.cu ≤ 0)) :
    let prog' : IrProg := { prog with ops := prog.ops.set! idx (some (.fusedCmpBranch fb 2)) }
    ∃ v : UInt64,
      stepIr prog sys st1 = .cont ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d v (idx + 1)) ∧
      (∀ n : Nat,
        match stepIr prog' sys st2 with
        | .halt c2 vm2 =>
          c2 = .outOfCompute ∧
          (n = 0 ∨ st1.vm.cu - 1 ≤ 0) ∧
          OutcomeObsEq (.halt c2 vm2) (runIrState prog sys n ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d v (idx + 1)))
        | .contFused2 st2' =>
          ¬ (st1.vm.cu - 1 ≤ 0) ∧
          (match n with
           | 0 => OutcomeObsEq (.halt .outOfCompute { st2.vm with cu := st2.vm.cu - 1, pc := st2.vm.pc + 1 })
                    (runIrState prog sys 0 ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d v (idx + 1)))
           | m + 1 =>
             ∃ st1'',
               stepIr prog sys ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d v (idx + 1)) = .cont st1'' ∧
               IrStateValid st1'' ∧ IrStateValid st2' ∧
               RegsWf st1''.vm ∧ RegsWf st2'.vm ∧
               EqExcept (· == d) st1''.vm st2'.vm ∧
               regDeadAt prog.ops d deadCheckDepth st1''.vm.pc = true)
        | .cont _ => False) := by
  have hpc2 : st2.vm.pc = idx := heq.1.symm.trans hpc1
  have hcu_eq : st1.vm.cu = st2.vm.cu := heq.2.1
  have hsz_eq : st1.vm.regs.size = st2.vm.regs.size := heq.2.2.2.2.1
  have hwf2 : RegsWf st2.vm := by unfold RegsWf at hwf1 ⊢; omega
  have hidx_lt_slots : idx < prog.numSlots := by omega
  have hidx_lt_sz : idx < prog.ops.size := by omega
  have hcu2 : ¬ (st2.vm.cu ≤ 0) := by rw [← hcu_eq]; exact hcu
  have heq1 : EqExcept (· == d) { st1.vm with cu := st1.vm.cu - 1 } { st2.vm with cu := st2.vm.cu - 1 } := by
    rw [hcu_eq]; exact EqExcept.with_cu heq (st2.vm.cu - 1)
  have hfinish : ∀ (v : UInt64) (tgtPc : Nat),
      stepIr prog sys st1 = .cont ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d v (idx + 1)) →
      evalFusedBranch prog.version fb { st2.vm with cu := st2.vm.cu - 1 } = some tgtPc →
      (¬ (st1.vm.cu - 1 ≤ 0) →
        stepIr prog sys ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d v (idx + 1)) =
          .cont (IrState.clearWins { ({ st1.vm with cu := st1.vm.cu - 1 }.setReg d v) with
                                     cu := st1.vm.cu - 1 - 1, pc := tgtPc })) →
      regDeadAt prog.ops d deadCheckDepth tgtPc = true →
      ∃ v' : UInt64,
        stepIr prog sys st1 = .cont ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d v' (idx + 1)) ∧
        (∀ n : Nat,
          match stepIr { prog with ops := prog.ops.set! idx (some (.fusedCmpBranch fb 2)) } sys st2 with
          | .halt c2 vm2 =>
            c2 = .outOfCompute ∧
            (n = 0 ∨ st1.vm.cu - 1 ≤ 0) ∧
            OutcomeObsEq (.halt c2 vm2) (runIrState prog sys n ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d v' (idx + 1)))
          | .contFused2 st2' =>
            ¬ (st1.vm.cu - 1 ≤ 0) ∧
            (match n with
             | 0 => OutcomeObsEq (.halt .outOfCompute { st2.vm with cu := st2.vm.cu - 1, pc := st2.vm.pc + 1 })
                      (runIrState prog sys 0 ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d v' (idx + 1)))
             | m + 1 =>
               ∃ st1'',
                 stepIr prog sys ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d v' (idx + 1)) = .cont st1'' ∧
                 IrStateValid st1'' ∧ IrStateValid st2' ∧
                 RegsWf st1''.vm ∧ RegsWf st2'.vm ∧
                 EqExcept (· == d) st1''.vm st2'.vm ∧
                 regDeadAt prog.ops d deadCheckDepth st1''.vm.pc = true)
          | .cont _ => False) := by
    intro v tgtPc hstep1 heval hstep2 hdeadT
    refine ⟨v, hstep1, fun n => ?_⟩
    have hstepP : stepIr { prog with ops := prog.ops.set! idx (some (.fusedCmpBranch fb 2)) } sys st2 =
        if st2.vm.cu - 1 ≤ 0 then
          .halt .outOfCompute { st2.vm with cu := st2.vm.cu - 1, pc := idx + 1 }
        else
          .contFused2 (IrState.clearWins { st2.vm with cu := st2.vm.cu - 1 - 1, pc := tgtPc }) := by
      unfold stepIr
      have heval' : evalFusedBranch prog.version fb
          { regs := st2.vm.regs, pc := idx, cu := st2.vm.cu - 1, frames := st2.vm.frames, mem := st2.vm.mem } = some tgtPc := by
        simpa [hpc2] using heval
      simp only [hcu2, hpc2, show ¬ (idx ≥ prog.numSlots) by omega, ↓reduceIte,
        getElem_bang_set_bang_self prog.ops idx _ hidx_lt_sz, heval']
    rw [hstepP]
    have hdead_set : EqExcept (· == d)
        { ({ st1.vm with cu := st1.vm.cu - 1 }.setReg d v) with pc := idx + 1 }
        { st2.vm with cu := st2.vm.cu - 1, pc := idx + 1 } := by
      have h1d := EqExcept.setReg_right_dead { st1.vm with cu := st1.vm.cu - 1 } d v
      have hpc_c := EqExcept.with_pc h1d (idx + 1)
      obtain ⟨_, _, _, _, hsz1, hreg1⟩ := hpc_c
      obtain ⟨_, hcu12, hfr12, hmem12, hsz2, hreg2⟩ := heq1
      refine ⟨rfl, hcu12, hfr12, hmem12, hsz1.trans hsz2, ?_⟩
      intro i hi hd
      exact (hreg1 i hi hd).trans (hreg2 i (hsz1 ▸ hi) hd)
    by_cases hcu1 : st2.vm.cu - 1 ≤ 0
    · have hcu1' : st1.vm.cu - 1 ≤ 0 := by rw [hcu_eq]; exact hcu1
      simp only [hcu1, ↓reduceIte]
      refine ⟨trivial, Or.inr hcu1', ?_⟩
      cases n with
      | zero =>
        simp only [runIrState, IrState.setReg]
        exact OutcomeObsEq.of_halt_ne_ok (by decide) hdead_set.symm
      | succ m =>
        simp only [runIrState, stepIr, IrState.setReg, VmState.setReg, hcu1', ↓reduceIte]
        exact OutcomeObsEq.of_halt_ne_ok (by decide) hdead_set.symm
    · have hcu1' : ¬ (st1.vm.cu - 1 ≤ 0) := by rw [hcu_eq]; exact hcu1
      simp only [hcu1, ↓reduceIte]
      refine ⟨hcu1', ?_⟩
      cases n with
      | zero =>
        simp only [runIrState, IrState.setReg, hpc2]
        exact OutcomeObsEq.of_halt_ne_ok (by decide) hdead_set.symm
      | succ m =>
        refine ⟨IrState.clearWins { ({ st1.vm with cu := st1.vm.cu - 1 }.setReg d v) with cu := st1.vm.cu - 1 - 1, pc := tgtPc },
          hstep2 hcu1', irStateValid_init _, irStateValid_init _,
          by simpa [RegsWf, IrState.clearWins, VmState.setReg, array_set_bang_size] using hwf1,
          by simpa [RegsWf, IrState.clearWins] using hwf2, ?_, by simpa [IrState.clearWins] using hdeadT⟩
        have h1d := EqExcept.setReg_right_dead { st1.vm with cu := st1.vm.cu - 1 } d v
        obtain ⟨_, _, _, _, hsz1, hreg1⟩ := h1d
        obtain ⟨_, _, hfr12, hmem12, hsz2, hreg2⟩ := heq1
        dsimp only [IrState.clearWins]
        refine ⟨rfl, by simp [hcu_eq], hfr12, hmem12, hsz1.trans hsz2, ?_⟩
        intro i hi hd
        exact (hreg1 i hi hd).trans (hreg2 i (hsz1 ▸ hi) hd)
  -- Dispatch the 8 fusion patterns of `tryFusePair`
  unfold tryFusePair at hpair
  cases op0 with
  | sbpf insn0 =>
    cases op1 with
    | sbpf insn1 =>
      simp only [tryFuseSbpfPair] at hpair
      cases insn0 with
      | alu64Reg aop dst src =>
        simp only at hpair
        cases hmov : (aop == .mov) with
        | true =>
          have haop := aluOp_beq_mov_true hmov; subst haop
          simp only [hmov, ↓reduceIte] at hpair
          cases insn1 with
          | jcc64Imm cond jdst off imm =>
            simp only at hpair
            split at hpair
            · rename_i hc; injection hpair with hpair; injection hpair with hd hfb; subst dst; subst hfb
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
              obtain ⟨⟨hjd, hne_sd⟩, ⟨hd11, hdT⟩, hdF⟩ := hc
              subst jdst
              have hdl : d.toNat < st1.vm.regs.size := by
                have : d.toNat < 11 := hd11
                unfold RegsWf at hwf1; omega
              have hsr : st1.vm.getReg src = st2.vm.getReg src := eqExcept_getReg_ne heq hne_sd
              have hstep1 : stepIr prog sys st1 =
                  .cont ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d (st2.vm.getReg src) (idx + 1)) := by
                unfold stepIr; simp only [hcu, hpc1, show ¬ (idx ≥ prog.numSlots) by omega, ↓reduceIte,
                  h0, stepSbpfIr, evalAlu64, Insn.slots, IrState.setReg, VmState.getReg]
                rw [show st1.vm.regs[src.toNat]! = st2.vm.regs[src.toNat]! from hsr]
              let taken := evalJcc64 cond (st2.vm.getReg src) (sext32To64 imm)
              let tgtPc := if taken then jumpTargetPc (idx + 1) off else idx + 2
              apply hfinish (st2.vm.getReg src) tgtPc hstep1 (by dsimp only [evalFusedBranch, taken, tgtPc, VmState.getReg]; rfl)
              · intro hcu1'
                unfold stepIr
                simp only [IrState.setReg, VmState.setReg, hcu1', show ¬ (idx + 1 ≥ prog.numSlots) by omega,
                  ↓reduceIte, h1, stepSbpfIr, Insn.slots, vmState_getReg_set_bang_self _ _ _ _ _ _ _ hdl]
                rfl
              · dsimp only [tgtPc]; split <;> assumption
            · cases hpair
          | jcc64Reg cond jdst rhs off =>
            simp only at hpair
            split at hpair
            · rename_i hc; injection hpair with hpair; injection hpair with hd hfb; subst dst; subst hfb
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
              obtain ⟨⟨⟨hjd, hne_sd⟩, hne_rd⟩, ⟨hd11, hdT⟩, hdF⟩ := hc
              subst jdst
              have hdl : d.toNat < st1.vm.regs.size := by have : d.toNat < 11 := hd11; unfold RegsWf at hwf1; omega
              have hsr : st1.vm.getReg src = st2.vm.getReg src := eqExcept_getReg_ne heq hne_sd
              have hrr : st1.vm.getReg rhs = st2.vm.getReg rhs := eqExcept_getReg_ne heq hne_rd
              have hstep1 : stepIr prog sys st1 =
                  .cont ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d (st2.vm.getReg src) (idx + 1)) := by
                unfold stepIr; simp only [hcu, hpc1, show ¬ (idx ≥ prog.numSlots) by omega, ↓reduceIte,
                  h0, stepSbpfIr, evalAlu64, Insn.slots, IrState.setReg, VmState.getReg]
                rw [show st1.vm.regs[src.toNat]! = st2.vm.regs[src.toNat]! from hsr]
              let taken := evalJcc64 cond (st2.vm.getReg src) (st2.vm.getReg rhs)
              let tgtPc := if taken then jumpTargetPc (idx + 1) off else idx + 2
              apply hfinish (st2.vm.getReg src) tgtPc hstep1 (by dsimp only [evalFusedBranch, taken, tgtPc, VmState.getReg]; rfl)
              · intro hcu1'
                unfold stepIr
                simp only [IrState.setReg, VmState.setReg, hcu1', show ¬ (idx + 1 ≥ prog.numSlots) by omega,
                  ↓reduceIte, h1, stepSbpfIr, Insn.slots,
                  vmState_getReg_set_bang_self _ _ _ _ _ _ _ hdl,
                  vmState_getReg_set_bang_ne _ _ _ _ _ _ _ _ hne_rd]
                change IrStepOutcome.cont (IrState.clearWins _) = IrStepOutcome.cont (IrState.clearWins _)
                simp only [show st1.vm.regs[rhs.toNat]! = st2.vm.getReg rhs from hrr, taken, tgtPc]
              · dsimp only [tgtPc]; split <;> assumption
            · cases hpair
          | jcc32Imm cond jdst off imm =>
            simp only at hpair
            split at hpair
            · rename_i hc; injection hpair with hpair; injection hpair with hd hfb; subst dst; subst hfb
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
              obtain ⟨⟨hjd, hne_sd⟩, ⟨hd11, hdT⟩, hdF⟩ := hc
              subst jdst
              have hdl : d.toNat < st1.vm.regs.size := by have : d.toNat < 11 := hd11; unfold RegsWf at hwf1; omega
              have hsr : st1.vm.getReg src = st2.vm.getReg src := eqExcept_getReg_ne heq hne_sd
              have hstep1 : stepIr prog sys st1 =
                  .cont ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d (st2.vm.getReg src) (idx + 1)) := by
                unfold stepIr; simp only [hcu, hpc1, show ¬ (idx ≥ prog.numSlots) by omega, ↓reduceIte,
                  h0, stepSbpfIr, evalAlu64, Insn.slots, IrState.setReg, VmState.getReg]
                rw [show st1.vm.regs[src.toNat]! = st2.vm.regs[src.toNat]! from hsr]
              let taken := evalJcc32 cond (st2.vm.getReg src) (sext32To64 imm)
              let tgtPc := if taken then jumpTargetPc (idx + 1) off else idx + 2
              apply hfinish (st2.vm.getReg src) tgtPc hstep1 (by dsimp only [evalFusedBranch, taken, tgtPc, VmState.getReg]; rfl)
              · intro hcu1'
                unfold stepIr
                simp only [IrState.setReg, VmState.setReg, hcu1', show ¬ (idx + 1 ≥ prog.numSlots) by omega,
                  ↓reduceIte, h1, stepSbpfIr, Insn.slots, vmState_getReg_set_bang_self _ _ _ _ _ _ _ hdl]
                rfl
              · dsimp only [tgtPc]; split <;> assumption
            · cases hpair
          | jcc32Reg cond jdst rhs off =>
            simp only at hpair
            split at hpair
            · rename_i hc; injection hpair with hpair; injection hpair with hd hfb; subst dst; subst hfb
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
              obtain ⟨⟨⟨hjd, hne_sd⟩, hne_rd⟩, ⟨hd11, hdT⟩, hdF⟩ := hc
              subst jdst
              have hdl : d.toNat < st1.vm.regs.size := by have : d.toNat < 11 := hd11; unfold RegsWf at hwf1; omega
              have hsr : st1.vm.getReg src = st2.vm.getReg src := eqExcept_getReg_ne heq hne_sd
              have hrr : st1.vm.getReg rhs = st2.vm.getReg rhs := eqExcept_getReg_ne heq hne_rd
              have hstep1 : stepIr prog sys st1 =
                  .cont ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d (st2.vm.getReg src) (idx + 1)) := by
                unfold stepIr; simp only [hcu, hpc1, show ¬ (idx ≥ prog.numSlots) by omega, ↓reduceIte,
                  h0, stepSbpfIr, evalAlu64, Insn.slots, IrState.setReg, VmState.getReg]
                rw [show st1.vm.regs[src.toNat]! = st2.vm.regs[src.toNat]! from hsr]
              let taken := evalJcc32 cond (st2.vm.getReg src) (st2.vm.getReg rhs)
              let tgtPc := if taken then jumpTargetPc (idx + 1) off else idx + 2
              apply hfinish (st2.vm.getReg src) tgtPc hstep1 (by dsimp only [evalFusedBranch, taken, tgtPc, VmState.getReg]; rfl)
              · intro hcu1'
                unfold stepIr
                simp only [IrState.setReg, VmState.setReg, hcu1', show ¬ (idx + 1 ≥ prog.numSlots) by omega,
                  ↓reduceIte, h1, stepSbpfIr, Insn.slots,
                  vmState_getReg_set_bang_self _ _ _ _ _ _ _ hdl,
                  vmState_getReg_set_bang_ne _ _ _ _ _ _ _ _ hne_rd]
                change IrStepOutcome.cont (IrState.clearWins _) = IrStepOutcome.cont (IrState.clearWins _)
                simp only [show st1.vm.regs[rhs.toNat]! = st2.vm.getReg rhs from hrr, taken, tgtPc]
              · dsimp only [tgtPc]; split <;> assumption
            · cases hpair
          | _ => simp at hpair
        | false =>
          have hnotmov : (aop != .mov) = true := aluOp_beq_mov_false_bne hmov
          simp only [hmov, Bool.false_eq_true, ↓reduceIte] at hpair
          cases insn1 with
          | jcc64Imm cond jdst off cmpImm =>
            simp only at hpair
            split at hpair
            · rename_i hc; injection hpair with hpair; injection hpair with hd hfb; subst dst; subst hfb
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
              obtain ⟨⟨htot, hjd⟩, ⟨hd11, hdT⟩, hdF⟩ := hc
              subst jdst
              have hvm_eq : st1.vm = st2.vm := by
                rcases hagree with hnr | heqv
                · simp [opReadsReg, insnReadsReg, hnotmov] at hnr
                · exact heqv
              have hdl : d.toNat < st1.vm.regs.size := by have : d.toNat < 11 := hd11; unfold RegsWf at hwf1; omega
              obtain ⟨v, hv⟩ := evalAlu64_total prog.version aop false (st2.vm.getReg d) (st2.vm.getReg src) htot
              have hv1 : evalAlu64 prog.version aop false st1.vm.regs[d.toNat]! st1.vm.regs[src.toNat]! = some v := by
                simpa [VmState.getReg, hvm_eq] using hv
              have hstep1 : stepIr prog sys st1 =
                  .cont ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d v (idx + 1)) := by
                unfold stepIr; simp only [hcu, hpc1, show ¬ (idx ≥ prog.numSlots) by omega, ↓reduceIte,
                  h0, stepSbpfIr, Insn.slots, VmState.getReg, hv1]
              let taken := evalJcc64 cond v (sext32To64 cmpImm)
              let tgtPc := if taken then jumpTargetPc (idx + 1) off else idx + 2
              apply hfinish v tgtPc hstep1 (by dsimp only [evalFusedBranch, taken, tgtPc]; rw [show ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg d = st2.vm.getReg d from rfl, show ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src = st2.vm.getReg src from rfl, hv])
              · intro hcu1'
                unfold stepIr
                simp only [IrState.setReg, VmState.setReg, hcu1', show ¬ (idx + 1 ≥ prog.numSlots) by omega,
                  ↓reduceIte, h1, stepSbpfIr, Insn.slots, vmState_getReg_set_bang_self _ _ _ _ _ _ _ hdl]
                rfl
              · dsimp only [tgtPc]; split <;> assumption
            · cases hpair
          | jcc64Reg cond jdst rhs off =>
            simp only at hpair
            split at hpair
            · rename_i hc; injection hpair with hpair; injection hpair with hd hfb; subst dst; subst hfb
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
              obtain ⟨⟨⟨htot, hjd⟩, hne_rd⟩, ⟨hd11, hdT⟩, hdF⟩ := hc
              subst jdst
              have hvm_eq : st1.vm = st2.vm := by
                rcases hagree with hnr | heqv
                · simp [opReadsReg, insnReadsReg, hnotmov] at hnr
                · exact heqv
              have hdl : d.toNat < st1.vm.regs.size := by have : d.toNat < 11 := hd11; unfold RegsWf at hwf1; omega
              obtain ⟨v, hv⟩ := evalAlu64_total prog.version aop false (st2.vm.getReg d) (st2.vm.getReg src) htot
              have hv1 : evalAlu64 prog.version aop false st1.vm.regs[d.toNat]! st1.vm.regs[src.toNat]! = some v := by
                simpa [VmState.getReg, hvm_eq] using hv
              have hstep1 : stepIr prog sys st1 =
                  .cont ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d v (idx + 1)) := by
                unfold stepIr; simp only [hcu, hpc1, show ¬ (idx ≥ prog.numSlots) by omega, ↓reduceIte,
                  h0, stepSbpfIr, Insn.slots, VmState.getReg, hv1]
              let taken := evalJcc64 cond v (st2.vm.getReg rhs)
              let tgtPc := if taken then jumpTargetPc (idx + 1) off else idx + 2
              apply hfinish v tgtPc hstep1 (by dsimp only [evalFusedBranch, taken, tgtPc]; rw [show ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg d = st2.vm.getReg d from rfl, show ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src = st2.vm.getReg src from rfl, show ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg rhs = st2.vm.getReg rhs from rfl, hv])
              · intro hcu1'
                unfold stepIr
                simp only [IrState.setReg, VmState.setReg, hcu1', show ¬ (idx + 1 ≥ prog.numSlots) by omega,
                  ↓reduceIte, h1, stepSbpfIr, Insn.slots,
                  vmState_getReg_set_bang_self _ _ _ _ _ _ _ hdl,
                  vmState_getReg_set_bang_ne _ _ _ _ _ _ _ _ hne_rd]
                change IrStepOutcome.cont (IrState.clearWins _) = IrStepOutcome.cont (IrState.clearWins _)
                simp only [show st1.vm.regs[rhs.toNat]! = st2.vm.getReg rhs by rw [hvm_eq]; rfl, taken, tgtPc]
              · dsimp only [tgtPc]; split <;> assumption
            · cases hpair
          | _ => simp at hpair
      | alu64Imm aop dst aluImm =>
        simp only at hpair
        cases insn1 with
        | jcc64Imm cond jdst off cmpImm =>
          simp only at hpair
          split at hpair
          · rename_i hc; injection hpair with hpair; injection hpair with hd hfb; subst dst; subst hfb
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨⟨htot, hjd⟩, ⟨hd11, hdT⟩, hdF⟩ := hc
            subst jdst
            have hdl : d.toNat < st1.vm.regs.size := by have : d.toNat < 11 := hd11; unfold RegsWf at hwf1; omega
            obtain ⟨v, hv⟩ := evalAlu64_total prog.version aop true (st2.vm.getReg d) (sext32To64 aluImm) htot
            have hv1 : evalAlu64 prog.version aop true st1.vm.regs[d.toNat]! (sext32To64 aluImm) = some v := by
              rcases hagree with hnr | hvm_eq
              · simp only [opReadsReg, insnReadsReg, Bool.and_eq_false_iff, beq_self_eq_true, Bool.true_eq_false, or_false] at hnr
                have := aluOp_bne_mov_false hnr; subst this; simpa [evalAlu64] using hv
              · simpa [VmState.getReg, hvm_eq] using hv
            have hstep1 : stepIr prog sys st1 =
                .cont ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d v (idx + 1)) := by
              unfold stepIr; simp only [hcu, hpc1, show ¬ (idx ≥ prog.numSlots) by omega, ↓reduceIte,
                h0, stepSbpfIr, Insn.slots, VmState.getReg, hv1]
            let taken := evalJcc64 cond v (sext32To64 cmpImm)
            let tgtPc := if taken then jumpTargetPc (idx + 1) off else idx + 2
            apply hfinish v tgtPc hstep1 (by dsimp only [evalFusedBranch, taken, tgtPc]; rw [show ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg d = st2.vm.getReg d from rfl, hv])
            · intro hcu1'
              unfold stepIr
              simp only [IrState.setReg, VmState.setReg, hcu1', show ¬ (idx + 1 ≥ prog.numSlots) by omega,
                ↓reduceIte, h1, stepSbpfIr, Insn.slots, vmState_getReg_set_bang_self _ _ _ _ _ _ _ hdl]
              rfl
            · dsimp only [tgtPc]; split <;> assumption
          · cases hpair
        | jcc64Reg cond jdst rhs off =>
          simp only at hpair
          split at hpair
          · rename_i hc; injection hpair with hpair; injection hpair with hd hfb; subst dst; subst hfb
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
            obtain ⟨⟨⟨htot, hjd⟩, hne_rd⟩, ⟨hd11, hdT⟩, hdF⟩ := hc
            subst jdst
            have hdl : d.toNat < st1.vm.regs.size := by have : d.toNat < 11 := hd11; unfold RegsWf at hwf1; omega
            have hrr : st1.vm.getReg rhs = st2.vm.getReg rhs := eqExcept_getReg_ne heq hne_rd
            obtain ⟨v, hv⟩ := evalAlu64_total prog.version aop true (st2.vm.getReg d) (sext32To64 aluImm) htot
            have hv1 : evalAlu64 prog.version aop true st1.vm.regs[d.toNat]! (sext32To64 aluImm) = some v := by
              rcases hagree with hnr | hvm_eq
              · simp only [opReadsReg, insnReadsReg, Bool.and_eq_false_iff, beq_self_eq_true, Bool.true_eq_false, or_false] at hnr
                have := aluOp_bne_mov_false hnr; subst this; simpa [evalAlu64] using hv
              · simpa [VmState.getReg, hvm_eq] using hv
            have hstep1 : stepIr prog sys st1 =
                .cont ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }.setReg d v (idx + 1)) := by
              unfold stepIr; simp only [hcu, hpc1, show ¬ (idx ≥ prog.numSlots) by omega, ↓reduceIte,
                h0, stepSbpfIr, Insn.slots, VmState.getReg, hv1]
            let taken := evalJcc64 cond v (st2.vm.getReg rhs)
            let tgtPc := if taken then jumpTargetPc (idx + 1) off else idx + 2
            apply hfinish v tgtPc hstep1 (by dsimp only [evalFusedBranch, taken, tgtPc]; rw [show ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg d = st2.vm.getReg d from rfl, show ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg rhs = st2.vm.getReg rhs from rfl, hv])
            · intro hcu1'
              unfold stepIr
              simp only [IrState.setReg, VmState.setReg, hcu1', show ¬ (idx + 1 ≥ prog.numSlots) by omega,
                ↓reduceIte, h1, stepSbpfIr, Insn.slots,
                vmState_getReg_set_bang_self _ _ _ _ _ _ _ hdl,
                vmState_getReg_set_bang_ne _ _ _ _ _ _ _ _ hne_rd]
              change IrStepOutcome.cont (IrState.clearWins _) = IrStepOutcome.cont (IrState.clearWins _)
              simp only [show st1.vm.regs[rhs.toNat]! = st2.vm.getReg rhs from hrr, taken, tgtPc]
            · dsimp only [tgtPc]; split <;> assumption
          · cases hpair
        | _ => simp at hpair
      | _ => simp at hpair
    | _ => simp at hpair
  | _ => simp at hpair

/-- Single-site `tryFuseAt` universal observational simulation! -/
theorem tryFuseAt_sound {prog prog' : IrProg} {idx : Nat}
    (hfuse : tryFuseAt prog idx = some prog')
    {sys : SyscallHandler} (hsys : SyscallWf sys) :
    ∀ (fuel : Nat) (st : VmState), RegsWf st →
      OutcomeObsEq (runIrFuel prog' sys fuel st) (runIrFuel prog sys fuel st) := by
  -- Extract exact fusion parameters from `tryFuseAt`
  unfold tryFuseAt at hfuse
  split at hfuse
  case isFalse => cases hfuse
  case isTrue hbounds =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
  obtain ⟨hidx_slots, hidx_sz⟩ := hbounds
  cases h0 : prog.ops[idx]! with
  | none => simp [h0] at hfuse
  | some op0 =>
    cases h1 : prog.ops[idx + 1]! with
    | none => simp [h0, h1] at hfuse
    | some op1 =>
      simp only [h0, h1] at hfuse
      cases hpair : tryFusePair prog.ops idx op0 op1 with
      | none => simp [hpair] at hfuse
      | some res =>
        rcases res with ⟨d, fb⟩
        simp only [hpair, Option.some.injEq] at hfuse
        subst hfuse
        let prog' : IrProg := { prog with ops := prog.ops.set! idx (some (.fusedCmpBranch fb 2)) }
        have hidx_lt_sz : idx < prog.ops.size := by omega
        have hnone : ∀ pc : Nat, prog'.ops[pc]!.isNone = prog.ops[pc]!.isNone := by
          intro pc
          by_cases heq : pc = idx
          · subst heq
            have hset : prog'.ops[pc]! = some (.fusedCmpBranch fb 2) :=
              getElem_bang_set_bang_self prog.ops pc _ hidx_lt_sz
            rw [hset, h0]; rfl
          · have hset : prog'.ops[pc]! = prog.ops[pc]! :=
              getElem_bang_set_bang_ne prog.ops idx pc _ heq
            rw [hset]
        have hstrong : ∀ (bound fuel : Nat) (st1 st2 : IrState),
            fuel ≤ bound →
            IrStateValid st1 → IrStateValid st2 →
            RegsWf st1.vm → RegsWf st2.vm →
            (st1.vm = st2.vm ∨ (EqExcept (· == d) st1.vm st2.vm ∧ ∃ depth, regDeadAt prog.ops d depth st1.vm.pc = true)) →
            OutcomeObsEq (runIrState prog' sys fuel st2) (runIrState prog sys fuel st1) := by
          intro bound
          induction bound with
          | zero =>
            intro fuel st1 st2 hle _ _ _ _ hrel
            have h0f : fuel = 0 := by omega
            subst h0f
            simp only [runIrState]
            rcases hrel with hvm | ⟨heq, _⟩
            · rw [hvm]; exact OutcomeObsEq.refl _
            · exact OutcomeObsEq.of_halt_ne_ok (by decide) heq.symm
          | succ b ih =>
            intro fuel st1 st2 hle hv1 hv2 hwf1 hwf2 hrel
            cases fuel with
            | zero =>
              simp only [runIrState]
              rcases hrel with hvm | ⟨heq, _⟩
              · rw [hvm]; exact OutcomeObsEq.refl _
              · exact OutcomeObsEq.of_halt_ne_ok (by decide) heq.symm
            | succ n =>
              by_cases hpc_idx : st1.vm.pc = idx
              · -- Case A: executing at the fusion site `idx`!
                have heq : EqExcept (· == d) st1.vm st2.vm := by
                  rcases hrel with hvm | ⟨heq, _⟩
                  · exact EqExcept.of_eq hvm
                  · exact heq
                by_cases hcu : st1.vm.cu ≤ 0
                · have hcu2 : st2.vm.cu ≤ 0 := by rw [← heq.2.1]; exact hcu
                  simp only [runIrState, stepIr, hcu, hcu2, ↓reduceIte]
                  exact OutcomeObsEq.of_halt_ne_ok (by decide) heq.symm
                · have hagree : opReadsReg op0 d = false ∨ st1.vm = st2.vm := by
                    rcases hrel with hvm | ⟨_, depth, hdead⟩
                    · exact Or.inr hvm
                    · cases depth with
                      | zero => simp [regDeadAt] at hdead
                      | succ dp =>
                        simp only [regDeadAt, hpc_idx, h0] at hdead
                        cases hr0 : opReadsReg op0 d with
                        | true => simp [hr0] at hdead
                        | false => exact Or.inl rfl
                  obtain ⟨v, hst1, hsim2⟩ :=
                    tryFusePair_exec_sim hidx_slots hidx_sz h0 h1 hpair sys hwf1 hpc_idx heq hagree hcu
                  have hsim2n := hsim2 n
                  simp only [runIrState, hst1]
                  cases hst2 : stepIr prog' sys st2 with
                  | halt c2 vm2 =>
                    dsimp only [prog'] at hst2
                    simp only [hst2] at hsim2n
                    exact hsim2n.2.2
                  | cont st2' =>
                    dsimp only [prog'] at hst2
                    simp only [hst2] at hsim2n
                  | contFused2 st2' =>
                    dsimp only [prog'] at hst2
                    simp only [hst2] at hsim2n
                    obtain ⟨_, hcont⟩ := hsim2n
                    cases n with
                    | zero => exact hcont
                    | succ m =>
                      obtain ⟨st1'', hst1'', hv1'', hv2'', hwf1'', hwf2'', heq'', hdead''⟩ := hcont
                      simp only [runIrState, hst1'']
                      exact ih m st1'' st2' (by omega) hv1'' hv2'' hwf1'' hwf2''
                        (Or.inr ⟨heq'', deadCheckDepth, hdead''⟩)
              · -- Case B: executing away from `idx`, where `prog'` and `prog` have identical ops!
                have hop_same : prog'.ops[st1.vm.pc]! = prog.ops[st1.vm.pc]! :=
                  getElem_bang_set_bang_ne prog.ops idx st1.vm.pc _ hpc_idx
                rcases hrel with hvm | ⟨heq, depth, hdead⟩
                · -- Subcase B1: exact VM state equality `st1.vm = st2.vm`!
                  have hstep := stepIr_same_op_eq (prog1 := prog') (prog2 := prog) sys rfl rfl hnone
                    hv2 hv1 hvm.symm (by rw [← hvm]; exact hop_same)
                  simp only [runIrState]
                  cases h2 : stepIr prog' sys st2 with
                  | halt c2 vm2 =>
                    cases h1s : stepIr prog sys st1 with
                    | halt c1 vm1 =>
                      simp only [h2, h1s] at hstep
                      rcases hstep with ⟨rfl, rfl⟩; exact OutcomeObsEq.refl _
                    | cont _ | contFused2 _ => simp only [h2, h1s] at hstep
                  | cont st2' =>
                    cases h1s : stepIr prog sys st1 with
                    | cont st1' =>
                      simp only [h2, h1s] at hstep
                      have hv1' := (stepIr_preserves_valid prog sys hv1).1 h1s
                      have hv2' := (stepIr_preserves_valid prog' sys hv2).1 h2
                      have hwf1' := (stepIr_preserves_regsWf prog hsys hwf1).1 h1s
                      have hwf2' := (stepIr_preserves_regsWf prog' hsys hwf2).1 h2
                      exact ih n st1' st2' (by omega) hv1' hv2' hwf1' hwf2' (Or.inl hstep.symm)
                    | halt _ _ | contFused2 _ => simp only [h2, h1s] at hstep
                  | contFused2 st2' =>
                    cases h1s : stepIr prog sys st1 with
                    | contFused2 st1' =>
                      simp only [h2, h1s] at hstep
                      cases n with
                      | zero => simp [hvm]; exact OutcomeObsEq.refl _
                      | succ m =>
                        have hv1' := (stepIr_preserves_valid prog sys hv1).2 h1s
                        have hv2' := (stepIr_preserves_valid prog' sys hv2).2 h2
                        have hwf1' := (stepIr_preserves_regsWf prog hsys hwf1).2 h1s
                        have hwf2' := (stepIr_preserves_regsWf prog' hsys hwf2).2 h2
                        exact ih m st1' st2' (by omega) hv1' hv2' hwf1' hwf2' (Or.inl hstep.symm)
                    | halt _ _ | cont _ => simp only [h2, h1s] at hstep
                · -- Subcase B2: dead-register `EqExcept (· == d)` simulation!
                  cases depth with
                  | zero => simp [regDeadAt] at hdead
                  | succ dp =>
                    simp only [regDeadAt] at hdead
                    cases hop_cur : prog.ops[st1.vm.pc]! with
                    | none => simp [hop_cur] at hdead
                    | some op =>
                      simp only [hop_cur] at hdead
                      have hnotr : opReadsReg op d = false := by
                        cases hr : opReadsReg op d
                        · rfl
                        · simp [hr] at hdead
                      simp only [hnotr, Bool.false_eq_true, ↓reduceIte] at hdead
                      have hop2 : prog'.ops[st2.vm.pc]! = some op := by
                        rw [← heq.1, hop_same, hop_cur]
                      by_cases hkill : opKillsReg op d = true
                      · -- `op` kills `d`, restoring EXACT equality `st1'.vm = st2'.vm`!
                        have hk := stepIr_eqExcept_kill prog prog' sys d op rfl rfl
                          hv1 hv2 heq hop_cur hop2 hkill
                        simp only [runIrState]
                        cases h1s : stepIr prog sys st1 with
                        | halt c1 vm1 =>
                          cases h2 : stepIr prog' sys st2 with
                          | halt c2 vm2 => simp only [h1s, h2] at hk; exact hk.symm
                          | cont _ | contFused2 _ => simp only [h1s, h2] at hk
                        | cont st1' =>
                          cases h2 : stepIr prog' sys st2 with
                          | cont st2' =>
                            simp only [h1s, h2] at hk
                            have hv1' := (stepIr_preserves_valid prog sys hv1).1 h1s
                            have hv2' := (stepIr_preserves_valid prog' sys hv2).1 h2
                            have hwf1' := (stepIr_preserves_regsWf prog hsys hwf1).1 h1s
                            have hwf2' := (stepIr_preserves_regsWf prog' hsys hwf2).1 h2
                            exact ih n st1' st2' (by omega) hv1' hv2' hwf1' hwf2' (Or.inl hk)
                          | halt _ _ | contFused2 _ => simp only [h1s, h2] at hk
                        | contFused2 _ =>
                          cases h2 : stepIr prog' sys st2 <;> simp only [h1s, h2] at hk
                      · -- `op` neither reads nor kills `d`: propagate `EqExcept (· == d)` to successor!
                        have hkf : opKillsReg op d = false := Bool.eq_false_iff.mpr hkill
                        simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hdead
                        cases hsucc : opSuccPcs op st1.vm.pc with
                        | none => simp [hsucc] at hdead
                        | some succs =>
                          simp only [hsucc, List.all_eq_true] at hdead
                          have hs := stepIr_eqExcept_prop prog prog' sys d op succs rfl rfl
                            hv1 hv2 heq hop_cur hop2 hnotr hsucc
                          simp only [runIrState]
                          cases h1s : stepIr prog sys st1 with
                          | halt c1 vm1 =>
                            cases h2 : stepIr prog' sys st2 with
                            | halt c2 vm2 => simp only [h1s, h2] at hs; exact hs.symm
                            | cont _ | contFused2 _ => simp only [h1s, h2] at hs
                          | cont st1' =>
                            cases h2 : stepIr prog' sys st2 with
                            | cont st2' =>
                              simp only [h1s, h2] at hs
                              obtain ⟨heq', hmem'⟩ := hs
                              have hv1' := (stepIr_preserves_valid prog sys hv1).1 h1s
                              have hv2' := (stepIr_preserves_valid prog' sys hv2).1 h2
                              have hwf1' := (stepIr_preserves_regsWf prog hsys hwf1).1 h1s
                              have hwf2' := (stepIr_preserves_regsWf prog' hsys hwf2).1 h2
                              exact ih n st1' st2' (by omega) hv1' hv2' hwf1' hwf2'
                                (Or.inr ⟨heq', dp, hdead st1'.vm.pc hmem'⟩)
                            | halt _ _ | contFused2 _ => simp only [h1s, h2] at hs
                          | contFused2 st1' =>
                            cases h2 : stepIr prog' sys st2 with
                            | contFused2 st2' =>
                              simp only [h1s, h2] at hs
                              obtain ⟨heq', hmem'⟩ := hs
                              cases n with
                              | zero =>
                                have h0eq : EqExcept (· == d)
                                    { st1.vm with cu := st1.vm.cu - 1, pc := st1.vm.pc + 1 }
                                    { st2.vm with cu := st2.vm.cu - 1, pc := st2.vm.pc + 1 } := by
                                  rw [heq.1, heq.2.1]
                                  exact eqExcept_with_cu_pc heq (st2.vm.cu - 1) (st2.vm.pc + 1)
                                exact OutcomeObsEq.of_halt_ne_ok (by decide) h0eq.symm
                              | succ m =>
                                have hv1' := (stepIr_preserves_valid prog sys hv1).2 h1s
                                have hv2' := (stepIr_preserves_valid prog' sys hv2).2 h2
                                have hwf1' := (stepIr_preserves_regsWf prog hsys hwf1).2 h1s
                                have hwf2' := (stepIr_preserves_regsWf prog' hsys hwf2).2 h2
                                exact ih m st1' st2' (by omega) hv1' hv2' hwf1' hwf2'
                                  (Or.inr ⟨heq', dp, hdead st1'.vm.pc hmem'⟩)
                            | halt _ _ | cont _ => simp only [h1s, h2] at hs
        intro fuel st hwf
        exact hstrong fuel fuel { vm := st } { vm := st } (Nat.le_refl _)
          (irStateValid_init st) (irStateValid_init st) hwf hwf (Or.inl rfl)

private theorem fuseCmpBranchAux_sound {sys : SyscallHandler} (hsys : SyscallWf sys) :
    ∀ (k : Nat) (prog : IrProg) (fuel : Nat) (st : VmState), RegsWf st →
      OutcomeObsEq (runIrFuel (fuseCmpBranchAux k prog) sys fuel st) (runIrFuel prog sys fuel st)
  | 0, _, _, _, _ => OutcomeObsEq.refl _
  | k + 1, prog, fuel, st, hwf => by
    simp only [fuseCmpBranchAux]
    cases hf : tryFuseAt prog k with
    | none => exact fuseCmpBranchAux_sound hsys k prog fuel st hwf
    | some prog1 =>
      have h1 := tryFuseAt_sound hf hsys fuel st hwf
      have h2 := fuseCmpBranchAux_sound hsys k prog1 fuel st hwf
      exact h2.trans h1

/-- **Universal Soundness of `fuseCmpBranch`:**
    Backward sweep of dead-temp `[mov/alu, jcc]` fusion preserves exact observable
    execution semantics (`OutcomeObsEq`) for ALL programs `prog`! -/
theorem fuseCmpBranch_sound (prog : IrProg) {sys : SyscallHandler} (hsys : SyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq (runIrFuel (fuseCmpBranch prog) sys fuel st) (runIrFuel prog sys fuel st) :=
  fuseCmpBranchAux_sound hsys prog.ops.size prog fuel st hwf

/-- **Universal Pass 1 Soundness Theorem (`peephole_sound`):**
    For ALL sBPF IR programs `prog`, well-formed syscall handlers `sys`, fuel `fuel`, and
    architectural VM states `st` (`11 ≤ st.regs.size`), `peephole prog` preserves exact
    `ExitCode`, exact remaining compute units `cu` (consensus-exact Solana metering!),
    exact guest memory `mem`, exact `frames`, exact `pc`, and exact return value `r0`! -/
theorem peephole_sound (prog : IrProg) {sys : SyscallHandler} (hsys : SyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq (runIrFuel (peephole prog) sys fuel st) (runIrFuel prog sys fuel st) := by
  unfold peephole
  have h1 := fuseCmpBranch_sound (elimIdentities prog) hsys fuel st hwf
  rw [elimIdentities_exact prog sys fuel st] at h1
  exact h1

end Trjitt.Pass.Peephole
