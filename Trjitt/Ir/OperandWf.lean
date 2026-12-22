import Trjitt.AxiomGate
import Trjitt.Ir.PackedSem

/-!
# Operand well-formedness of `PackedIrProg` slots (`Trjitt.Ir.OperandWf`)

`PackedIrWf` constrains only the slab sizes and the entry point. The native backends are
correct on a smaller set of programs: the operand shapes the sBPF verifier admits, together
with the lowered and fused forms the optimizer derives from them. `OperandWf` is that set, as a
decidable per-slot predicate, and `verifyProgramWithConfig_liftWithRaw_operandWf` shows every
lifted verified program is in it.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf

/-! ## 1. The per-slot predicate -/

/-- A register an op may write: `r0..r9`. -/
@[inline] def wregOk (r : Reg) : Bool := decide (r.toNat < 10)

/-- A register an op may read: `r0..r10`. -/
@[inline] def rregOk (r : Reg) : Bool := decide (r.toNat < 11)

/-- A window slot index: `0` or `1`. -/
@[inline] def winSlotOk (ws : UInt8) : Bool := decide (ws.toNat < 2)

/-- 64-bit register-register ALU ops with a decoding. `hor64` exists only with an immediate. -/
def alu64RegOpOk : AluOp → Bool
  | .hor64 => false
  | _ => true

/-- 32-bit ALU ops with a decoding. `evalAlu32` is `none` on the other three. -/
def alu32OpOk : AluOp → Bool
  | .uhmul | .shmul | .hor64 => false
  | _ => true

/-- The divisions, which trap on a zero divisor. -/
def aluTraps : AluOp → Bool
  | .div | .mod | .sdiv | .smod => true
  | _ => false

/-- A direct jump from `pc` with offset `off` lands on a slot of the program. -/
@[inline] def jumpOk (numSlots pc : Nat) (off : Int16) : Bool :=
  decide (jumpTargetPc pc off < numSlots)

/-- Slot span of a macro (`0` encodes `1`, as in `stepMacroOp`). -/
@[inline] def macroSpan (spanSlots : UInt8) : Nat :=
  if spanSlots == 0 then 1 else spanSlots.toNat

/-- Operand facts of one `macroOp`, per kind, under the operand ABI documented at `stepMacroOp`:
    destinations are `r0..r9`, sources `r0..r10`, window slots `0..1`. A kind whose guest step
    charges one fixed cost needs that cost to be the larger of the two encoded costs, because
    the block header debits the larger one. -/
def macroOperandOk (kind : MacroKind) (cuTaken cuAlt r0 r1 r2 r3 : UInt8)
    (arg0 : UInt32) : Bool :=
  let ct := decodeMacroCu cuTaken
  let ca := decodeMacroCu cuAlt
  match kind with
  | .rot64Imm | .rot32Imm | .sextShift64 | .ubfx64 | .leaImm64 =>
    wregOk r0 && rregOk r1 && decide (ca ≤ ct)
  | .zextShift64 =>
    wregOk r0 && rregOk r1 && decide (ca ≤ ct) && (arg0 == 8 || arg0 == 16 || arg0 == 32)
  | .shiftAdd64 => wregOk r0 && rregOk r1 && rregOk r2 && decide (ca ≤ ct)
  | .csel64 =>
    wregOk r0 && rregOk r1 && rregOk r2 && rregOk r3 &&
      ((((arg0 >>> 8) &&& 1) == 1) || rregOk ((arg0 >>> 16) &&& 0xFF).toUInt8)
  | .boolCset64 =>
    wregOk r0 && rregOk r1 && ((((arg0 >>> 8) &&& 1) == 1) || rregOk r2)
  | .satSub64 | .uMin64 | .uMax64 => wregOk r0 && rregOk r1 && rregOk r2
  | .u128Add | .u128Sub => wregOk r0 && wregOk r1 && r0 != r1 && rregOk r2 && rregOk r3
  | .constUdiv64 | .constUdiv32 => wregOk r0 && decide (ca ≤ ct)
  | .pubkeyEqBranch => winSlotOk r0 && winSlotOk r1
  | .winLoadPair64 => winSlotOk r0 && wregOk r1 && wregOk r2 && decide (max ct ca = 2)
  | .winStorePair64 => winSlotOk r0 && rregOk r1 && rregOk r2 && decide (max ct ca = 2)

/-- The constants of one `macroOp`, per kind: shift amounts and field positions the guest instructions can encode, a divisor other
    than zero, and prices of selecting macros below 16, which is encoded as 0. -/
def macroArgsOk (kind : MacroKind) (cuTaken cuAlt r2 : UInt8) (arg0 arg1 : UInt32) : Bool :=
  match kind with
  | .rot64Imm => decide (1 ≤ arg0.toNat) && decide (arg0.toNat < 64)
  | .rot32Imm => decide (1 ≤ arg0.toNat) && decide (arg0.toNat < 32)
  | .sextShift64 => arg0 == 8 || arg0 == 16 || arg0 == 32
  | .ubfx64 => decide (1 ≤ arg1.toNat) && decide (arg1.toNat < 64) && decide (arg0.toNat + arg1.toNat ≤ 64)
  | .shiftAdd64 => decide (arg0.toNat < 64)
  | .csel64 => cuTaken != 0 && cuAlt != 0 && rregOk ((arg0 >>> 16) &&& 0xFF).toUInt8
  | .boolCset64 => cuTaken != 0 && cuAlt != 0 && rregOk r2
  | .satSub64 | .uMin64 | .uMax64 | .u128Add | .u128Sub => cuTaken != 0 && cuAlt != 0
  | .constUdiv64 | .constUdiv32 => arg1 != 0
  | _ => true

/-- Operand well-formedness of the op at slot `pc` of a `numSlots`-slot program of version `ver`.

    * registers written are `r0..r9`, except `add64 r10, imm` where the version has dynamic frames;
    * registers read are `r0..r10`;
    * ALU ops are ones the decoder produces for their class;
    * direct jump targets are slots of the program;
    * a `nop` costs one unit;
    * the ALU op of a `fusedCmpBranch` does not trap, and the constants of a macro satisfy `macroArgsOk`;
    * a multi-slot op ends inside the program. -/
def IrOpView.operandOk (ver : Version) (numSlots pc : Nat) : IrOpView → Bool
  | .empty => true
  | .alu64Imm op dst _ =>
    wregOk dst || (dst == 10 && op == .add && ver.manualStackFrameBump)
  | .alu64Reg op dst src => wregOk dst && rregOk src && alu64RegOpOk op
  | .alu32Imm op dst _ => wregOk dst && alu32OpOk op
  | .alu32Reg op dst src => wregOk dst && rregOk src && alu32OpOk op
  | .endian _ dst => wregOk dst
  | .lddw dst _ => wregOk dst && decide (pc + 2 ≤ numSlots)
  | .ldx _ dst src _ => wregOk dst && rregOk src
  | .stx _ dst src _ => rregOk dst && rregOk src
  | .stImm _ dst _ _ => rregOk dst
  | .ja off => jumpOk numSlots pc off
  | .jcc64Imm _ dst off _ => rregOk dst && jumpOk numSlots pc off
  | .jcc64Reg _ dst src off => rregOk dst && rregOk src && jumpOk numSlots pc off
  | .jcc32Imm _ dst off _ => rregOk dst && jumpOk numSlots pc off
  | .jcc32Reg _ dst src off => rregOk dst && rregOk src && jumpOk numSlots pc off
  | .callImm _ => true
  | .callSyscall _ => true
  | .callReg r => rregOk r
  | .exit => true
  | .nop c => decide (c.toNat ≤ 1)
  | .frameBump _ => true
  | .fastFrameLoad _ dst _ => wregOk dst
  | .fastFrameStoreReg _ src _ => rregOk src
  | .fastFrameStoreImm _ _ _ => true
  | .checkedWindow ws _ base _ _ => winSlotOk ws && rregOk base
  | .fastWinLoad ws _ dst base _ _ => winSlotOk ws && wregOk dst && rregOk base
  | .fastWinStoreReg ws _ base src _ _ => winSlotOk ws && rregOk base && rregOk src
  | .fastWinStoreImm ws _ base _ _ _ => winSlotOk ws && rregOk base
  | .fusedCmpBranch is32 isImm aluOp _ dst src brOff _ _ =>
    !aluTraps aluOp && wregOk dst && (isImm || rregOk src) &&
      (if is32 then alu32OpOk aluOp else (isImm || alu64RegOpOk aluOp)) &&
      jumpOk numSlots (pc + 1) brOff && decide (pc + 2 ≤ numSlots)
  | .macroOp kind spanSlots cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 =>
    macroOperandOk kind cuTaken cuAlt r0 r1 r2 r3 arg0 &&
      decide (pc + macroSpan spanSlots ≤ numSlots) &&
      (match kind with
       | .pubkeyEqBranch =>
         decide (((pc : Int) + (macroSpan spanSlots : Int) +
           (Int16.ofUInt16 arg1.toUInt16).toInt).toNat < numSlots)
       | _ => macroArgsOk kind cuTaken cuAlt r2 arg0 arg1)

/-- Every slot of `ir` is operand-well-formed. -/
def OperandWf (ir : PackedIrProg) : Prop :=
  ∀ pc, pc < ir.numSlots → (ir.getSlot pc).operandOk ir.version ir.numSlots pc = true

/-- Slot scanner checking `operandOk` across `[pc, pc + rem)`. -/
def operandWfLoop (ir : PackedIrProg) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, pc =>
    (ir.getSlot pc).operandOk ir.version ir.numSlots pc && operandWfLoop ir rem (pc + 1)

/-- Executable checker for `OperandWf`. -/
def operandWfBool (ir : PackedIrProg) : Bool :=
  operandWfLoop ir ir.numSlots 0

theorem operandWfLoop_iff (ir : PackedIrProg) :
    ∀ rem pc,
      operandWfLoop ir rem pc = true ↔
        ∀ q, pc ≤ q → q < pc + rem → (ir.getSlot q).operandOk ir.version ir.numSlots q = true
  | 0, pc => by
    simp only [operandWfLoop]
    exact ⟨fun _ _ h1 h2 => by omega, fun _ => trivial⟩
  | rem + 1, pc => by
    simp only [operandWfLoop, Bool.and_eq_true, operandWfLoop_iff ir rem (pc + 1)]
    constructor
    · rintro ⟨h0, hrest⟩ q hlo hhi
      by_cases heq : q = pc
      · subst heq; exact h0
      · exact hrest q (by omega) (by omega)
    · intro hall
      exact ⟨hall pc (Nat.le_refl _) (by omega), fun q h1 h2 => hall q (by omega) (by omega)⟩

theorem operandWfBool_iff (ir : PackedIrProg) : operandWfBool ir = true ↔ OperandWf ir := by
  unfold operandWfBool OperandWf
  rw [operandWfLoop_iff]
  constructor
  · intro h pc hpc; exact h pc (Nat.zero_le _) (by omega)
  · intro h q _ hq; exact h q (by omega)

instance (ir : PackedIrProg) : Decidable (OperandWf ir) :=
  decidable_of_iff _ (operandWfBool_iff ir)

/-! ## 2. What the decoder and the static checker give for one instruction -/

/-- Shape facts of a decoded instruction that come from the opcode table alone. -/
def insnDecodeOk (text : ByteArray) (pc : Nat) : Insn → Bool
  | .alu64Reg op _ _ => alu64RegOpOk op
  | .alu32Imm op _ _ => alu32OpOk op
  | .alu32Reg op _ _ => alu32OpOk op
  | .lddw _ _ => decide ((pc + 1) * 8 + 8 ≤ text.size)
  | _ => true

/-- Operand facts enforced by `checkInsnStaticWithMode`. -/
def insnStaticOk (ver : Version) (numSlots pc : Nat) : Insn → Bool
  | .alu64Imm op dst _ =>
    wregOk dst || (dst == 10 && op == .add && ver.manualStackFrameBump)
  | .alu64Reg _ dst src => wregOk dst && rregOk src
  | .alu32Imm _ dst _ => wregOk dst
  | .alu32Reg _ dst src => wregOk dst && rregOk src
  | .endian _ dst => wregOk dst
  | .lddw dst _ => wregOk dst
  | .ldx _ dst src _ => wregOk dst && rregOk src
  | .stx _ dst src _ => rregOk dst && rregOk src
  | .stImm _ dst _ _ => rregOk dst
  | .ja off => jumpOk numSlots pc off
  | .jcc64Imm _ dst off _ => rregOk dst && jumpOk numSlots pc off
  | .jcc64Reg _ dst src off => rregOk dst && rregOk src && jumpOk numSlots pc off
  | .jcc32Imm _ dst off _ => rregOk dst && jumpOk numSlots pc off
  | .jcc32Reg _ dst src off => rregOk dst && rregOk src && jumpOk numSlots pc off
  | .callReg r => rregOk r
  | .callImm _ | .callSyscall _ | .exit => true

theorem readRawWord_some_bound {text : ByteArray} {pc : Nat} {w : RawWord}
    (h : readRawWord text pc = some w) : pc * 8 + 8 ≤ text.size := by
  unfold readRawWord at h
  dsimp only at h
  split at h
  · assumption
  · cases h

theorem decodeAtWithMode_shape (ver : Version) (text : ByteArray) (pc : Nat) (perm : Bool)
    (insn : Insn) (h : decodeAtWithMode ver text pc perm = .ok insn) :
    insnDecodeOk text pc insn = true := by
  unfold decodeAtWithMode at h
  cases hr : readRawWord text pc with
  | none => simp [hr, throw, throwThe, MonadExceptOf.throw] at h
  | some w =>
    simp only [hr, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    by_cases h18 : w.opc = 0x18
    · simp only [h18] at h
      split at h
      · cases h
      · cases hr2 : readRawWord text (pc + 1) with
        | none => simp [hr2] at h
        | some w2 =>
          simp only [hr2] at h
          split at h
          · cases h
          · cases h
            simp only [insnDecodeOk, decide_eq_true_eq]
            exact readRawWord_some_bound hr2
    · split at h
      all_goals (try contradiction)
      all_goals (repeat' (split at h))
      all_goals (cases h; try rfl)

private theorem u8_not_gt10 {r : UInt8} (h : ¬ r > 10) : r.toNat < 11 := by
  have h' : ¬ (10 : UInt8).toNat < r.toNat := fun hh => h (UInt8.lt_iff_toNat_lt.mpr hh)
  have h10 : (10 : UInt8).toNat = 10 := rfl
  omega

private theorem u8_wreg {r : UInt8} (h1 : ¬ r > 10) (h2 : ¬ r = 10) : r.toNat < 10 := by
  have h11 := u8_not_gt10 h1
  have hne : r.toNat ≠ 10 := fun he => h2 (UInt8.toNat_inj.mp (by rw [he]; rfl))
  omega

private theorem u8_not_ge10 {r : UInt8} (h : ¬ r ≥ 10) : r.toNat < 10 := by
  have h' : ¬ (10 : UInt8).toNat ≤ r.toNat := fun hh => h (UInt8.le_iff_toNat_le.mpr hh)
  have h10 : (10 : UInt8).toNat = 10 := rfl
  omega

private theorem jump_of_check {pc numSlots : Nat} {off : Int16}
    (h : ¬ ((pc : Int) + 1 + off.toInt < 0 ∨ (pc : Int) + 1 + off.toInt ≥ numSlots)) :
    jumpOk numSlots pc off = true := by
  unfold jumpOk jumpTargetPc
  exact decide_eq_true (by omega)

theorem checkInsnStaticWithMode_facts (ver : Version) (pc numSlots : Nat) (insn : Insn)
    (perm : Bool) (h : checkInsnStaticWithMode ver pc numSlots insn perm = .ok ()) :
    insnStaticOk ver numSlots pc insn = true := by
  cases insn with
  | alu64Imm op dst imm =>
    simp only [insnStaticOk, wregOk, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      beq_iff_eq]
    by_cases hb : (dst == 10 && op == .add && ver.manualStackFrameBump) = true
    · right
      simpa only [Bool.and_eq_true, beq_iff_eq] using hb
    · left
      simp only [checkInsnStaticWithMode, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw, hb] at h
      by_cases h1 : dst > 10
      · simp [h1] at h
      · by_cases h2 : dst = 10
        · simp [h2] at h
        · exact u8_wreg h1 h2
  | alu64Reg op dst src =>
    simp only [insnStaticOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq]
    simp only [checkInsnStaticWithMode, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    by_cases h1 : dst > 10
    · simp [h1] at h
    · by_cases h2 : dst = 10
      · simp [h2] at h
      · by_cases h3 : src > 10
        · simp [h1, h2, h3] at h
        · exact ⟨u8_wreg h1 h2, u8_not_gt10 h3⟩
  | alu32Imm op dst imm =>
    simp only [insnStaticOk, wregOk, decide_eq_true_eq]
    simp only [checkInsnStaticWithMode, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    by_cases h1 : dst > 10
    · simp [h1] at h
    · by_cases h2 : dst = 10
      · simp [h2] at h
      · exact u8_wreg h1 h2
  | alu32Reg op dst src =>
    simp only [insnStaticOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq]
    simp only [checkInsnStaticWithMode, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    by_cases h1 : dst > 10
    · simp [h1] at h
    · by_cases h2 : dst = 10
      · simp [h2] at h
      · by_cases h3 : src > 10
        · simp [h1, h2, h3] at h
        · exact ⟨u8_wreg h1 h2, u8_not_gt10 h3⟩
  | endian k dst =>
    simp only [insnStaticOk, wregOk, decide_eq_true_eq]
    simp only [checkInsnStaticWithMode, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    by_cases h1 : dst > 10
    · simp [h1] at h
    · by_cases h2 : dst = 10
      · simp [h2] at h
      · exact u8_wreg h1 h2
  | lddw dst imm =>
    simp only [insnStaticOk, wregOk, decide_eq_true_eq]
    simp only [checkInsnStaticWithMode, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    by_cases h1 : dst > 10
    · simp [h1] at h
    · by_cases h2 : dst = 10
      · simp [h2] at h
      · exact u8_wreg h1 h2
  | ldx w dst src off =>
    simp only [insnStaticOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq]
    simp only [checkInsnStaticWithMode, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    by_cases h1 : dst > 10
    · simp [h1] at h
    · by_cases h2 : dst = 10
      · simp [h2] at h
      · by_cases h3 : src > 10
        · simp [h1, h2, h3] at h
        · exact ⟨u8_wreg h1 h2, u8_not_gt10 h3⟩
  | stx w dst src off =>
    simp only [insnStaticOk, rregOk, Bool.and_eq_true, decide_eq_true_eq]
    simp only [checkInsnStaticWithMode, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    by_cases h1 : dst > 10
    · simp [h1] at h
    · by_cases h3 : src > 10
      · simp [h1, h3] at h
      · exact ⟨u8_not_gt10 h1, u8_not_gt10 h3⟩
  | stImm w dst off imm =>
    simp only [insnStaticOk, rregOk, decide_eq_true_eq]
    simp only [checkInsnStaticWithMode, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    by_cases h1 : dst > 10
    · simp [h1] at h
    · exact u8_not_gt10 h1
  | ja off =>
    simp only [insnStaticOk]
    simp only [checkInsnStaticWithMode, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    by_cases hj : ((pc : Int) + 1 + off.toInt < 0 ∨ (pc : Int) + 1 + off.toInt ≥ numSlots)
    · simp [hj] at h
    · exact jump_of_check hj
  | jcc64Imm c dst off imm =>
    simp only [insnStaticOk, rregOk, Bool.and_eq_true, decide_eq_true_eq]
    simp only [checkInsnStaticWithMode, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    by_cases h1 : dst > 10
    · simp [h1] at h
    · by_cases hj : ((pc : Int) + 1 + off.toInt < 0 ∨ (pc : Int) + 1 + off.toInt ≥ numSlots)
      · simp [h1, hj] at h
      · exact ⟨u8_not_gt10 h1, jump_of_check hj⟩
  | jcc64Reg c dst src off =>
    simp only [insnStaticOk, rregOk, Bool.and_eq_true, decide_eq_true_eq]
    simp only [checkInsnStaticWithMode, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    by_cases h1 : dst > 10
    · simp [h1] at h
    · by_cases h3 : src > 10
      · simp [h1, h3] at h
      · by_cases hj : ((pc : Int) + 1 + off.toInt < 0 ∨ (pc : Int) + 1 + off.toInt ≥ numSlots)
        · simp [h1, h3, hj] at h
        · exact ⟨⟨u8_not_gt10 h1, u8_not_gt10 h3⟩, jump_of_check hj⟩
  | jcc32Imm c dst off imm =>
    simp only [insnStaticOk, rregOk, Bool.and_eq_true, decide_eq_true_eq]
    simp only [checkInsnStaticWithMode, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    by_cases h1 : dst > 10
    · simp [h1] at h
    · by_cases hj : ((pc : Int) + 1 + off.toInt < 0 ∨ (pc : Int) + 1 + off.toInt ≥ numSlots)
      · simp [h1, hj] at h
      · exact ⟨u8_not_gt10 h1, jump_of_check hj⟩
  | jcc32Reg c dst src off =>
    simp only [insnStaticOk, rregOk, Bool.and_eq_true, decide_eq_true_eq]
    simp only [checkInsnStaticWithMode, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    by_cases h1 : dst > 10
    · simp [h1] at h
    · by_cases h3 : src > 10
      · simp [h1, h3] at h
      · by_cases hj : ((pc : Int) + 1 + off.toInt < 0 ∨ (pc : Int) + 1 + off.toInt ≥ numSlots)
        · simp [h1, h3, hj] at h
        · exact ⟨⟨u8_not_gt10 h1, u8_not_gt10 h3⟩, jump_of_check hj⟩
  | callReg r =>
    simp only [insnStaticOk, rregOk, decide_eq_true_eq]
    simp only [checkInsnStaticWithMode, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    by_cases h1 : r ≥ 10
    · simp [h1] at h
    · have := u8_not_ge10 h1
      omega
  | callImm _ => rfl
  | callSyscall _ => rfl
  | exit => rfl

/-- The lifted op of an instruction the decoder produced and the static checker accepted is
    operand-well-formed. -/
theorem operandOk_ofInsn (ver : Version) (text : ByteArray) (pc : Nat) (perm : Bool) (insn : Insn)
    (hdec : decodeAtWithMode ver text pc perm = .ok insn)
    (hchk : checkInsnStaticWithMode ver pc (text.size / 8) insn perm = .ok ()) :
    (IrOpView.ofInsn insn).operandOk ver (text.size / 8) pc = true := by
  have hs := decodeAtWithMode_shape ver text pc perm insn hdec
  have hc := checkInsnStaticWithMode_facts ver pc (text.size / 8) insn perm hchk
  cases insn <;>
    simp only [IrOpView.ofInsn, IrOpView.operandOk, insnDecodeOk, insnStaticOk,
      Bool.and_eq_true, decide_eq_true_eq] at hs hc ⊢
  all_goals first
    | exact hc
    | exact ⟨hc, hs⟩
    | exact ⟨hc, by omega⟩
    | trivial

/-! ## 3. The decode loop keeps both facts for every recorded instruction -/

theorem verifyDecodeLoopWithMode_checked (ver : Version) (text : ByteArray) (perm : Bool) :
    ∀ rem pc insns insns',
      text.size / 8 - pc = rem →
      insns.size = text.size / 8 →
      (∀ q, pc ≤ q → insns[q]! = none) →
      (∀ q insn, q < pc → insns[q]! = some insn →
        decodeAtWithMode ver text q perm = .ok insn ∧
        checkInsnStaticWithMode ver q (text.size / 8) insn perm = .ok ()) →
      verifyDecodeLoopWithMode ver text (text.size / 8) pc insns perm = .ok insns' →
      ∀ q insn, q < text.size / 8 → insns'[q]! = some insn →
        decodeAtWithMode ver text q perm = .ok insn ∧
        checkInsnStaticWithMode ver q (text.size / 8) insn perm = .ok () := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc insns insns' hrem hsz hnone hprev hloop
    rw [verifyDecodeLoopWithMode] at hloop
    split at hloop
    · rename_i hlt
      cases hdec : decodeAtWithMode ver text pc perm with
      | error _ => rw [hdec] at hloop; cases hloop
      | ok insn =>
        rw [hdec] at hloop; dsimp only at hloop
        cases hraw : readRawWord text pc with
        | none => rw [hraw] at hloop; cases hloop
        | some w =>
          rw [hraw] at hloop; dsimp only at hloop
          cases hreg : checkRegistersRaw ver pc w insn with
          | error _ => rw [hreg] at hloop; cases hloop
          | ok _ =>
            rw [hreg] at hloop; dsimp only at hloop
            cases hchk : checkInsnStaticWithMode ver pc (text.size / 8) insn perm with
            | error _ => rw [hchk] at hloop; cases hloop
            | ok _ =>
              rw [hchk] at hloop; dsimp only at hloop
              have hpos := insn.slots_pos
              exact ih (text.size / 8 - (pc + insn.slots)) (by omega)
                (pc + insn.slots) (insns.set! pc (some insn)) insns' rfl
                (by rw [array_set_bang_size]; exact hsz)
                (fun q hq => by
                  rw [getElem_bang_set_bang_ne _ pc q (some insn) (by omega)]
                  exact hnone q (by omega))
                (fun q insn2 hq hget => by
                  by_cases hqp : q = pc
                  · subst hqp
                    rw [getElem_bang_set_bang_self _ q (some insn) (by omega)] at hget
                    injection hget with heq; subst heq
                    exact ⟨hdec, hchk⟩
                  · rw [getElem_bang_set_bang_ne _ pc q (some insn) (Ne.symm hqp)] at hget
                    by_cases hqlt : q < pc
                    · exact hprev q insn2 hqlt hget
                    · rw [hnone q (by omega)] at hget; cases hget)
                hloop
    · injection hloop with heq; subst heq
      intro q insn hq hget
      exact hprev q insn (by omega) hget

/-- Every instruction recorded by a successful decode pass from an all-`none` array was
    decoded at its own slot and accepted by the static checker there. -/
theorem verifyDecodeLoopWithMode_all_checked (ver : Version) (text : ByteArray) (perm : Bool)
    (insns : _)
    (h : verifyDecodeLoopWithMode ver text (text.size / 8) 0
      (Array.replicate (text.size / 8) none) perm = .ok insns) :
    ∀ q insn, q < text.size / 8 → insns[q]! = some insn →
      decodeAtWithMode ver text q perm = .ok insn ∧
      checkInsnStaticWithMode ver q (text.size / 8) insn perm = .ok () :=
  verifyDecodeLoopWithMode_checked ver text perm (text.size / 8) 0
    (Array.replicate (text.size / 8) none) insns (by omega) (by simp)
    (fun q _ => by
      by_cases hq : q < text.size / 8
      · simp [getElem!_pos, hq]
      · simp [getElem!_neg, hq]; rfl)
    (fun _ _ hlt => by omega) h

/-! ## 4. Lifted verified programs are operand-well-formed -/

/-- A lift whose recorded instructions were all decoded and checked is operand-well-formed. -/
theorem liftWithRaw_operandWf_of_checked (prog : VerifiedProgram) (text rawText : ByteArray)
    (perm : Bool) (hn : prog.numSlots = text.size / 8)
    (hall : ∀ q insn, q < text.size / 8 → prog.insns[q]! = some insn →
      decodeAtWithMode prog.version text q perm = .ok insn ∧
      checkInsnStaticWithMode prog.version q (text.size / 8) insn perm = .ok ()) :
    OperandWf (liftVerifiedProgramWithRaw prog rawText) := by
  intro pc hpc
  have hpc' : pc < prog.numSlots := hpc
  rw [liftVerifiedProgramWithRaw_getSlot prog rawText pc hpc']
  change (match prog.insns[pc]! with
    | none => IrOpView.empty
    | some insn => IrOpView.ofInsn insn).operandOk prog.version prog.numSlots pc = true
  cases hopt : prog.insns[pc]! with
  | none => rfl
  | some insn =>
    obtain ⟨hdec, hchk⟩ := hall pc insn (by omega) hopt
    rw [hn]
    exact operandOk_ofInsn prog.version text pc perm insn hdec hchk

/-- **Lift half of the operand contract (`verifyProgramWithConfig`).** -/
theorem verifyProgramWithConfig_liftWithRaw_operandWf (ver : Version) (text : ByteArray)
    (entryPc : Nat) (cfg : AgaveConfig) (prog : VerifiedProgram)
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog) :
    OperandWf (liftVerifiedProgramWithRaw prog text) := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoopWithMode ver text (text.size / 8) 0
      (Array.replicate (text.size / 8) none) ver.staticSyscalls with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    cases hmk : verifyMarkLeadersLoopWithMode (text.size / 8) insns ver.staticSyscalls
        (text.size / 8) 0 (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp
      exact liftWithRaw_operandWf_of_checked _ text text ver.staticSyscalls rfl
        (verifyDecodeLoopWithMode_all_checked ver text ver.staticSyscalls insns hdec)

/-- **Lift half of the operand contract (`verifyProgram`).** -/
theorem verifyProgram_liftWithRaw_operandWf (ver : Version) (text : ByteArray)
    (entryPc : Nat) (prog : VerifiedProgram)
    (h : verifyProgram ver text entryPc = .ok prog) :
    OperandWf (liftVerifiedProgramWithRaw prog text) := by
  dsimp only [verifyProgram, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoop ver text (text.size / 8) 0
      (Array.replicate (text.size / 8) none) with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    split at h; · cases h
    cases hmk : verifyMarkLeadersLoop (text.size / 8) insns (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp
      exact liftWithRaw_operandWf_of_checked _ text text false rfl
        (verifyDecodeLoopWithMode_all_checked ver text false insns hdec)

#trjitt_verify_axioms operandWfBool_iff
#trjitt_verify_axioms decodeAtWithMode_shape
#trjitt_verify_axioms checkInsnStaticWithMode_facts
#trjitt_verify_axioms operandOk_ofInsn
#trjitt_verify_axioms verifyDecodeLoopWithMode_all_checked
#trjitt_verify_axioms verifyProgramWithConfig_liftWithRaw_operandWf
#trjitt_verify_axioms verifyProgram_liftWithRaw_operandWf

end Trjitt.Ir
