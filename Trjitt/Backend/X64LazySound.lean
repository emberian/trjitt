import Trjitt.Backend.X64LazyClass

/-!
# Soundness of the lazy x86-64 scanner

`X64Lazy.scan` is a one-pass check over raw `.text` words that never builds
instructions. This file proves that whatever it accepts, the reference
verifier `verifyProgramWithConfig` accepts too, with the same block leaders.
-/

namespace Trjitt.Backend.X64Lazy
open Trjitt.Sbpf Trjitt.Ir

/-! ## Instruction words as the scanner reads them -/

theorem raw_fields (raw : UInt64) :
    raw.toUInt32.toUInt8 = raw.toUInt8 ∧
    (raw.toUInt32 >>> 8).toUInt8 = (raw >>> 8).toUInt8 ∧
    (raw.toUInt32 >>> 16).toUInt16 = (raw >>> 16).toUInt16 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    first | apply UInt8.eq_of_toBitVec_eq | apply UInt16.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i h
    simp (disch := omega)

/-- The scanner's field extraction from one 64-bit load is the verifier's
    byte-wise `readRawWord`. -/
theorem readRawWord_scan (text : ByteArray) (pc : Nat) (h : 8 * pc + 8 ≤ text.size) :
    readRawWord text pc = some
      ⟨(Trjitt.FastByteSlab.baReadU64LE text (8 * pc)).toUInt8,
       ((Trjitt.FastByteSlab.baReadU64LE text (8 * pc)) >>> 8).toUInt8 &&& 15,
       (((Trjitt.FastByteSlab.baReadU64LE text (8 * pc)) >>> 8).toUInt8 >>> 4) &&& 15,
       Int16.ofUInt16 ((Trjitt.FastByteSlab.baReadU64LE text (8 * pc)) >>> 16).toUInt16,
       ((Trjitt.FastByteSlab.baReadU64LE text (8 * pc)) >>> 32).toUInt32⟩ := by
  rw [readRawWord_eq_fast]
  unfold readRawWordFast
  have hc : pc * 8 = 8 * pc := Nat.mul_comm _ _
  obtain ⟨h1, h2, h3⟩ := raw_fields (Trjitt.FastByteSlab.baReadU64LE text (8 * pc))
  simp only [hc, h, ↓reduceIte, h1, h2, h3]

theorem readRawWord_opc (text : ByteArray) (pc : Nat) (h : 8 * pc + 8 ≤ text.size) :
    ∃ w, readRawWord text pc = some w ∧ w.opc = text.get! (8 * pc) := by
  have hc : pc * 8 = 8 * pc := Nat.mul_comm _ _
  unfold readRawWord
  simp only [hc, h, ↓reduceIte]
  exact ⟨_, rfl, rfl⟩

theorem nibble_hi (r : UInt8) : ((r >>> 4) &&& 15 : UInt8) = r >>> 4 := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_and, UInt8.toNat_shiftRight]
  have := r.toNat_lt
  have h15 : (15 : UInt8).toNat = 2 ^ 4 - 1 := rfl
  rw [h15, Nat.and_two_pow_sub_one_eq_mod]
  simp [Nat.shiftRight_eq_div_pow]
  omega

theorem nibble_ge (r : UInt8) : (r ≥ 0xb0) ↔ (r >>> 4 > 10) := by
  rw [ge_iff_le, gt_iff_lt, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_shiftRight]
  have := r.toNat_lt
  simp [Nat.shiftRight_eq_div_pow]
  omega

theorem nibble_lt (r : UInt8) : (r < 0xa0) ↔ (r >>> 4 < 10) := by
  rw [UInt8.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt, UInt8.toNat_shiftRight]
  have := r.toNat_lt
  simp [Nat.shiftRight_eq_div_pow]
  omega

/-! ## One scanner step -/

/-- The `callx` register operand, wherever this version encodes it, is `r0..r9`. -/
def callxOk (ver : Version) (w : RawWord) : Bool :=
  if ver.callxUsesDst then true else if ver.callxUsesSrc then w.src < 10 else w.imm < 10

/-- Relative displacement of a call (class `1`, 32-bit immediate) or a branch (16-bit offset). -/
def relOff (kind : UInt8) (w : RawWord) : Int :=
  if kind == 1 then (Int32.ofUInt32 w.imm).toInt else w.off.toInt

/-- The body of `scan` for one instruction word `w` of class `kind`: `none`
    rejects, `some (pc', bs')` continues at `pc'` with leaders `bs'`. -/
def stepW (ver : Version) (text : ByteArray) (n pc : Nat) (kind : UInt8) (w : RawWord)
    (bs : BitSet) : Option (Nat × BitSet) :=
  if w.src > 10 then none
  else if w.dst >= 10 then
    if w.dst == 10 && (kind == 6 ||
        (w.opc == 0x07 && ver.manualStackFrameBump && w.imm &&& 63 == 0)) then
      some (pc + 1, bs)
    else none
  else if kind == 5 || kind == 6 then some (pc + 1, bs)
  else if kind == 8 then
    if pc + 1 >= n || text.get! (8 * (pc + 1)) != 0 then none else some (pc + 2, bs)
  else if kind == 7 || (kind == 1 && w.src == 1) then
    if ((pc + 1 : Nat) : Int) + relOff kind w < 0 ||
        (((pc + 1 : Nat) : Int) + relOff kind w).toNat >= n ||
        text.get! (8 * (((pc + 1 : Nat) : Int) + relOff kind w).toNat) == 0 then
      if kind == 1 && ver.staticSyscalls && (((pc + 1 : Nat) : Int) + relOff kind w < 0 ||
          (((pc + 1 : Nat) : Int) + relOff kind w).toNat >= n) then
        some (pc + 1, if pc + 1 < n then bs.set (pc + 1) else bs)
      else none
    else some (pc + 1, (if pc + 1 < n then bs.set (pc + 1) else bs).set
      (((pc + 1 : Nat) : Int) + relOff kind w).toNat)
  else if kind == 11 || kind == 1 || (kind == 2 && callxOk ver w) then
    some (pc + 1, if pc + 1 < n then bs.set (pc + 1) else bs)
  else if (kind == 9 && w.imm < 32) || (kind == 10 && w.imm < 64) || (kind == 3 && w.imm != 0) ||
      (kind == 4 && (w.imm == 16 || w.imm == 32 || w.imm == 64)) then
    some (pc + 1, bs)
  else none

theorem bind_ite {α β : Type} (c : Prop) [Decidable c] (a b : Option α) (f : α → Option β) :
    (if c then a else b).bind f = if c then a.bind f else b.bind f := by
  split <;> rfl

/-- `scan` is `stepW` iterated over the words of `text`. -/
theorem scan_succ (ver : Version) (text tags : ByteArray) (n fuel pc : Nat) (bs : BitSet) :
    scan ver text tags n (fuel + 1) pc bs =
      if pc >= n then some bs else
        (stepW ver text n pc
          (tags.get! (Trjitt.FastByteSlab.baReadU64LE text (8 * pc)).toUInt8.toNat)
          ⟨(Trjitt.FastByteSlab.baReadU64LE text (8 * pc)).toUInt8,
           ((Trjitt.FastByteSlab.baReadU64LE text (8 * pc)) >>> 8).toUInt8 &&& 15,
           (((Trjitt.FastByteSlab.baReadU64LE text (8 * pc)) >>> 8).toUInt8 >>> 4) &&& 15,
           Int16.ofUInt16 ((Trjitt.FastByteSlab.baReadU64LE text (8 * pc)) >>> 16).toUInt16,
           ((Trjitt.FastByteSlab.baReadU64LE text (8 * pc)) >>> 32).toUInt32⟩ bs).bind
          (fun p => scan ver text tags n fuel p.1 p.2) := by
  rw [scan]
  simp only [stepW, callxOk, relOff, bind_ite, Option.bind_none, Option.bind_some, nibble_hi,
    nibble_ge, nibble_lt,
    show Check.store.ctorIdx.toUInt8 = 6 from rfl, show Check.plain.ctorIdx.toUInt8 = 5 from rfl,
    show Check.wide.ctorIdx.toUInt8 = 8 from rfl, show Check.jump.ctorIdx.toUInt8 = 7 from rfl,
    show Check.call.ctorIdx.toUInt8 = 1 from rfl, show Check.exit.ctorIdx.toUInt8 = 11 from rfl,
    show Check.callx.ctorIdx.toUInt8 = 2 from rfl, show Check.shift32.ctorIdx.toUInt8 = 9 from rfl,
    show Check.shift64.ctorIdx.toUInt8 = 10 from rfl, show Check.divisor.ctorIdx.toUInt8 = 3 from rfl,
    show Check.endian.ctorIdx.toUInt8 = 4 from rfl]

/-! ## The decoder on the opcodes whose result depends on operands -/

section Decode
variable {ver : Version} {text : ByteArray} {pc : Nat} {perm : Bool} {w : RawWord}

theorem decode_zero (hread : readRawWord text pc = some w) (ho : w.opc = 0) :
    decodeAtWithMode ver text pc perm = .error (.invalidOpcode pc 0) := by
  rw [decodeAtWithMode, hread]
  obtain ⟨opc, dst, src, off, imm⟩ := w
  change opc = 0 at ho
  subst ho
  rfl

theorem decode_exit (hread : readRawWord text pc = some w) (ho : w.opc = 0x95) :
    decodeAtWithMode ver text pc perm = .ok .exit := by
  rw [decodeAtWithMode, hread]
  obtain ⟨opc, dst, src, off, imm⟩ := w
  change opc = 0x95 at ho
  subst ho
  rfl

theorem decode_add64 (hread : readRawWord text pc = some w) (ho : w.opc = 0x07) :
    decodeAtWithMode ver text pc perm = .ok (.alu64Imm .add w.dst (Int32.ofUInt32 w.imm)) := by
  rw [decodeAtWithMode, hread]
  obtain ⟨opc, dst, src, off, imm⟩ := w
  change opc = 0x07 at ho
  subst ho
  rfl

theorem decode_callx (hread : readRawWord text pc = some w) (ho : w.opc = 0x8d) :
    decodeAtWithMode ver text pc perm = .ok (.callReg
      (if ver.callxUsesDst then w.dst else if ver.callxUsesSrc then w.src
       else if w.imm < 16 then w.imm.toUInt8 else 0xFF)) := by
  rw [decodeAtWithMode, hread]
  obtain ⟨opc, dst, src, off, imm⟩ := w
  change opc = 0x8d at ho
  subst ho
  rfl

theorem decode_be (hread : readRawWord text pc = some w) (ho : w.opc = 0xdc)
    (hi : w.imm = 16 ∨ w.imm = 32 ∨ w.imm = 64) :
    ∃ kind, decodeAtWithMode ver text pc perm = .ok (.endian kind w.dst) := by
  rw [decodeAtWithMode, hread]
  obtain ⟨opc, dst, src, off, imm⟩ := w
  change opc = 0xdc at ho
  change imm = 16 ∨ imm = 32 ∨ imm = 64 at hi
  subst ho
  rcases hi with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem decode_le (hread : readRawWord text pc = some w) (ho : w.opc = 0xd4)
    (hv : ver.disableLe = false) (hi : w.imm = 16 ∨ w.imm = 32 ∨ w.imm = 64) :
    ∃ kind, decodeAtWithMode ver text pc perm = .ok (.endian kind w.dst) := by
  rw [decodeAtWithMode, hread]
  obtain ⟨opc, dst, src, off, imm⟩ := w
  change opc = 0xd4 at ho
  change imm = 16 ∨ imm = 32 ∨ imm = 64 at hi
  subst ho
  cases ver <;> first | (rcases hi with rfl | rfl | rfl <;> exact ⟨_, rfl⟩) | exact absurd hv (by decide)

theorem decode_lddw {w2 : RawWord} (hread : readRawWord text pc = some w) (ho : w.opc = 0x18)
    (hv : ver.disableLddw = false) (hread2 : readRawWord text (pc + 1) = some w2)
    (ho2 : w2.opc = 0) :
    decodeAtWithMode ver text pc perm =
      .ok (.lddw w.dst (w.imm.toUInt64 ||| (w2.imm.toUInt64 <<< 32))) := by
  rw [decodeAtWithMode, hread, hread2]
  obtain ⟨opc, dst, src, off, imm⟩ := w
  obtain ⟨opc2, dst2, src2, off2, imm2⟩ := w2
  change opc = 0x18 at ho
  change opc2 = 0 at ho2
  subst ho; subst ho2
  cases ver <;> first | rfl | exact absurd hv (by decide)

/-- `CALL_IMM` with `src = 1`: a relative internal call. -/
theorem decode_call_rel (hread : readRawWord text pc = some w) (ho : w.opc = 0x85)
    (hs : w.src = 1) :
    decodeAtWithMode ver text pc ver.staticSyscalls =
      if (((pc : Int) + 1 + (Int32.ofUInt32 w.imm).toInt < 0) ||
          ((pc : Int) + 1 + (Int32.ofUInt32 w.imm).toInt ≥ ((text.size / 8 : Nat) : Int))) = true then
        (if ver.staticSyscalls = true then .ok (.callImm (text.size / 8))
         else .error (.callOutOfBounds pc ((pc : Int) + 1 + (Int32.ofUInt32 w.imm).toInt)))
      else .ok (.callImm ((pc : Int) + 1 + (Int32.ofUInt32 w.imm).toInt).toNat) := by
  rw [decodeAtWithMode, hread]
  obtain ⟨opc, dst, src, off, imm⟩ := w
  change opc = 0x85 at ho
  change src = 1 at hs
  subst ho; subst hs
  cases ver <;> rfl

/-- `CALL_IMM` with `src ≠ 1`: a syscall, or in v3 an unresolved call that traps at run time. -/
theorem decode_call_other (hread : readRawWord text pc = some w) (ho : w.opc = 0x85)
    (hs : w.src ≠ 1) :
    decodeAtWithMode ver text pc ver.staticSyscalls =
      if ver.staticSyscalls = true ∧ w.src ≠ 0 then .ok (.callImm (text.size / 8))
      else .ok (.callSyscall w.imm) := by
  rw [decodeAtWithMode, hread]
  obtain ⟨opc, dst, src, off, imm⟩ := w
  change opc = 0x85 at ho
  change src ≠ 1 at hs
  subst ho
  have h1 : ¬ (src == 1) = true := by simpa using hs
  cases ver
  · show (if (src == 1) = true then _ else _) = _
    simp only [h1]; rfl
  · show (if (src == 1) = true then _ else _) = _
    simp only [h1]; rfl
  · show (if (src == 1) = true then _ else _) = _
    simp only [h1]; rfl
  · show (if (src == 1) = true then _ else _) = _
    simp only [h1]
    by_cases h0 : src = 0
    · subst h0; rfl
    · show (if (src == 0) = true then _ else _) = _
      have h0' : ¬ (src == 0) = true := by simpa using h0
      simp only [h0']
      simp [h0, Version.staticSyscalls]
      rfl

theorem opc_ne_zero_of_decode {insn : Insn} (hread : readRawWord text pc = some w)
    (hdec : decodeAtWithMode ver text pc perm = .ok insn) : w.opc ≠ 0 := by
  intro h0
  rw [decode_zero hread h0] at hdec
  cases hdec

end Decode

/-! ## One accepted step is one verified instruction -/

/-- The three per-instruction checks of the verifier's decode pass. -/
def SlotOk (ver : Version) (text : ByteArray) (n pc : Nat) (insn : Insn) : Prop :=
  decodeAtWithMode ver text pc ver.staticSyscalls = .ok insn ∧
  ∃ w, readRawWord text pc = some w ∧ checkRegistersRaw ver pc w insn = .ok () ∧
    checkInsnStaticWithMode ver pc n insn ver.staticSyscalls = .ok ()

/-- Leader marks the scanner adds for one instruction. A slot whose opcode
    byte is zero stands for the second half of an `LDDW`. -/
def markOf (ver : Version) (text : ByteArray) (n pc : Nat) (insn : Insn) (bs : BitSet) :
    Option BitSet :=
  let bsN := if pc + 1 < n then bs.set (pc + 1) else bs
  let tgtMark (tgt : Nat) (permissive : Bool) : Option BitSet :=
    if tgt ≥ n ∨ text.get! (8 * tgt) = 0 then (if permissive ∧ tgt ≥ n then some bsN else none)
    else some (bsN.set tgt)
  match insn with
  | .ja off | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
  | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off => tgtMark (jumpTargetPc pc off) false
  | .callImm tgt => tgtMark tgt ver.staticSyscalls
  | .callSyscall _ | .callReg _ | .exit => some bsN
  | _ => some bs

/-- Control-transfer targets the scanner accepts: a branch lands in bounds on
    a slot with a nonzero opcode byte; so does an internal call, unless the
    version resolves calls at run time. -/
def TargetOk (ver : Version) (text : ByteArray) (n pc : Nat) : Insn → Prop
  | .ja off | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
  | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    jumpTargetPc pc off < n ∧ text.get! (8 * jumpTargetPc pc off) ≠ 0
  | .callImm tgt => (tgt < n ∧ text.get! (8 * tgt) ≠ 0) ∨ ver.staticSyscalls = true
  | _ => True

theorem markOf_targetOk {ver : Version} {text : ByteArray} {n pc : Nat} {insn : Insn}
    {bs bs' : BitSet} (h : markOf ver text n pc insn bs = some bs') :
    TargetOk ver text n pc insn := by
  have key : ∀ (tgt : Nat) (perm : Bool) (x y : BitSet),
      (if tgt ≥ n ∨ text.get! (8 * tgt) = 0 then (if perm = true ∧ tgt ≥ n then some x else none)
       else some y) = some bs' →
      (tgt < n ∧ text.get! (8 * tgt) ≠ 0) ∨ perm = true := by
    intro tgt perm x y h
    split at h
    · split at h
      · rename_i hp
        exact Or.inr hp.1
      · cases h
    · rename_i hc
      exact Or.inl ⟨by omega, fun hb => hc (Or.inr hb)⟩
  cases insn <;> simp only [TargetOk] <;> first
    | trivial
    | exact (key _ false _ _ h).resolve_right (by simp)
    | exact key _ _ _ _ h

section Good
variable {ver : Version} {text : ByteArray} {pc : Nat} {w : RawWord}

theorem Good.call (h : Good ver text pc w 1) : w.opc = 0x85 := h
theorem Good.callx (h : Good ver text pc w 2) : w.opc = 0x8d := h
theorem Good.endian (h : Good ver text pc w 4) :
    (w.opc = 0xd4 ∧ ver.disableLe = false) ∨ w.opc = 0xdc := h
theorem Good.wide (h : Good ver text pc w 8) : w.opc = 0x18 ∧ ver.disableLddw = false := h
theorem Good.exit (h : Good ver text pc w 11) : w.opc = 0x95 := h
theorem Good.divisor (h : Good ver text pc w 3) :
    ∃ insn, decodeAtWithMode ver text pc ver.staticSyscalls = .ok insn ∧ Shape 3 w insn := h
theorem Good.plain (h : Good ver text pc w 5) :
    ∃ insn, decodeAtWithMode ver text pc ver.staticSyscalls = .ok insn ∧ Shape 5 w insn := h
theorem Good.store (h : Good ver text pc w 6) :
    ∃ insn, decodeAtWithMode ver text pc ver.staticSyscalls = .ok insn ∧ Shape 6 w insn := h
theorem Good.jump (h : Good ver text pc w 7) :
    ∃ insn, decodeAtWithMode ver text pc ver.staticSyscalls = .ok insn ∧ Shape 7 w insn := h
theorem Good.shift32 (h : Good ver text pc w 9) :
    ∃ insn, decodeAtWithMode ver text pc ver.staticSyscalls = .ok insn ∧ Shape 9 w insn := h
theorem Good.shift64 (h : Good ver text pc w 10) :
    ∃ insn, decodeAtWithMode ver text pc ver.staticSyscalls = .ok insn ∧ Shape 10 w insn := h

end Good

theorem u8_le9 {d : UInt8} (h : ¬ d ≥ 10) : d ≤ 9 := by
  rw [ge_iff_le, UInt8.le_iff_toNat_le] at h
  rw [UInt8.le_iff_toNat_le]
  have h10 : (10 : UInt8).toNat = 10 := rfl
  have h9 : (9 : UInt8).toNat = 9 := rfl
  omega

theorem u8_facts {d : UInt8} (h : d ≤ 9) : ¬ d > 10 ∧ d ≠ 10 ∧ ¬ d ≥ 10 := by
  rw [UInt8.le_iff_toNat_le] at h
  have h10 : (10 : UInt8).toNat = 10 := rfl
  have h9 : (9 : UInt8).toNat = 9 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [gt_iff_lt, UInt8.lt_iff_toNat_lt]; omega
  · intro he; subst he; omega
  · rw [ge_iff_le, UInt8.le_iff_toNat_le]; omega

theorem int32_toInt_of_lt (imm : UInt32) (h : imm.toNat < 2 ^ 31) :
    (Int32.ofUInt32 imm).toInt = imm.toNat := by
  show imm.toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_of_lt (by show 2 * imm.toNat < 2 ^ 32; omega)]
  rfl

theorem int32_mod64 (imm : UInt32) (h : imm &&& 63 = 0) :
    (Int32.ofUInt32 imm).toInt % 64 = 0 := by
  have h1 : (imm &&& 63).toNat = 0 := by rw [h]; rfl
  rw [UInt32.toNat_and, show (63 : UInt32).toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h1
  show imm.toBitVec.toInt % 64 = 0
  rw [BitVec.toInt_eq_toNat_cond]
  have h2 : imm.toBitVec.toNat = imm.toNat := rfl
  have h3 := imm.toNat_lt
  split <;> omega

theorem int32_ne_zero (imm : UInt32) (h : imm ≠ 0) : Int32.ofUInt32 imm ≠ 0 := by
  intro he
  exact h (congrArg Int32.toUInt32 he)

section ShapeInv
variable {w : RawWord} {insn : Insn}

theorem Shape.store_inv (h : Shape 6 w insn) :
    (∃ m off, insn = .stx m w.dst w.src off) ∨ (∃ m off imm, insn = .stImm m w.dst off imm) := by
  cases insn <;> simp [Shape] at h
  case stx m d s o => obtain ⟨rfl, rfl⟩ := h; exact Or.inl ⟨_, _, rfl⟩
  case stImm m d o i => subst h; exact Or.inr ⟨_, _, _, rfl⟩
  case alu32Imm op d i => cases op <;> simp [aluClass] at h
  case alu64Imm op d i => cases op <;> simp [aluClass] at h

theorem Shape.plain_inv (h : Shape 5 w insn) :
    (∃ m off, insn = .ldx m w.dst w.src off) ∨ (∃ op, insn = .alu32Reg op w.dst w.src) ∨
    (∃ op, insn = .alu64Reg op w.dst w.src) ∨
    (∃ op imm, aluClass op = 5 ∧ insn = .alu32Imm op w.dst imm) ∨
    (∃ op imm, aluClass op = 5 ∧ insn = .alu64Imm op w.dst imm) := by
  cases insn <;> simp [Shape] at h
  case ldx m d s o => obtain ⟨rfl, rfl⟩ := h; exact Or.inl ⟨_, _, rfl⟩
  case alu32Reg op d s => obtain ⟨rfl, rfl⟩ := h; exact Or.inr (Or.inl ⟨_, rfl⟩)
  case alu64Reg op d s => obtain ⟨rfl, rfl⟩ := h; exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  case alu32Imm op d i =>
    obtain ⟨hop, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hop.symm, rfl⟩)))
  case alu64Imm op d i =>
    obtain ⟨hop, rfl⟩ := h
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, ?_, rfl⟩)))
    cases op <;> simp [aluClass] at hop ⊢

theorem Shape.jump_inv (h : Shape 7 w insn) :
    insn = .ja w.off ∨ (∃ c imm, insn = .jcc64Imm c w.dst w.off imm) ∨
    (∃ c, insn = .jcc64Reg c w.dst w.src w.off) ∨ (∃ c imm, insn = .jcc32Imm c w.dst w.off imm) ∨
    (∃ c, insn = .jcc32Reg c w.dst w.src w.off) := by
  cases insn <;> simp [Shape] at h
  case ja o => subst h; exact Or.inl rfl
  case jcc64Imm c d o i => obtain ⟨rfl, rfl⟩ := h; exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  case jcc64Reg c d s o => obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  case jcc32Imm c d o i =>
    obtain ⟨rfl, rfl⟩ := h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
  case jcc32Reg c d s o =>
    obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))
  case alu32Imm op d i => cases op <;> simp [aluClass] at h
  case alu64Imm op d i => cases op <;> simp [aluClass] at h

theorem Shape.shift32_inv (h : Shape 9 w insn) :
    ∃ op, aluClass op = 9 ∧ insn = .alu32Imm op w.dst (Int32.ofUInt32 w.imm) := by
  cases insn <;> simp [Shape] at h
  case alu32Imm op d i => obtain ⟨hop, rfl, rfl⟩ := h; exact ⟨_, hop.symm, rfl⟩
  case alu64Imm op d i => cases op <;> simp [aluClass] at h

theorem Shape.shift64_inv (h : Shape 10 w insn) :
    ∃ op, aluClass op = 9 ∧ insn = .alu64Imm op w.dst (Int32.ofUInt32 w.imm) := by
  cases insn <;> simp [Shape] at h
  case alu32Imm op d i => cases op <;> simp [aluClass] at h
  case alu64Imm op d i =>
    obtain ⟨hop, rfl, rfl⟩ := h
    refine ⟨_, ?_, rfl⟩
    cases op <;> simp [aluClass] at hop ⊢

theorem Shape.divisor_inv (h : Shape 3 w insn) :
    ∃ op, aluClass op = 3 ∧ (insn = .alu32Imm op w.dst (Int32.ofUInt32 w.imm) ∨
      insn = .alu64Imm op w.dst (Int32.ofUInt32 w.imm)) := by
  cases insn <;> simp [Shape] at h
  case alu32Imm op d i => obtain ⟨hop, rfl, rfl⟩ := h; exact ⟨_, hop.symm, Or.inl rfl⟩
  case alu64Imm op d i =>
    obtain ⟨hop, rfl, rfl⟩ := h
    refine ⟨_, ?_, Or.inr rfl⟩
    cases op <;> simp [aluClass] at hop ⊢

end ShapeInv

theorem imm_small (imm : UInt32) (h : imm < 10) : imm < 16 ∧ ¬ imm.toUInt8 ≥ 10 := by
  rw [UInt32.lt_iff_toNat_lt] at h
  have h10 : (10 : UInt32).toNat = 10 := rfl
  have h16 : (16 : UInt32).toNat = 16 := rfl
  have h10' : (10 : UInt8).toNat = 10 := rfl
  refine ⟨?_, ?_⟩
  · rw [UInt32.lt_iff_toNat_lt]; omega
  · rw [ge_iff_le, UInt8.le_iff_toNat_le, UInt32.toNat_toUInt8]; omega

/-- Discharge the verifier's two static checks and the scanner's leader
    marks for a decoded instruction whose fields are known. -/
local macro "slot_fin " "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (config := { decide := true }) [checkRegistersRaw, checkInsnStaticWithMode, markOf,
    Insn.slots, aluClass, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw, $hs,*])

local macro "slot_done " "[" hs:Lean.Parser.Tactic.simpLemma,* "]" " from " hdec:term ", "
    hread:term ", " hz:term : tactic => `(tactic|
  (refine ⟨_, ⟨$hdec, _, $hread, ?_, ?_⟩, ?_, ?_, $hz, ?_, ?_⟩ <;>
    first | omega | slot_fin [$hs,*]))

set_option maxHeartbeats 2000000 in
/-- Whenever one scanner step accepts the word at `pc`, the verifier's decode
    pass accepts the same instruction, advances to the same `pc'`, and the
    scanner's new leader set is `markOf` of that instruction. -/
theorem stepW_sound (ver : Version) (text : ByteArray) (n pc : Nat) (hn : n = text.size / 8)
    (hpc : pc < n) (w : RawWord) (k : UInt8) (bs bs' : BitSet) (pc' : Nat)
    (hread : readRawWord text pc = some w) (hG : Good ver text pc w k)
    (h : stepW ver text n pc k w bs = some (pc', bs')) :
    ∃ insn, SlotOk ver text n pc insn ∧ pc' = pc + insn.slots ∧ pc' ≤ n ∧ w.opc ≠ 0 ∧
      (insn.slots = 2 → text.get! (8 * (pc + 1)) = 0) ∧
      markOf ver text n pc insn bs = some bs' := by
  obtain ⟨opc, dst, src, off, imm⟩ := w
  simp only [stepW] at h
  by_cases c1 : src > 10
  · simp [c1] at h
  simp only [c1, ↓reduceIte] at h
  by_cases c2 : dst ≥ 10
  · -- `r10` as a store base, or the v1/v2 stack-frame bump
    simp only [c2, ↓reduceIte] at h
    split at h
    · rename_i c3
      obtain ⟨rfl, rfl⟩ : pc + 1 = pc' ∧ bs = bs' := by simpa using h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at c3
      obtain ⟨hd, hk | ⟨⟨ho, hb⟩, hi⟩⟩ := c3
      · subst hk; subst hd
        obtain ⟨insn, hdec, hsh⟩ := hG.store
        have hz := opc_ne_zero_of_decode hread hdec
        rcases hsh.store_inv with ⟨m, o, rfl⟩ | ⟨m, o, i, rfl⟩
        · slot_done [c1] from hdec, hread, hz
        · slot_done [c1] from hdec, hread, hz
      · subst ho; subst hd
        have hdec := decode_add64 (ver := ver) (perm := ver.staticSyscalls) hread rfl
        have hm := int32_mod64 imm hi
        slot_done [c1, hb, hm] from hdec, hread, (by simp)
    · cases h
  have hd9 := u8_le9 c2
  obtain ⟨hdgt, hdne, -⟩ := u8_facts hd9
  simp only [c2, ↓reduceIte] at h
  split at h
  · -- no operand check: loads, stores, register ALU, unchecked immediate ALU
    rename_i c3
    obtain ⟨rfl, rfl⟩ : pc + 1 = pc' ∧ bs = bs' := by simpa using h
    simp only [Bool.or_eq_true, beq_iff_eq] at c3
    rcases c3 with rfl | rfl
    · obtain ⟨insn, hdec, hsh⟩ := hG.plain
      have hz := opc_ne_zero_of_decode hread hdec
      rcases hsh.plain_inv with ⟨m, o, rfl⟩ | ⟨op, rfl⟩ | ⟨op, rfl⟩ | ⟨op, i, hop, rfl⟩ |
        ⟨op, i, hop, rfl⟩
      · slot_done [c1, hd9, hdgt, hdne] from hdec, hread, hz
      · slot_done [c1, hd9, hdgt, hdne] from hdec, hread, hz
      · slot_done [c1, hd9, hdgt, hdne] from hdec, hread, hz
      · cases op <;> simp [aluClass] at hop <;> slot_done [c1, hd9, hdgt, hdne] from hdec, hread, hz
      · cases op <;> simp [aluClass] at hop <;> slot_done [c1, hd9, hdgt, hdne] from hdec, hread, hz
    · obtain ⟨insn, hdec, hsh⟩ := hG.store
      have hz := opc_ne_zero_of_decode hread hdec
      rcases hsh.store_inv with ⟨m, o, rfl⟩ | ⟨m, o, i, rfl⟩
      · slot_done [c1, hd9, hdgt, hdne] from hdec, hread, hz
      · slot_done [c1, hd9, hdgt, hdne] from hdec, hread, hz
  split at h
  · -- `LDDW`: the second slot is in bounds and its opcode byte is zero
    rename_i c4
    have hk : k = 8 := by simpa using c4
    subst hk
    split at h
    · cases h
    rename_i c5
    obtain ⟨rfl, rfl⟩ : pc + 2 = pc' ∧ bs = bs' := by simpa using h
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not]
      at c5
    obtain ⟨hlt, hb0⟩ := c5
    obtain ⟨ho, hv⟩ := hG.wide
    have ho' : opc = 0x18 := ho
    subst ho'
    obtain ⟨w2, hr2, ho2⟩ := readRawWord_opc text (pc + 1) (by omega)
    have hdec := decode_lddw (perm := ver.staticSyscalls) hread rfl hv hr2 (ho2.trans hb0)
    slot_done [c1, hd9, hdgt, hdne, hb0] from hdec, hread, (by simp)
  split at h
  · rename_i c6
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c6
    rcases c6 with rfl | ⟨rfl, rfl⟩
    · -- branches: the target is in bounds and not an `LDDW` second half
      have hcast : ((pc + 1 : Nat) : Int) + off.toInt = (pc : Int) + 1 + off.toInt := rfl
      simp only [relOff, show ((7 : UInt8) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        Bool.false_and, hcast] at h
      split at h
      · cases h
      rename_i c7
      obtain ⟨rfl, rfl⟩ : pc + 1 = pc' ∧ _ = bs' := by simpa using h
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, Nat.not_le] at c7
      obtain ⟨⟨h0, hlt⟩, hb⟩ := c7
      obtain ⟨insn, hdec, hsh⟩ := hG.jump
      have hz := opc_ne_zero_of_decode hread hdec
      have ht : jumpTargetPc pc off = ((pc : Int) + 1 + off.toInt).toNat := rfl
      have hjn : ¬ ((n : Int) ≤ (pc : Int) + 1 + off.toInt) := by omega
      rcases hsh.jump_inv with rfl | ⟨c, i, rfl⟩ | ⟨c, rfl⟩ | ⟨c, i, rfl⟩ | ⟨c, rfl⟩
      all_goals slot_done [c1, hd9, hdgt, hdne, ht, h0, hjn, hlt, hb] from hdec, hread, hz
    · -- relative internal call
      have ho : opc = 0x85 := hG.call
      subst ho
      have hdec := decode_call_rel (ver := ver) hread rfl rfl
      have hcast : (((pc + 1 : Nat) : Int) + (Int32.ofUInt32 imm).toInt) =
          (pc : Int) + 1 + (Int32.ofUInt32 imm).toInt := rfl
      simp only [relOff, show ((1 : UInt8) == 1) = true from rfl, ↓reduceIte, Bool.true_and,
        hcast] at h
      rw [← hn] at hdec
      dsimp only at hdec
      generalize (pc : Int) + 1 + (Int32.ofUInt32 imm).toInt = tgt at h hdec
      split at h
      · rename_i c7
        split at h
        · rename_i c8
          obtain ⟨rfl, rfl⟩ : pc + 1 = pc' ∧ _ = bs' := by simpa using h
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at c8
          obtain ⟨c8, c9⟩ := c8
          have hoob : (decide (tgt < 0) || decide (tgt ≥ (n : Int))) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
          have hdec' : decodeAtWithMode ver text pc ver.staticSyscalls = .ok (.callImm n) := by
            rw [hdec]; simp only [hoob, c8, ↓reduceIte]
          slot_done [c1, hd9, hdgt, hdne, c8] from hdec', hread, (by simp)
        · cases h
      · rename_i c7
        obtain ⟨rfl, rfl⟩ : pc + 1 = pc' ∧ _ = bs' := by simpa using h
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, Nat.not_le] at c7
        obtain ⟨⟨h0, hlt⟩, hb⟩ := c7
        have hoob : ¬ (decide (tgt < 0) || decide (tgt ≥ (n : Int))) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
        have hdec' : decodeAtWithMode ver text pc ver.staticSyscalls =
            .ok (.callImm tgt.toNat) := by
          rw [hdec]; simp only [hoob, Bool.false_eq_true, ↓reduceIte]
        slot_done [c1, hd9, hdgt, hdne, hlt, Nat.not_le.mpr hlt, hb] from hdec', hread, (by simp)
  rename_i c6
  split at h
  · -- `exit`, syscalls and unresolved v3 calls, `callx`
    rename_i c9
    obtain ⟨rfl, rfl⟩ : pc + 1 = pc' ∧ _ = bs' := by simpa using h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c9
    rcases c9 with (rfl | rfl) | ⟨rfl, hcx⟩
    · have ho : opc = 0x95 := hG.exit
      subst ho
      have hdec := decode_exit (ver := ver) (perm := ver.staticSyscalls) hread rfl
      slot_done [c1, hd9, hdgt, hdne] from hdec, hread, (by simp)
    · have ho : opc = 0x85 := hG.call
      subst ho
      have hs1 : src ≠ 1 := by simpa using c6
      have hdec := decode_call_other (ver := ver) hread rfl hs1
      rw [← hn] at hdec
      dsimp only at hdec
      split at hdec
      · rename_i c10
        slot_done [c1, hd9, hdgt, hdne, c10.1] from hdec, hread, (by simp)
      · slot_done [c1, hd9, hdgt, hdne] from hdec, hread, (by simp)
    · have ho : opc = 0x8d := hG.callx
      subst ho
      have hdec := decode_callx (ver := ver) (perm := ver.staticSyscalls) hread rfl
      cases ver <;> simp [callxOk, Version.callxUsesDst, Version.callxUsesSrc] at hcx hdec
      · obtain ⟨hi16, hi10⟩ := imm_small imm hcx
        simp only [hi16, ↓reduceIte] at hdec
        slot_done [c1, hd9, hdgt, hdne, hi10] from hdec, hread, (by simp)
      · obtain ⟨hi16, hi10⟩ := imm_small imm hcx
        simp only [hi16, ↓reduceIte] at hdec
        slot_done [c1, hd9, hdgt, hdne, hi10] from hdec, hread, (by simp)
      · slot_done [c1, hd9, hdgt, hdne, hcx] from hdec, hread, (by simp)
      · slot_done [c1, hd9, hdgt, hdne, c2] from hdec, hread, (by simp)
  split at h
  · -- immediate operand checks: shift amount, nonzero divisor, byte-swap width
    rename_i c10
    obtain ⟨rfl, rfl⟩ : pc + 1 = pc' ∧ bs = bs' := by simpa using h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at c10
    rcases c10 with ((⟨rfl, hi⟩ | ⟨rfl, hi⟩) | ⟨rfl, hi⟩) | ⟨rfl, hi⟩
    · obtain ⟨insn, hdec, hsh⟩ := hG.shift32
      have hz := opc_ne_zero_of_decode hread hdec
      obtain ⟨op, hop, rfl⟩ := hsh.shift32_inv
      have hlt : imm.toNat < 32 := by
        have := UInt32.lt_iff_toNat_lt.mp hi; exact this
      have himm := int32_toInt_of_lt imm (by omega)
      have hs0 : ¬ ((Int32.ofUInt32 imm).toInt < 0) := by omega
      have hs1 : ¬ (32 ≤ (Int32.ofUInt32 imm).toInt) := by omega
      cases op <;> simp [aluClass] at hop <;>
        slot_done [c1, hd9, hdgt, hdne, hs0, hs1] from hdec, hread, hz
    · obtain ⟨insn, hdec, hsh⟩ := hG.shift64
      have hz := opc_ne_zero_of_decode hread hdec
      obtain ⟨op, hop, rfl⟩ := hsh.shift64_inv
      have hlt : imm.toNat < 64 := by
        have := UInt32.lt_iff_toNat_lt.mp hi; exact this
      have himm := int32_toInt_of_lt imm (by omega)
      have hs0 : ¬ ((Int32.ofUInt32 imm).toInt < 0) := by omega
      have hs1 : ¬ (64 ≤ (Int32.ofUInt32 imm).toInt) := by omega
      cases op <;> simp [aluClass] at hop <;>
        slot_done [c1, hd9, hdgt, hdne, hs0, hs1] from hdec, hread, hz
    · obtain ⟨insn, hdec, hsh⟩ := hG.divisor
      have hz := opc_ne_zero_of_decode hread hdec
      have hne := int32_ne_zero imm hi
      obtain ⟨op, hop, rfl | rfl⟩ := hsh.divisor_inv
      · cases op <;> simp [aluClass] at hop <;>
          slot_done [c1, hd9, hdgt, hdne, hne] from hdec, hread, hz
      · cases op <;> simp [aluClass] at hop <;>
          slot_done [c1, hd9, hdgt, hdne, hne] from hdec, hread, hz
    · have hi' : imm = 16 ∨ imm = 32 ∨ imm = 64 := by
        rcases hi with (h1 | h1) | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
      rcases hG.endian with ⟨ho, hv⟩ | ho
      · have ho' : opc = 0xd4 := ho
        subst ho'
        obtain ⟨kind, hdec⟩ := decode_le (perm := ver.staticSyscalls) hread rfl hv hi'
        slot_done [c1, hd9, hdgt, hdne] from hdec, hread, (by simp)
      · have ho' : opc = 0xdc := ho
        subst ho'
        obtain ⟨kind, hdec⟩ := decode_be (ver := ver) (perm := ver.staticSyscalls) hread rfl hi'
        slot_done [c1, hd9, hdgt, hdne] from hdec, hread, (by simp)
  · cases h

/-! ## The verifier's two passes along a scanner run -/

theorem decodeLoop_step {ver : Version} {text : ByteArray} {n pc : Nat}
    {insns : _} {insn : Insn} (hpc : pc < n) (hok : SlotOk ver text n pc insn) :
    verifyDecodeLoopWithMode ver text n pc insns ver.staticSyscalls =
      verifyDecodeLoopWithMode ver text n (pc + insn.slots) (insns.set! pc (some insn))
        ver.staticSyscalls := by
  obtain ⟨hdec, w, hread, hreg, hst⟩ := hok
  rw [verifyDecodeLoopWithMode]
  simp only [hpc, ↓reduceDIte, hdec, hread, hreg, hst]

theorem decodeLoop_done {ver : Version} {text : ByteArray} {n pc : Nat}
    {insns : _} {perm : Bool} (h : ¬ pc < n) :
    verifyDecodeLoopWithMode ver text n pc insns perm = .ok insns := by
  rw [verifyDecodeLoopWithMode]
  simp only [h, ↓reduceDIte]

theorem slots_cases (insn : Insn) : insn.slots = 1 ∨ insn.slots = 2 := by
  cases insn <;> simp [Insn.slots]

/-- The step the scanner takes at an in-bounds `pc`, with the facts
    `stepW_sound` gives about it. -/
theorem scan_step (ver : Version) (text : ByteArray) (n : Nat) (hn : n = text.size / 8)
    (fuel pc : Nat) (bs bsF : BitSet) (hpc : pc < n)
    (h : scan ver text (classes ver) n (fuel + 1) pc bs = some bsF) :
    ∃ pc' bs' insn, scan ver text (classes ver) n fuel pc' bs' = some bsF ∧
      SlotOk ver text n pc insn ∧ pc' = pc + insn.slots ∧ pc' ≤ n ∧ text.get! (8 * pc) ≠ 0 ∧
      (insn.slots = 2 → text.get! (8 * (pc + 1)) = 0) ∧ TargetOk ver text n pc insn ∧
      markOf ver text n pc insn bs = some bs' := by
  rw [scan_succ] at h
  have hge : ¬ pc ≥ n := by omega
  simp only [hge, ↓reduceIte] at h
  have hsz : 8 * pc + 8 ≤ text.size := by omega
  have hread := readRawWord_scan text pc hsz
  have hG := class_good ver text pc _ hread
  cases hstep : stepW ver text n pc
      ((classes ver).get! (Trjitt.FastByteSlab.baReadU64LE text (8 * pc)).toUInt8.toNat)
      ⟨(Trjitt.FastByteSlab.baReadU64LE text (8 * pc)).toUInt8,
       ((Trjitt.FastByteSlab.baReadU64LE text (8 * pc)) >>> 8).toUInt8 &&& 15,
       (((Trjitt.FastByteSlab.baReadU64LE text (8 * pc)) >>> 8).toUInt8 >>> 4) &&& 15,
       Int16.ofUInt16 ((Trjitt.FastByteSlab.baReadU64LE text (8 * pc)) >>> 16).toUInt16,
       ((Trjitt.FastByteSlab.baReadU64LE text (8 * pc)) >>> 32).toUInt32⟩ bs with
  | none => rw [hstep] at h; cases h
  | some p =>
    obtain ⟨pc', bs'⟩ := p
    rw [hstep] at h
    obtain ⟨insn, hok, hpc', hle, hz, hl2, hmark⟩ :=
      stepW_sound ver text n pc hn hpc _ _ bs bs' pc' hread hG hstep
    obtain ⟨w', hr', ho'⟩ := readRawWord_opc text pc hsz
    rw [hread] at hr'
    cases hr'
    exact ⟨pc', bs', insn, h, hok, hpc', hle, ho' ▸ hz, hl2, markOf_targetOk hmark, hmark⟩

/-- Decode pass. Along an accepting scanner run the verifier's first pass
    succeeds. In its result a slot is empty exactly when its opcode byte is
    zero (the one-pass test the scanner uses for branch targets), and every
    filled slot holds an instruction that passed the verifier's checks, fits
    in the text, and transfers control only to accepted targets. -/
theorem scan_decode (ver : Version) (text : ByteArray) (n : Nat) (hn : n = text.size / 8) :
    ∀ (fuel pc : Nat) (bs bsF : BitSet) (insns0 : _),
      n ≤ fuel + pc →
      scan ver text (classes ver) n fuel pc bs = some bsF →
      insns0.size = n → (∀ t, pc ≤ t → t < n → insns0[t]! = none) →
      ∃ insnsF, verifyDecodeLoopWithMode ver text n pc insns0 ver.staticSyscalls = .ok insnsF ∧
        insnsF.size = n ∧ (∀ t, t < pc → insnsF[t]! = insns0[t]!) ∧
        (∀ t, pc ≤ t → t < n → (insnsF[t]! = none ↔ text.get! (8 * t) = 0)) ∧
        (∀ t insn, pc ≤ t → t < n → insnsF[t]! = some insn →
          SlotOk ver text n t insn ∧ t + insn.slots ≤ n ∧ TargetOk ver text n t insn) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pc bs bsF insns0 hf _ hsz _
    exact ⟨insns0, decodeLoop_done (by omega), hsz, fun _ _ => rfl, fun t h1 h2 => by omega,
      fun t _ h1 h2 => by omega⟩
  | succ fuel ih =>
    intro pc bs bsF insns0 hf h hsz hnone
    by_cases hpc : pc < n
    · obtain ⟨pc', bs', insn, hscan, hok, hpc', hle, hz, hl2, htgt, -⟩ :=
        scan_step ver text n hn fuel pc bs bsF hpc h
      have hslots := slots_cases insn
      obtain ⟨insnsF, hloop, hszF, hpre, hmid, hall⟩ := ih pc' bs' bsF (insns0.set! pc (some insn))
        (by omega) hscan (by rw [array_set_bang_size]; exact hsz)
        (fun t h1 h2 => by
          rw [getElem_bang_set_bang_ne _ _ _ _ (by omega)]; exact hnone t (by omega) h2)
      have hins : insnsF[pc]! = some insn := by
        rw [hpre pc (by omega), getElem_bang_set_bang_self _ _ _ (by omega)]
      have hsnd : insn.slots = 2 → insnsF[pc + 1]! = none := fun hs2 => by
        rw [hpre _ (by omega), getElem_bang_set_bang_ne _ _ _ _ (by omega)]
        exact hnone _ (by omega) (by omega)
      refine ⟨insnsF, (decodeLoop_step hpc hok).trans (hpc' ▸ hloop), hszF, fun t ht => ?_,
        fun t h1 h2 => ?_, fun t i h1 h2 hi => ?_⟩
      · rw [hpre t (by omega), getElem_bang_set_bang_ne _ _ _ _ (by omega)]
      · by_cases htp : t = pc
        · subst htp
          rw [hins]
          exact ⟨fun hc => (nomatch hc), fun hc => absurd hc hz⟩
        · by_cases ht' : pc' ≤ t
          · exact hmid t ht' h2
          · have hs2 : insn.slots = 2 := by omega
            have ht1 : t = pc + 1 := by omega
            subst ht1
            rw [hsnd hs2]
            exact ⟨fun _ => hl2 hs2, fun _ => rfl⟩
      · by_cases htp : t = pc
        · subst htp
          rw [hins] at hi
          cases hi
          exact ⟨hok, hpc' ▸ hle, htgt⟩
        · by_cases ht' : pc' ≤ t
          · exact hall t i ht' h2 hi
          · have hs2 : insn.slots = 2 := by omega
            have ht1 : t = pc + 1 := by omega
            subst ht1
            rw [hsnd hs2] at hi
            cases hi
    · exact ⟨insns0, decodeLoop_done hpc, hsz, fun _ _ => rfl, fun t h1 h2 => by omega,
        fun t _ h1 h2 => by omega⟩

/-! ## Leader sets -/

/-- A scanner bit set and a verifier leader array mark the same slots. -/
def LeaderMatch (n : Nat) (arr : Array Bool) (bs : BitSet) : Prop :=
  arr.size = n ∧ bs.bytes.size = (n + 7) / 8 ∧ ∀ idx, idx < n → bs.test idx = arr[idx]!

theorem bitSet_test_set (bs : BitSet) (k idx : Nat) (hk : k / 8 < bs.bytes.size) :
    (bs.set k).test idx = (decide (idx = k) || bs.test idx) := by
  by_cases h : idx = k
  · subst h; rw [BitSet.test_set_self bs idx hk]; simp
  · rw [BitSet.test_set_ne bs k idx (Ne.symm h)]; simp [h]

theorem array_get_set (arr : Array Bool) (k idx : Nat) (hk : k < arr.size) :
    (arr.set! k true)[idx]! = (decide (idx = k) || arr[idx]!) := by
  by_cases h : idx = k
  · subst h; rw [getElem_bang_set_bang_self arr idx true hk]; simp
  · rw [getElem_bang_set_bang_ne arr k idx true (Ne.symm h)]; simp [h]

theorem leaderMatch_set {n : Nat} {arr : Array Bool} {bs : BitSet} (hm : LeaderMatch n arr bs)
    (k : Nat) (hk : k < n) : LeaderMatch n (arr.set! k true) (bs.set k) := by
  obtain ⟨ha, hsz, ht⟩ := hm
  refine ⟨by rw [array_set_bang_size]; exact ha, by rw [BitSet.size_set]; exact hsz, fun idx hi => ?_⟩
  rw [bitSet_test_set bs k idx (by omega), array_get_set arr k idx (by omega), ht idx hi]

theorem leaderMatch_next {n : Nat} {arr : Array Bool} {bs : BitSet} (hm : LeaderMatch n arr bs)
    (k : Nat) :
    LeaderMatch n (if k < n then arr.set! k true else arr) (if k < n then bs.set k else bs) := by
  split
  · exact leaderMatch_set hm k ‹_›
  · exact hm

/-- The verifier marks the target first and the fall-through second; the
    scanner does it the other way round. -/
theorem leaderMatch_swap {n : Nat} {arr : Array Bool} {bs : BitSet} (hm : LeaderMatch n arr bs)
    (a b : Nat) (ha : a < n) :
    LeaderMatch n (if b < n then (arr.set! a true).set! b true else arr.set! a true)
      ((if b < n then bs.set b else bs).set a) := by
  obtain ⟨hsa, hsz, ht⟩ := hm
  split
  · rename_i hb
    refine ⟨by rw [array_set_bang_size, array_set_bang_size]; exact hsa,
      by rw [BitSet.size_set, BitSet.size_set]; exact hsz, fun idx hi => ?_⟩
    rw [bitSet_test_set _ a idx (by rw [BitSet.size_set]; omega),
      bitSet_test_set bs b idx (by omega),
      array_get_set _ b idx (by rw [array_set_bang_size]; omega),
      array_get_set arr a idx (by omega), ht idx hi]
    cases decide (idx = a) <;> cases decide (idx = b) <;> rfl
  · exact leaderMatch_set ⟨hsa, hsz, ht⟩ a ha

/-- Leader pass, one instruction: what the scanner marks is what the
    verifier's second pass marks, given the zero-opcode characterisation of
    empty slots. -/
theorem mark_sound (ver : Version) (text : ByteArray) (n pc : Nat) (insn : Insn)
    (insns : _) (arr : Array Bool) (bs bs' : BitSet)
    (hm : LeaderMatch n arr bs) (hins : insns[pc]! = some insn)
    (hmid : ∀ t, t < n → (insns[t]! = none ↔ text.get! (8 * t) = 0))
    (hmark : markOf ver text n pc insn bs = some bs') :
    ∃ arr', verifyMarkLeadersStepWithMode n insns pc arr ver.staticSyscalls = .ok arr' ∧
      LeaderMatch n arr' bs' := by
  have hjump : ∀ tgt (perm : Bool),
      (if tgt ≥ n ∨ text.get! (8 * tgt) = 0 then
        (if perm ∧ tgt ≥ n then some (if pc + 1 < n then bs.set (pc + 1) else bs) else none)
       else some ((if pc + 1 < n then bs.set (pc + 1) else bs).set tgt)) = some bs' →
      (tgt < n ∧ insns[tgt]!.isNone = false ∧
        LeaderMatch n (if pc + 1 < n then (arr.set! tgt true).set! (pc + 1) true
          else arr.set! tgt true) bs') ∨
      (perm = true ∧ tgt ≥ n ∧
        LeaderMatch n (if pc + 1 < n then arr.set! (pc + 1) true else arr) bs') := by
    intro tgt perm h
    split at h
    · rename_i hc
      split at h
      · rename_i hp
        cases h
        exact Or.inr ⟨hp.1, hp.2, leaderMatch_next hm _⟩
      · cases h
    · rename_i hc
      cases h
      have hlt : tgt < n := by omega
      have hnz : ¬ insns[tgt]! = none := fun he => hc (Or.inr ((hmid tgt hlt).mp he))
      refine Or.inl ⟨hlt, ?_, leaderMatch_swap hm tgt (pc + 1) hlt⟩
      cases hi : insns[tgt]! with
      | none => exact absurd hi hnz
      | some _ => rfl
  unfold verifyMarkLeadersStepWithMode
  rw [hins]
  cases insn
  case ja off =>
    rcases hjump (jumpTargetPc pc off) false hmark with ⟨h1, h2, h3⟩ | ⟨h1, -, -⟩
    · exact ⟨_, by simp [Nat.not_le.mpr h1, h2], h3⟩
    · cases h1
  case jcc64Imm c d off i =>
    rcases hjump (jumpTargetPc pc off) false hmark with ⟨h1, h2, h3⟩ | ⟨h1, -, -⟩
    · exact ⟨_, by simp [Nat.not_le.mpr h1, h2], h3⟩
    · cases h1
  case jcc64Reg c d s' off =>
    rcases hjump (jumpTargetPc pc off) false hmark with ⟨h1, h2, h3⟩ | ⟨h1, -, -⟩
    · exact ⟨_, by simp [Nat.not_le.mpr h1, h2], h3⟩
    · cases h1
  case jcc32Imm c d off i =>
    rcases hjump (jumpTargetPc pc off) false hmark with ⟨h1, h2, h3⟩ | ⟨h1, -, -⟩
    · exact ⟨_, by simp [Nat.not_le.mpr h1, h2], h3⟩
    · cases h1
  case jcc32Reg c d s' off =>
    rcases hjump (jumpTargetPc pc off) false hmark with ⟨h1, h2, h3⟩ | ⟨h1, -, -⟩
    · exact ⟨_, by simp [Nat.not_le.mpr h1, h2], h3⟩
    · cases h1
  case callImm tgt =>
    rcases hjump tgt ver.staticSyscalls hmark with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨_, by simp [Nat.not_le.mpr h1, h2], h3⟩
    · exact ⟨_, by simp [h1, h2], h3⟩
  case callSyscall hash =>
    simp only [markOf, Option.some.injEq] at hmark
    exact ⟨_, rfl, hmark ▸ leaderMatch_next hm _⟩
  case callReg r =>
    simp only [markOf, Option.some.injEq] at hmark
    exact ⟨_, rfl, hmark ▸ leaderMatch_next hm _⟩
  case exit =>
    simp only [markOf, Option.some.injEq] at hmark
    exact ⟨_, rfl, hmark ▸ leaderMatch_next hm _⟩
  all_goals
    simp only [markOf, Option.some.injEq] at hmark
    exact ⟨_, rfl, hmark ▸ hm⟩

theorem mark_none (n pc : Nat) (insns : _) (arr : Array Bool) (perm : Bool)
    (h : insns[pc]! = none) : verifyMarkLeadersStepWithMode n insns pc arr perm = .ok arr := by
  unfold verifyMarkLeadersStepWithMode
  rw [h]

theorem markLoop_succ (n : Nat) (insns : _) (perm : Bool) (rem i : Nat)
    (arr arr' : Array Bool)
    (h : verifyMarkLeadersStepWithMode n insns i arr perm = .ok arr') :
    verifyMarkLeadersLoopWithMode n insns perm (rem + 1) i arr =
      verifyMarkLeadersLoopWithMode n insns perm rem (i + 1) arr' := by
  rw [verifyMarkLeadersLoopWithMode, h]

/-- Leader pass. Along an accepting scanner run the verifier's second pass
    succeeds over the decoded slots and ends with the scanner's leader set. -/
theorem scan_mark (ver : Version) (text : ByteArray) (n : Nat) (hn : n = text.size / 8)
    (insnsF : _)
    (hmid : ∀ t, t < n → (insnsF[t]! = none ↔ text.get! (8 * t) = 0)) :
    ∀ (fuel pc : Nat) (bs bsF : BitSet) (insns0 : _) (arr : Array Bool),
      n ≤ fuel + pc → pc ≤ n →
      scan ver text (classes ver) n fuel pc bs = some bsF →
      insns0.size = n → (∀ t, pc ≤ t → t < n → insns0[t]! = none) →
      verifyDecodeLoopWithMode ver text n pc insns0 ver.staticSyscalls = .ok insnsF →
      LeaderMatch n arr bs →
      ∃ arrF, verifyMarkLeadersLoopWithMode n insnsF ver.staticSyscalls (n - pc) pc arr = .ok arrF ∧
        LeaderMatch n arrF bsF := by
  intro fuel
  induction fuel with
  | zero =>
    intro pc bs bsF insns0 arr hf hle h _ _ _ hm
    have h0 : n - pc = 0 := by omega
    rw [h0]
    cases h
    exact ⟨arr, rfl, hm⟩
  | succ fuel ih =>
    intro pc bs bsF insns0 arr hf hle h hsz hnone hloop hm
    by_cases hpc : pc < n
    · obtain ⟨pc', bs', insn, hscan, hok, hpc', hle', -, -, -, hmark⟩ :=
        scan_step ver text n hn fuel pc bs bsF hpc h
      have hsz' : (insns0.set! pc (some insn)).size = n := by rw [array_set_bang_size]; exact hsz
      have hnone' : ∀ t, pc' ≤ t → t < n → (insns0.set! pc (some insn))[t]! = none :=
        fun t h1 h2 => by
          have := slots_cases insn
          rw [getElem_bang_set_bang_ne _ _ _ _ (by omega)]; exact hnone t (by omega) h2
      have hloop' : verifyDecodeLoopWithMode ver text n pc' (insns0.set! pc (some insn))
          ver.staticSyscalls = .ok insnsF := by
        rw [hpc', ← decodeLoop_step hpc hok]; exact hloop
      obtain ⟨insnsF', hl', -, hpre, -, -⟩ := scan_decode ver text n hn fuel pc' bs' bsF
        (insns0.set! pc (some insn)) (by have := slots_cases insn; omega) hscan hsz' hnone'
      have heq : insnsF' = insnsF := by
        rw [hloop'] at hl'; exact (Except.ok.inj hl').symm
      subst heq
      have hins : insnsF'[pc]! = some insn := by
        rw [hpre pc (by have := slots_cases insn; omega),
          getElem_bang_set_bang_self _ _ _ (by omega)]
      obtain ⟨arr', hstep, hm'⟩ := mark_sound ver text n pc insn insnsF' arr bs bs' hm hins hmid hmark
      have hrem : n - pc = (n - (pc + 1)) + 1 := by omega
      rw [hrem, markLoop_succ _ _ _ _ _ _ _ hstep]
      rcases slots_cases insn with hs | hs
      · have hp1 : pc' = pc + 1 := by omega
        subst hp1
        exact ih (pc + 1) bs' bsF _ arr' (by omega) hle' hscan hsz' hnone' hloop' hm'
      · have hp2 : pc' = pc + 2 := by omega
        subst hp2
        have hmidn : insnsF'[pc + 1]! = none := by
          rw [hpre (pc + 1) (by omega), getElem_bang_set_bang_ne _ _ _ _ (by omega)]
          exact hnone _ (by omega) (by omega)
        have hrem2 : n - (pc + 1) = (n - (pc + 2)) + 1 := by omega
        rw [hrem2, markLoop_succ _ _ _ _ _ _ _ (mark_none n (pc + 1) insnsF' arr' _ hmidn)]
        exact ih (pc + 2) bs' bsF _ arr' (by omega) hle' hscan hsz' hnone' hloop' hm'
    · have h0 : n - pc = 0 := by omega
      rw [h0]
      rw [scan_succ] at h
      simp only [show pc ≥ n from by omega, ↓reduceIte, Option.some.injEq] at h
      exact ⟨arr, rfl, h ▸ hm⟩

/-! ## Soundness of `scan?` and `verify` -/

theorem verifyProgramWithConfig_fields {ver : Version} {text : ByteArray} {entry : Nat}
    {cfg : AgaveConfig} {prog : VerifiedProgram}
    (h : verifyProgramWithConfig ver text entry cfg = .ok prog) :
    prog.version = ver ∧ prog.entryPc = entry ∧ prog.cfg = cfg ∧
      prog.numSlots = text.size / 8 ∧
      verifyDecodeLoopWithMode ver text (text.size / 8) 0 (Array.replicate (text.size / 8) none)
        ver.staticSyscalls = .ok prog.insns := by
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
        (text.size / 8) 0 (((Array.replicate (text.size / 8) false).set! 0 true).set! entry true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders => rw [hmk] at h; injection h with hp; subst hp; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Unfold `scan?` into its guard and the underlying `scan` run. -/
theorem scan?_run {ver : Version} {text : ByteArray} {entry : Nat} {bs : BitSet}
    (h : scan? ver text entry = some bs) :
    text.size % 8 = 0 ∧ entry < text.size / 8 ∧
      scan ver text (classes ver) (text.size / 8) (text.size / 8) 0
        (((BitSet.empty (text.size / 8)).set 0).set entry) = some bs := by
  unfold scan? at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact ⟨hc.1, hc.2, h⟩
  · cases h

/-- **Soundness of the fast scanner.** Whatever raw `.text` `scan?` accepts,
    the reference verifier accepts under every configuration, and the bit set
    the scanner returns is the verifier's block-leader set. -/
theorem scan?_sound (ver : Version) (text : ByteArray) (entry : Nat) (bs : BitSet)
    (cfg : AgaveConfig) (h : scan? ver text entry = some bs) :
    ∃ prog, verifyProgramWithConfig ver text entry cfg = .ok prog ∧
      prog.numSlots = text.size / 8 ∧
      ∀ i, i < text.size / 8 → bs.test i = prog.isLeader[i]! := by
  obtain ⟨hmod, hent, h⟩ := scan?_run h
  obtain ⟨insnsF, hloop, hszF, -, hmid, -⟩ := scan_decode ver text (text.size / 8) rfl
    (text.size / 8) 0 _ bs (Array.replicate (text.size / 8) none) (by omega) h (by simp)
    (fun t _ ht => by simp [ht])
  have hm0 : LeaderMatch (text.size / 8)
      (((Array.replicate (text.size / 8) false).set! 0 true).set! entry true)
      (((BitSet.empty (text.size / 8)).set 0).set entry) := by
    apply leaderMatch_set _ entry hent
    apply leaderMatch_set _ 0 (by omega)
    refine ⟨by simp, by simp [BitSet.empty], fun idx hi => ?_⟩
    rw [FastFrontend.bitSet_test_empty]; simp [hi]
  obtain ⟨arrF, hmark, hmF⟩ := scan_mark ver text _ rfl insnsF
    (fun t ht => hmid t (Nat.zero_le _) ht) (text.size / 8) 0 _ bs _ _ (by omega) (Nat.zero_le _)
    h (by simp) (fun t _ ht => by simp [ht]) hloop hm0
  rw [Nat.sub_zero] at hmark
  have h1 : ¬ (text.size == 0) = true := by simp only [beq_iff_eq]; omega
  have h2 : ¬ (text.size % 8 != 0) = true := by simp [hmod]
  have h3 : ¬ entry ≥ text.size / 8 := by omega
  have key : ∃ prog, verifyProgramWithConfig ver text entry cfg = .ok prog ∧
      prog.isLeader = arrF := by
    dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
    simp only [h1, h2, h3, ↓reduceIte, hloop, hmark]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨prog, hprog, hlead⟩ := key
  exact ⟨prog, hprog, (verifyProgramWithConfig_fields hprog).2.2.2.1,
    fun i hi => by rw [hlead]; exact hmF.2.2 i hi⟩

/-- **Per-slot invariants of an accepted text**, stated on the slots the
    reference verifier decodes. A slot is the second half of an `LDDW` (empty
    in `prog.insns`) exactly when its opcode byte is zero. Every other slot
    decodes, passes the register and operand checks, fits in the text with its
    second half, and branches or calls only to in-bounds instruction starts,
    except for the unresolved internal calls that v3 traps at run time. -/
theorem scan?_slots (ver : Version) (text : ByteArray) (entry : Nat) (bs : BitSet)
    (cfg : AgaveConfig) (prog : VerifiedProgram) (h : scan? ver text entry = some bs)
    (hv : verifyProgramWithConfig ver text entry cfg = .ok prog) :
    (∀ t, t < text.size / 8 → (prog.insns[t]! = none ↔ text.get! (8 * t) = 0)) ∧
    ∀ t insn, t < text.size / 8 → prog.insns[t]! = some insn →
      SlotOk ver text (text.size / 8) t insn ∧ t + insn.slots ≤ text.size / 8 ∧
      (∀ off, insn = .ja off ∨ (∃ c d i, insn = .jcc64Imm c d off i) ∨
          (∃ c d s, insn = .jcc64Reg c d s off) ∨ (∃ c d i, insn = .jcc32Imm c d off i) ∨
          (∃ c d s, insn = .jcc32Reg c d s off) →
        jumpTargetPc t off < text.size / 8 ∧ prog.insns[jumpTargetPc t off]! ≠ none) ∧
      (∀ tgt, insn = .callImm tgt →
        (tgt < text.size / 8 ∧ prog.insns[tgt]! ≠ none) ∨ ver.staticSyscalls = true) := by
  obtain ⟨-, -, h⟩ := scan?_run h
  obtain ⟨insnsF, hloop, -, -, hmid, hall⟩ := scan_decode ver text (text.size / 8) rfl
    (text.size / 8) 0 _ bs (Array.replicate (text.size / 8) none) (by omega) h (by simp)
    (fun t _ ht => by simp [ht])
  have heq : insnsF = prog.insns := by
    rw [(verifyProgramWithConfig_fields hv).2.2.2.2] at hloop
    exact (Except.ok.inj hloop).symm
  rw [heq] at hmid hall
  have hmid' : ∀ t, t < text.size / 8 → (prog.insns[t]! = none ↔ text.get! (8 * t) = 0) :=
    fun t ht => hmid t (Nat.zero_le _) ht
  refine ⟨hmid', fun t insn ht hi => ?_⟩
  obtain ⟨hok, hfit, htgt⟩ := hall t insn (Nat.zero_le _) ht hi
  refine ⟨hok, hfit, fun off hj => ?_, fun tgt hc => ?_⟩
  · have hT : jumpTargetPc t off < text.size / 8 ∧ text.get! (8 * jumpTargetPc t off) ≠ 0 := by
      rcases hj with rfl | ⟨c, d, i, rfl⟩ | ⟨c, d, s, rfl⟩ | ⟨c, d, i, rfl⟩ | ⟨c, d, s, rfl⟩ <;>
        exact htgt
    exact ⟨hT.1, fun hn => hT.2 ((hmid' _ hT.1).mp hn)⟩
  · subst hc
    rcases htgt with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨h1, fun hn => h2 ((hmid' _ h1).mp hn)⟩
    · exact Or.inr h1

/-- An accepted text lifts to a well-formed packed program: the hypothesis the
    end-to-end theorems place on `verifyProgramWithConfig` holds for every text
    the scanner lets through. -/
theorem scan?_lift_wf (ver : Version) (text : ByteArray) (entry : Nat) (bs : BitSet)
    (cfg : AgaveConfig) (h : scan? ver text entry = some bs) :
    ∃ prog, verifyProgramWithConfig ver text entry cfg = .ok prog ∧
      PackedIrWf (liftVerifiedProgramWithRaw prog text) := by
  obtain ⟨prog, hprog, -, -⟩ := scan?_sound ver text entry bs cfg h
  exact ⟨prog, hprog, verifyProgramWithConfig_liftWithRaw_wf ver text entry cfg prog hprog⟩

theorem list_forIn_leaders (A : Array Bool) (l : List Nat) (bs0 : BitSet) :
    forIn (m := Except VerifyError) l bs0 (fun i s =>
        if A[i]! = true then Except.ok (ForInStep.yield (s.set i))
        else Except.ok (ForInStep.yield s)) =
      Except.ok (l.foldl (fun s i => if A[i]! = true then s.set i else s) bs0) := by
  induction l generalizing bs0 with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.foldl_cons]
    split
    · exact ih _
    · exact ih _

theorem fold_leaders_test (A : Array Bool) (n : Nat) :
    ∀ (l : List Nat) (bs0 : BitSet), bs0.bytes.size = (n + 7) / 8 → (∀ x ∈ l, x < n) →
      ∀ i, i < n → (l.foldl (fun s i => if A[i]! = true then s.set i else s) bs0).test i =
        ((decide (i ∈ l) && A[i]!) || bs0.test i) := by
  intro l
  induction l with
  | nil => intro bs0 _ _ i _; simp
  | cons a l ih =>
    intro bs0 hsz hl i hi
    rw [List.foldl_cons]
    have ha : a < n := hl a (List.mem_cons_self ..)
    have hl' : ∀ x ∈ l, x < n := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    by_cases hA : A[a]! = true
    · simp only [hA, ↓reduceIte]
      rw [ih (bs0.set a) (by rw [BitSet.size_set]; exact hsz) hl' i hi,
        bitSet_test_set bs0 a i (by omega)]
      by_cases hia : i = a
      · subst hia; simp [hA]
      · simp [hia]
    · simp only [hA, Bool.false_eq_true, ↓reduceIte]
      rw [ih bs0 hsz hl' i hi]
      by_cases hia : i = a
      · subst hia; simp [hA]
      · simp [hia]

/-- **Soundness of the lazy verifier entry point.** Whenever `X64Lazy.verify`
    returns a program, on its fast path or on its diagnostic fallback, the
    reference verifier accepts the same text, and the returned program has
    that verified program's version, configuration, entry, slot count and
    block leaders, over the unmodified raw text. -/
theorem verify_sound (ver : Version) (cfg : AgaveConfig) (text : ByteArray) (entry : Nat)
    (p : PackedIrProg) (h : verify ver cfg text entry = .ok p) :
    ∃ prog, verifyProgramWithConfig ver text entry cfg = .ok prog ∧
      p.version = prog.version ∧ p.cfg = prog.cfg ∧ p.entryPc = prog.entryPc ∧
      p.numSlots = prog.numSlots ∧ p.rawText = text ∧
      ∀ i, i < prog.numSlots → p.isLeader i = prog.isLeader[i]! := by
  unfold verify at h
  cases hs : scan? ver text entry with
  | some bs =>
    obtain ⟨prog, hprog, hnum, hl⟩ := scan?_sound ver text entry bs cfg hs
    obtain ⟨hv, he, hc, -, -⟩ := verifyProgramWithConfig_fields hprog
    simp only [hs, bind, Except.bind, pure, Except.pure] at h
    cases h
    exact ⟨prog, hprog, hv.symm, hc.symm, he.symm, hnum.symm, rfl, fun i hi => hl i (hnum ▸ hi)⟩
  | none =>
    simp only [hs, bind, Except.bind, pure, Except.pure] at h
    cases hv : verifyProgramWithConfig ver text entry cfg with
    | error e => simp [hv] at h
    | ok prog =>
      obtain ⟨hver, he, hc, hnum, -⟩ := verifyProgramWithConfig_fields hv
      simp only [hv, Std.Legacy.Range.forIn_eq_forIn_range', list_forIn_leaders] at h
      cases h
      refine ⟨prog, rfl, hver.symm, hc.symm, he.symm, hnum.symm, rfl, fun i hi => ?_⟩
      rw [hnum] at hi
      show BitSet.test _ i = _
      rw [fold_leaders_test prog.isLeader (text.size / 8) _ _ (by simp [BitSet.empty])
        (fun x hx => by simp [List.mem_range'_1, Std.Legacy.Range.size] at hx; omega) i hi,
        FastFrontend.bitSet_test_empty]
      simp [List.mem_range'_1, Std.Legacy.Range.size, hi]

/-! ## The hypotheses are inhabited -/

/-- A four-block v3 text: `lddw r1`, `jeq r1, 0, +1`, `call +1`, `exit`, `exit`. -/
def witnessText : ByteArray :=
  ⟨#[0x18, 0x01, 0, 0, 5, 0, 0, 0,   0, 0, 0, 0, 0, 0, 0, 0,
     0x15, 0x01, 1, 0, 0, 0, 0, 0,
     0x85, 0x10, 0, 0, 1, 0, 0, 0,
     0x95, 0, 0, 0, 0, 0, 0, 0,
     0x95, 0, 0, 0, 0, 0, 0, 0]⟩

/-- The same text with the branch retargeted into the middle of the `lddw`. -/
def rejectedText : ByteArray :=
  ⟨#[0x18, 0x01, 0, 0, 5, 0, 0, 0,   0, 0, 0, 0, 0, 0, 0, 0,
     0x15, 0x01, 0xfe, 0xff, 0, 0, 0, 0,
     0x85, 0x10, 0, 0, 1, 0, 0, 0,
     0x95, 0, 0, 0, 0, 0, 0, 0,
     0x95, 0, 0, 0, 0, 0, 0, 0]⟩

set_option maxRecDepth 100000 in
/-- The scanner accepts the witness and marks slots 0, 3, 4 and 5 as leaders
    (entry, branch fall-through, branch target and call fall-through, call target). -/
theorem witness_accepted :
    (scan? .v3 witnessText 0).map (fun bs => (List.range 6).map bs.test) =
      some [true, false, false, true, true, true] := by decide +kernel

set_option maxRecDepth 100000 in
theorem rejected_refused : (scan? .v3 rejectedText 0).isNone = true := by decide +kernel

/-- `lddw r1`, `call -2`, `exit`: the call goes to the second slot of the `lddw`. -/
def callIntoConstant : ByteArray :=
  ⟨#[0x18, 0x01, 0, 0, 5, 0, 0, 0,   0, 0, 0, 0, 0, 0, 0, 0,
     0x85, 0x10, 0, 0, 0xfe, 0xff, 0xff, 0xff,
     0x95, 0, 0, 0, 0, 0, 0, 0]⟩

set_option maxRecDepth 100000 in
/-- Only the fast scan declines here. The fallback diagnostic is proved separately below. -/
theorem callIntoConstant_refused : (scan? .v3 callIntoConstant 0).isNone = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The lazy verifier itself rejects this four-slot v3 program. The immediate call
    at slot 2 targets slot 1, the high word of the constant at slot 0. -/
theorem callIntoConstant_error :
    verify .v3 (.forVersion .v3) callIntoConstant 0 = .error (.jumpIntoLddwMiddle 2 1) := by
  have diagnostic (r : Except VerifyError PackedIrProg) :
      (match r with | .error e => some e | .ok _ => none) = some (.jumpIntoLddwMiddle 2 1) →
      r = .error (.jumpIntoLddwMiddle 2 1) := by
    cases r with
    | error e => exact fun h => congrArg Except.error (Option.some.inj h)
    | ok _ => intro h; cases h
  exact diagnostic _ (by decide +kernel)

#trjitt_verify_axioms callIntoConstant_refused
#trjitt_verify_axioms callIntoConstant_error
#trjitt_verify_axioms scan_succ
#trjitt_verify_axioms readRawWord_scan
#trjitt_verify_axioms stepW_sound
#trjitt_verify_axioms scan_step
#trjitt_verify_axioms scan_decode
#trjitt_verify_axioms mark_sound
#trjitt_verify_axioms scan_mark
#trjitt_verify_axioms scan?_sound
#trjitt_verify_axioms scan?_slots
#trjitt_verify_axioms scan?_lift_wf
#trjitt_verify_axioms verify_sound
#trjitt_verify_axioms witness_accepted
#trjitt_verify_axioms rejected_refused

end Trjitt.Backend.X64Lazy
