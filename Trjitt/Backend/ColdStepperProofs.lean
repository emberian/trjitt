import Trjitt.Backend.ColdOp
import Trjitt.Ir.PackedSem

/-! # Decoding the shared cold instruction stream -/

namespace Trjitt.Backend.ColdOp

open Trjitt.Sbpf Trjitt.Ir

structure Fields where
  opc : UInt8
  dst : UInt8
  src : UInt8
  off : Int16
  imm : UInt32

def unpackColdWord (w : UInt64) : Fields :=
  let get (i n : Nat) := w.toBitVec.extractLsb' i n
  ⟨⟨get 0 8⟩, ⟨(get 8 4).setWidth 8⟩, ⟨(get 12 4).setWidth 8⟩,
    Int16.ofUInt16 ⟨get 16 16⟩, ⟨get 32 32⟩⟩

private theorem shift64 (a b : UInt64) :
    (a <<< b).toBitVec = a.toBitVec <<< (b.toNat % 64) := by
  rw [UInt64.toBitVec_shiftLeft]
  change a.toBitVec <<< (b.toBitVec % 64#64).toNat = _
  rw [BitVec.toNat_umod]
  rfl

private theorem shiftNibble (a : UInt8) :
    (a <<< 4).toBitVec = a.toBitVec <<< 4 := by
  rw [UInt8.toBitVec_shiftLeft]
  rfl

private theorem nibble (a : UInt8) (ha : a.toNat < 16) (i : Nat) (hi : 4 ≤ i) :
    a.toBitVec.getLsbD i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) hi))

theorem unpack_packColdWord (opc d s : UInt8) (off : Int16) (imm : UInt32)
    (hd : d.toNat < 16) (hs : s.toNat < 16) :
    unpackColdWord (packColdWord opc d s off imm) = ⟨opc,d,s,off,imm⟩ := by
  have mask : ∀ i, (15 : UInt8).toBitVec.getLsbD i = decide (i < 4) := by
    intro i
    by_cases h : i < 8
    · exact (show ∀ j : Fin 8, (15 : UInt8).toBitVec.getLsbD j.val = decide (j.val < 4)
        from by decide) ⟨i,h⟩
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false (by omega)]
  unfold unpackColdWord packColdWord
  dsimp only
  congr 1
  all_goals
    first
      | apply UInt8.eq_of_toBitVec_eq
      | apply UInt32.eq_of_toBitVec_eq
      | apply (show ∀ {a b : Int16}, a.toUInt16.toBitVec = b.toUInt16.toBitVec → a = b from by rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ h; cases h; rfl)
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [
      UInt64.toBitVec_or, shift64, UInt8.toBitVec_toUInt64,
      UInt16.toBitVec_toUInt64, UInt32.toBitVec_toUInt64, UInt8.toBitVec_or, UInt8.toBitVec_and,
      shiftNibble, show (8 : UInt64).toNat % 64 = 8 by decide,
      show (16 : UInt64).toNat % 64 = 16 by decide, show (32 : UInt64).toNat % 64 = 32 by decide]
    by_cases h : i < 4
    all_goals
      simp (disch := omega) only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, mask,
        BitVec.getLsbD_of_ge, nibble d hd, nibble s hs, decide_eq_true, decide_eq_false,
        Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
        Bool.false_or, Bool.or_false, Nat.zero_add, Nat.add_sub_cancel_left]
  rw [show 12 + i - 8 - 4 = i by omega]

/-- Read an instruction from a canonical cold word. The ALU flags have
already been specialized for the version used by the packed semantics.
A missing LDDW literal and the invalid-call sentinel decode to empty. -/
def decodeFields (f : Fields) (lit : Option UInt64) : IrOpView :=
  let tag := f.opc &&& coldOpcMask
  let reg := (f.opc &&& coldFlagReg) != 0
  let imm := Int32.ofUInt32 f.imm
  let cond := jmpCondOfU8 (if reg then f.imm.toUInt8 else f.src)
  let alu (t : UInt8) : AluOp :=
    match t with
    | 1 => .add | 2 | 3 => .sub | 4 => .mul | 5 | 20 => .div
    | 6 => .or | 7 => .and | 8 => .lsh | 9 => .rsh | 10 => .neg
    | 11 | 21 => .mod | 12 => .xor | 13 => .mov | 14 => .arsh
    | 15 => .sdiv | 16 => .smod | 17 => .hor64 | 18 => .uhmul | _ => .shmul
  if tag == coldOpcEnd then .empty
  else if tag ≤ coldOpcMod64Zext then
    if reg then .alu64Reg (alu tag) f.dst f.src else .alu64Imm (alu tag) f.dst imm
  else if coldOpcAdd32 ≤ tag && tag ≤ coldOpcSmod32 then
    if reg then .alu32Reg (alu (tag - 32)) f.dst f.src else .alu32Imm (alu (tag - 32)) f.dst imm
  else if tag ≥ coldOpcSt1 then
    let w := memWidthOfU8 (tag - coldOpcSt1)
    if reg then .stx w f.dst f.src f.off else .stImm w f.dst f.off imm
  else if tag ≥ coldOpcLdx1 then
    .ldx (memWidthOfU8 (tag - coldOpcLdx1)) f.dst f.src f.off
  else if tag ≥ coldOpcLe16 then .endian (endianOfU8 (tag - coldOpcLe16)) f.dst
  else match tag with
    | 0x31 => match lit with
      | some v => .lddw f.dst v
      | none => .empty
    | 0x17 => .ja f.off
    | 0x18 => if reg then .jcc64Reg cond f.dst f.src f.off else .jcc64Imm cond f.dst f.off imm
    | 0x19 => if reg then .jcc32Reg cond f.dst f.src f.off else .jcc32Imm cond f.dst f.off imm
    | 0x1a => .callImm f.imm
    | 0x1b => .callSyscall f.imm
    | 0x1c => .callReg f.dst
    | 0x1d => .exit
    | 0x1e => .nop 1
    | _ => .empty

def decodeCold (pair : UInt64 × Option UInt64) : IrOpView :=
  decodeFields (unpackColdWord pair.1) pair.2

theorem decode_pack (op d s : UInt8) (off : Int16) (imm : UInt32) (lit : Option UInt64)
    (hd : d.toNat < 16) (hs : s.toNat < 16) :
    decodeCold (packColdWord op d s off imm, lit) = decodeFields ⟨op,d,s,off,imm⟩ lit := by
  simp only [decodeCold,unpack_packColdWord op d s off imm hd hs]

/-- Precisely the register bits kept by the cold word. -/
def FitsNibbles : Insn → Prop
  | .alu64Reg _ d s | .alu32Reg _ d s | .ldx _ d s _ | .stx _ d s _
  | .jcc64Reg _ d s _ | .jcc32Reg _ d s _ => d.toNat < 16 ∧ s.toNat < 16
  | .alu64Imm _ d _ | .alu32Imm _ d _ | .lddw d _ | .endian _ d | .stImm _ d _ _
  | .jcc64Imm _ d _ _ | .jcc32Imm _ d _ _ | .callReg d => d.toNat < 16
  | _ => True

/-- Leave normalization of the two closed computations to the kernel.
    The proof term is just reflexivity on the right hand side. -/
local elab "kernel_rfl" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let some (_, _, rhs) := (← Lean.instantiateMVars (← g.getType)).consumeMData.eq? | throwError "expected equality {← g.getType}"
  g.assign (← Lean.Meta.mkEqRefl rhs)
  return []

set_option maxHeartbeats 2000000 in
theorem decode_encodeColdInsn (ver : Version) (i : Insn) (h : FitsNibbles i)
    {pair : UInt64 × Option UInt64} (he : encodeColdInsn ver i = some pair) :
    decodeCold pair = IrOpView.ofInsn i := by
  cases i <;> simp only [FitsNibbles] at h
  all_goals
    first | cases ‹AluOp› | cases ‹MemWidth› | cases ‹EndianKind› | skip
    all_goals
      simp only [encodeColdInsn, Option.map_some, Option.some.injEq, Option.map_none,
        reduceCtorEq] at he
      all_goals try contradiction
      all_goals subst pair
      all_goals rw [decode_pack _ _ _ _ _ _ (by first | decide | omega) (by first | decide | omega)]
      all_goals cases ver <;> kernel_rfl

#trjitt_verify_axioms decode_encodeColdInsn

/-- Control transfers in a mid-block landing use a single cold word.
    A bad direct target is encoded as the invalid-instruction sentinel. -/
def midView (n : Nat) (empty : Nat → Bool) : Insn → IrOpView
  | .callImm pc => if pc ≥ n || empty pc then .empty else .callImm pc.toUInt32
  | i => IrOpView.ofInsn i

theorem decode_encodeColdMidInsn (v : Version) (n : Nat) (empty : Nat → Bool)
    (i : Insn) (h : FitsNibbles i)
    (supported : (encodeColdInsn v i).isSome = true ∨ i.isBlockTerminator = true) :
    decodeCold (encodeColdMidInsn v n empty i) = midView n empty i := by
  unfold encodeColdMidInsn
  cases he : encodeColdInsn v i with
  | some pair =>
    have d := decode_encodeColdInsn v i h he
    cases i <;> first | exact d | contradiction
  | none =>
    have t := supported.resolve_left (by rw [he]; decide)
    cases i <;> simp only [Insn.isBlockTerminator, Bool.false_eq_true] at t
    all_goals
      simp only [midView, IrOpView.ofInsn, FitsNibbles] at h ⊢
      try cases ‹JmpCond›
      all_goals
        try split
        all_goals rw [decode_pack _ _ _ _ _ _ (by first | decide | omega)
          (by first | decide | omega)]
        all_goals kernel_rfl

abbrev Token := UInt64 × Option UInt64

/-- Semantics of the decoded instruction, including the CU test before
    entering the instruction. The raw landing mode persists to a leader. -/
def stepToken (p : PackedIrProg) (sys : SyscallHandler) (tok : Token)
    (st : PackedIrState) (mid : Bool) : PackedStepOutcome :=
  if st.vm.cu ≤ 0 then .halt .outOfCompute st.vm
  else stepOpView p sys (decodeCold tok) { st with coldMidBlock := mid } mid

theorem stepToken_mid {p : PackedIrProg} (sys : SyscallHandler) {st : PackedIrState}
    (hc : st.coldMidBlock = true) (hl : p.isLeader st.vm.pc = false)
    (hp : st.vm.pc < p.numSlots) (hn : (p.getSlot st.vm.pc == .empty) = false)
    {i : Insn} (hr : decodeAtWithMode p.version p.rawText st.vm.pc p.version.staticSyscalls = .ok i)
    (hf : FitsNibbles i)
    (hs : (encodeColdInsn p.version i).isSome = true ∨ i.isBlockTerminator = true)
    (ht : ∀ pc, i = .callImm pc → pc < 2^32) :
    let empty := fun pc => pc < p.numSlots && p.getSlot pc == .empty
    stepToken p sys (encodeColdMidInsn p.version p.numSlots empty i) st true = stepPackedIr p sys st := by
  intro empty
  have eq : { st with coldMidBlock := true } = st := by rw [← hc]
  unfold stepToken stepPackedIr
  rw [decode_encodeColdMidInsn _ _ _ _ hf hs, eq]
  simp only [Nat.not_le.mpr hp, hc, hl, hn, hr, Bool.not_false, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte]
  cases i <;> try rfl
  rename_i pc
  have fit : pc.toUInt32.toNat = pc := Nat.mod_eq_of_lt (ht pc rfl)
  simp only [midView, empty, IrOpView.ofInsn]
  by_cases hcu : st.vm.cu ≤ 0
  · simp only [hcu, ↓reduceIte]
  simp only [hcu, ↓reduceIte]
  by_cases lt : pc < p.numSlots
  · simp only [lt, decide_true, Bool.true_and, Nat.not_le.mpr lt, decide_false, Bool.false_or]
    cases h : p.getSlot pc == .empty <;>
      simp only [Bool.false_eq_true, ↓reduceIte, stepOpView, fit, h,
        Nat.not_le.mpr lt, decide_false, Bool.false_or]
  · simp only [Nat.le_of_not_lt lt, decide_true, Bool.true_or, ↓reduceIte, stepOpView, fit]

#trjitt_verify_axioms stepToken_mid

/-- Ordinary one-CU instructions in a linear run. LDDW consumes two
    instruction slots but only one dictionary index and one CU. -/
structure Scalar (p : PackedIrProg) (pc : Nat) (stride : Nat) (tok : Token) : Prop where
  inBounds : pc < p.numSlots
  instruction : ∃ i, FitsNibbles i ∧ p.getSlot pc = IrOpView.ofInsn i ∧
    encodeColdInsn p.version i = some tok ∧ stride = i.slots

theorem Scalar.step {p pc stride tok} (h : Scalar p pc stride tok)
    (sys : SyscallHandler) (st : PackedIrState) (hs : st.vm.pc = pc) (hc : st.coldMidBlock = false) :
    stepToken p sys tok st false = stepPackedIr p sys st := by
  obtain ⟨i,hf,hi,he,_⟩ := h.instruction
  simp only [stepToken, stepPackedIr, hs, hc, Nat.not_le.mpr h.inBounds, ↓reduceIte,
    Bool.false_and, Bool.false_eq_true, hi, decode_encodeColdInsn _ _ hf he]

theorem Scalar.progress {p pc stride tok} (h : Scalar p pc stride tok)
    (sys : SyscallHandler) (st : PackedIrState) (hs : st.vm.pc = pc) :
    match stepToken p sys tok st false with
    | .halt .. => True
    | .cont t => t.coldMidBlock = false ∧ t.vm.pc = pc + stride ∧ t.vm.cu = st.vm.cu - 1
    | .contSpan .. | .haltSpan .. => False := by
  obtain ⟨i,hf,hi,he,rfl⟩ := h.instruction
  by_cases hz : st.vm.cu ≤ 0
  · simp [stepToken, hz]
  simp only [stepToken, hz, ↓reduceIte, decode_encodeColdInsn _ _ hf he]
  cases i <;> try contradiction
  all_goals
    simp only [IrOpView.ofInsn, stepOpView, PackedIrState.setReg, VmState.setReg, hs,
      IrOpView.slotSpan, Insn.slots, Bool.false_and]
    all_goals
      first
      | exact ⟨trivial,trivial,trivial⟩
      | split
    all_goals
      first
      | trivial
      | (rename_i heq; split at heq <;> cases heq <;> simp_all only [and_self])




/-- Instruction-token semantics of the OOC loop. The sentinel terminates
    with the current state. Control transfers and spans are excluded by
    the linear encoding invariant below. -/
def replay (p : PackedIrProg) (sys : SyscallHandler) : List Token → PackedIrState → StepOutcome
  | [], st => .halt .outOfCompute st.vm
  | tok :: rest, st =>
    match stepToken p sys tok st false with
    | .cont t => replay p sys rest t
    | .halt code vm => .halt code vm
    | _ => .halt .invalidCallTarget st.vm

inductive Linear (p : PackedIrProg) : Nat → List Token → Prop where
  | stop (pc) : Linear p pc []
  | next {pc stride tok rest} :
    Scalar p pc stride tok → Linear p (pc + stride) rest → Linear p pc (tok :: rest)

theorem Linear.replay_eq {p pc toks} (path : Linear p pc toks) (sys : SyscallHandler)
    (st : PackedIrState) (hs : st.vm.pc = pc) (hc : st.coldMidBlock = false)
    (cu : st.vm.cu.toInt ≤ toks.length) (fuel : Nat) (enough : toks.length ≤ fuel) :
    replay p sys toks st = packedSemantics.runState p sys fuel st := by
  induction path generalizing st fuel with
  | stop pc =>
    rw [replay]
    cases fuel with
    | zero => rw [PackedSemantics.runState]
    | succ n => exact (runState_cu_le_zero p sys st (by simpa [Int64.le_iff_toInt_le] using cu) n).symm
  | @next pc stride tok rest hd _ ih =>
    simp only [List.length_cons] at cu enough
    cases fuel with
    | zero => omega
    | succ n =>
      rw [replay, PackedSemantics.runState, show packedSemantics.step p sys st =
        stepToken p sys tok st false from (hd.step sys st hs hc).symm]
      have progress := hd.progress sys st hs
      cases hstep : stepToken p sys tok st false <;> rw [hstep] at progress
      · obtain ⟨hc',hp',hcum⟩ := progress
        have pos : ¬st.vm.cu ≤ 0 := by
          intro le
          simp only [stepToken, le, ↓reduceIte, reduceCtorEq] at hstep
        apply ih _ hp' hc' _ n (by omega)
        rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at pos
        have h1 : (1 : Int64) ≤ st.vm.cu := Int64.le_iff_toInt_le.mpr (by
          change (1 : Int) ≤ st.vm.cu.toInt
          omega)
        rw [hcum, Int64.toInt_sub_of_le _ _ (by decide) h1, show (1 : Int64).toInt = 1 by decide]
        omega
      all_goals first | rfl | contradiction

#trjitt_verify_axioms shift64
#trjitt_verify_axioms shiftNibble
#trjitt_verify_axioms nibble
#trjitt_verify_axioms unpack_packColdWord
#trjitt_verify_axioms decode_pack
#trjitt_verify_axioms decode_encodeColdMidInsn
#trjitt_verify_axioms Scalar.step
#trjitt_verify_axioms Scalar.progress
#trjitt_verify_axioms Linear.replay_eq

/-- A source interval containing scalar instructions and optional LDDW
    continuation slots. The final instruction may be a control transfer. -/
def ScalarRange (p : PackedIrProg) (first last : Nat) : Prop :=
  ∀ pc, first ≤ pc → pc < last → p.getSlot pc = .empty ∨
    ∃ i, FitsNibbles i ∧ p.getSlot pc = IrOpView.ofInsn i

theorem scalar_of_decode {p : PackedIrProg} {first last pc stride : Nat} {tok : Token}
    (h : ScalarRange p first last) (lo : first ≤ pc) (hi : pc < last)
    (dec : decodeColdIrSlot p pc false = .ok (stride, some tok)) :
    Scalar p pc stride tok := by
  unfold decodeColdIrSlot at dec
  split at dec
  · contradiction
  rename_i inside
  have hp : pc < p.numSlots := by omega
  rcases h pc lo hi with empty | ⟨i, hf, hs⟩
  · rw [empty] at dec; contradiction
  refine ⟨hp, i, hf, hs, ?_⟩
  rw [hs] at dec
  cases i <;> simp only [IrOpView.ofInsn, Except.ok.injEq, Prod.mk.injEq,
    IrOpView.slotStride, Insn.slots, reduceCtorEq] at dec ⊢
  all_goals first | exact False.elim dec.2 | exact ⟨dec.2, dec.1.symm⟩

/-- Exact dictionary and reference stream transitions of an accepted run.
    A single reference is emitted for a word with an optional literal. -/
inductive Issued : ColdPool → List Token → ColdPool → Prop where
  | stop (p) : Issued p [] (p.pushRef 0)
  | next {p q toks w lit} :
    Issued ((p.intern w lit).1.pushRef (p.intern w lit).2) toks q →
    Issued p ((w,lit) :: toks) q

theorem issued_of_success {p : PackedIrProg} {first last cost : Nat}
    (positive : 0 < cost) (plain : ScalarRange p first last) (n : Nat)
    (pool : ColdPool) (pc count : Nat) (lo : first ≤ pc)
    (ok : (ColdPool.appendRun.go p last cost pool pc count n).2 = true) :
    ∃ toks, Linear p pc toks ∧ count + toks.length + 1 = cost ∧
      Issued pool toks (ColdPool.appendRun.go p last cost pool pc count n).1 := by
  induction n generalizing pool pc count with
  | zero => contradiction
  | succ n ih =>
    rw [ColdPool.appendRun.go] at ok ⊢
    split
    · rename_i past
      simp [past, Nat.ne_of_gt positive] at ok
    · rename_i inside
      have hi : pc < last := by omega
      simp only [inside, ↓reduceIte] at ok
      cases h : decodeColdIrSlot p pc false with
      | error => simp [inline,h] at ok
      | ok a =>
        rcases a with ⟨stride, pair⟩
        simp only [inline,h] at ok ⊢
        split
        · rename_i final
          simp only [final, ↓reduceIte] at ok
          split
          · rename_i debit
            simp only [Bool.and_eq_true, beq_iff_eq] at debit
            have he := debit.1
            exact ⟨[], .stop pc, he, .stop pool⟩
          · rename_i bad
            simp [bad] at ok
        · rename_i more
          simp only [more] at ok
          cases pair with
          | none => contradiction
          | some tok =>
            obtain ⟨w,lit⟩ := tok
            obtain ⟨rest, path, len, writes⟩ :=
              ih ((pool.intern w lit).1.pushRef (pool.intern w lit).2) (pc + stride)
                (count+1) (by omega) ok
            exact ⟨(w,lit) :: rest, .next (scalar_of_decode plain lo hi h) path,
              by simp only [List.length_cons]; omega, .next writes⟩

/-- An accepted scalar OOC run emits exactly cost - 1 references and a
    sentinel. The omitted last instruction is never needed with a short
    CU budget, even if execution faults earlier. -/
theorem appendRun_replay {p : PackedIrProg} {first last cost : Nat} (pool : ColdPool)
    (positive : 0 < cost) (plain : ScalarRange p first last)
    (ok : (pool.appendRun p first last cost).2 = true) :
    ∃ toks, Issued pool toks (pool.appendRun p first last cost).1 ∧ toks.length + 1 = cost ∧
      ∀ (sys : SyscallHandler) (st : PackedIrState), st.vm.pc = first → st.coldMidBlock = false → st.vm.cu.toInt < (cost : Int) →
        ∀ fuel, cost ≤ fuel + 1 →
          replay p sys toks st = packedSemantics.runState p sys fuel st := by
  obtain ⟨toks,hp,hlen,hw⟩ := issued_of_success positive plain (last - first + 1)
    pool first 0 (Nat.le_refl _) ok
  refine ⟨toks, hw, by omega, ?_⟩
  intro sys st hs hc hcu fuel hf
  exact hp.replay_eq sys st hs hc (by omega) fuel (by omega)

#trjitt_verify_axioms scalar_of_decode
#trjitt_verify_axioms issued_of_success
#trjitt_verify_axioms appendRun_replay

end Trjitt.Backend.ColdOp
