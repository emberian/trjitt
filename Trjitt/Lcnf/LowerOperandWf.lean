import Trjitt.Ir.MacroTails
import Trjitt.Lcnf.LowerToSbpf
import Trjitt.Ir.FrameBoundsPasses
import Trjitt.Ir.TargetIrWf
import Trjitt.Ir.OpHeadsPasses

/-!
# Compiled LCNF programs are what the backends assume (`Trjitt.Lcnf.LowerOperandWf`)

`compileLcnfToSbpf` builds a `VerifiedProgram` directly, without the bytecode verifier. Its
output still has the shape the verifier would accept: registers in range, decodable operations,
every jump to an instruction of the program, and no internal call. `compileLcnfToSbpf_ir_props`
concludes `TargetIrWf` for the lifted program.

The proofs carry a set `S` of slots where control may land, all inside the program. The program
itself takes for `S` the slots where its instructions start.
-/

namespace Trjitt.Lcnf

open Trjitt.Sbpf Trjitt.Ir

/-! ## 1. Code whose instructions are admissible where they stand -/

/-- `i` is admissible at slot `pc` of an `n`-slot v3 program, is not an internal call, and jumps
    only to slots in `S`. -/
structure InsnOk (S : Nat → Prop) (n pc : Nat) (i : Insn) : Prop where
  operands : (IrOpView.ofInsn i).operandOk .v3 n pc = true
  noCall   : (∀ tgt, i ≠ .callImm tgt) ∧ ∀ r, i ≠ .callReg r
  lands    : ∀ t, branchTarget pc i = some t → S t

/-- Every instruction of `code`, laid out from slot `pc`, is admissible. -/
def CodeOk (S : Nat → Prop) (n : Nat) : Nat → List Insn → Prop
  | _, [] => True
  | pc, i :: is => InsnOk S n pc i ∧ CodeOk S n (pc + i.slots) is

theorem CodeOk.append {S : Nat → Prop} {n : Nat} : ∀ {a b : List Insn} {pc : Nat},
    CodeOk S n pc a → CodeOk S n (pc + slotsLen a) b → CodeOk S n pc (a ++ b)
  | [], _, _, _, hb => by simpa using hb
  | i :: is, b, pc, ha, hb =>
    ⟨ha.1, CodeOk.append ha.2 (by rw [slotsLen_cons, ← Nat.add_assoc] at hb; exact hb)⟩

/-- Every instruction of `code`, laid out from slot `pc`, starts at a slot in `S`. -/
def StartsIn (S : Nat → Prop) : Nat → List Insn → Prop
  | _, [] => True
  | pc, i :: is => S pc ∧ StartsIn S (pc + i.slots) is

theorem StartsIn.split {S : Nat → Prop} : ∀ {a b : List Insn} {pc : Nat},
    StartsIn S pc (a ++ b) → StartsIn S pc a ∧ StartsIn S (pc + slotsLen a) b
  | [], _, _, h => ⟨trivial, h⟩
  | i :: is, b, pc, h => by
    obtain ⟨h1, h2⟩ := StartsIn.split h.2
    rw [slotsLen_cons, ← Nat.add_assoc]
    exact ⟨⟨h.1, h1⟩, h2⟩

/-- An instruction admissible wherever it fits. -/
def Plain (i : Insn) : Prop := ∀ S n pc, pc + i.slots ≤ n → InsnOk S n pc i

theorem CodeOk.of_plain {S : Nat → Prop} {n : Nat} : ∀ {l : List Insn} {pc : Nat},
    (∀ i ∈ l, Plain i) → pc + slotsLen l ≤ n → CodeOk S n pc l
  | [], _, _, _ => trivial
  | i :: is, pc, h, hle => by
    rw [slotsLen_cons] at hle
    exact ⟨h i (List.mem_cons_self ..) S n pc (by omega),
      CodeOk.of_plain (fun j hj => h j (List.mem_cons_of_mem _ hj)) (by omega)⟩

theorem plain_append {a b : List Insn} (ha : ∀ i ∈ a, Plain i) (hb : ∀ i ∈ b, Plain i) :
    ∀ i ∈ a ++ b, Plain i := fun i hi =>
  (List.mem_append.mp hi).elim (ha i) (hb i)

theorem plain_singleton {x : Insn} (hx : Plain x) : ∀ i ∈ [x], Plain i := fun i hi => by
  rw [List.mem_singleton.mp hi]; exact hx

/-- The slot array of admissible code holds admissible instructions. -/
theorem flattenInsns_head (i : Insn) (is : List Insn) : (flattenInsns (i :: is))[0]! = some i := by
  have hsz : 0 < (insnSlotsArr i).size := by cases i <;> exact Nat.succ_pos _
  simp only [flattenInsns]
  rw [getElem!_pos _ 0 (by rw [Array.size_append]; omega), Array.getElem_append_left hsz]
  cases i <;> rfl

theorem flattenInsns_tail (i : Insn) (is : List Insn) (k : Nat) :
    (flattenInsns (i :: is))[i.slots + k]! = (flattenInsns is)[k]! := by
  have hsz : (insnSlotsArr i).size = i.slots := insnSlotsArr_size i
  simp only [flattenInsns]
  by_cases hk : k < (flattenInsns is).size
  · rw [getElem!_pos _ (i.slots + k) (by rw [Array.size_append]; omega), Array.getElem_append_right (by omega),
      getElem!_pos _ k hk]
    simp only [hsz, Nat.add_sub_cancel_left]
  · rw [getElem!_neg _ (i.slots + k) (by rw [Array.size_append]; omega), getElem!_neg _ k hk]

/-- An occupied slot of flattened code holds the first instruction or belongs to the rest. -/
theorem flattenInsns_cases {x : Insn} {xs : List Insn} {k : Nat} {i : Insn}
    (h : (flattenInsns (x :: xs))[k]! = some i) :
    (k = 0 ∧ i = x) ∨ ∃ m, k = x.slots + m ∧ (flattenInsns xs)[m]! = some i := by
  by_cases hlt : k < x.slots
  · left
    have hsz : (insnSlotsArr x).size = x.slots := insnSlotsArr_size x
    simp only [flattenInsns] at h
    rw [getElem!_pos _ k (by rw [Array.size_append]; omega), Array.getElem_append_left (by omega)] at h
    rw [← hsz] at hlt
    cases x <;> simp only [insnSlotsArr] at h hlt <;>
      (simp only [List.size_toArray, List.length_cons, List.length_nil] at hlt
       rcases k with _ | _ | k <;> first | omega | simp_all)
  · obtain ⟨m, rfl⟩ : ∃ m, k = x.slots + m := ⟨k - x.slots, by omega⟩
    exact .inr ⟨m, rfl, by rwa [flattenInsns_tail] at h⟩

theorem CodeOk.at {S : Nat → Prop} {n : Nat} : ∀ {code : List Insn} {pc0 : Nat}, CodeOk S n pc0 code →
    ∀ (k : Nat) (i : Insn), (flattenInsns code)[k]! = some i → InsnOk S n (pc0 + k) i
  | [], _, _, k, i, h => by simp [flattenInsns] at h
  | x :: xs, pc0, hc, k, i, h => by
    rcases flattenInsns_cases h with ⟨rfl, rfl⟩ | ⟨m, rfl, hm⟩
    · exact hc.1
    · rw [← Nat.add_assoc]; exact CodeOk.at hc.2 m i hm

/-- Instructions start at the occupied slots. -/
theorem StartsIn.of_flatten {S : Nat → Prop} : ∀ {code : List Insn} {pc : Nat},
    (∀ k, ((flattenInsns code)[k]!).isSome = true → S (pc + k)) → StartsIn S pc code
  | [], _, _ => trivial
  | i :: is, pc, h =>
    ⟨h 0 (by rw [flattenInsns_head]; rfl), StartsIn.of_flatten fun k hk => by
      rw [Nat.add_assoc]; exact h _ (by rw [flattenInsns_tail]; exact hk)⟩

open Trjitt.Backend.Reach in
/-- A program that holds `code` from slot `a` on leads from there to every occupied slot. -/
theorem strides_of_flatten {ir : PackedIrProg} : ∀ {code : List Insn} {a : Nat},
    (∀ k i, (flattenInsns code)[k]! = some i → (ir.getSlot (a + k)).slotStride = i.slots) →
    ∀ k, ((flattenInsns code)[k]!).isSome = true → Strides ir a (a + k)
  | [], _, _, k, h => by rw [getElem!_neg _ k (Nat.not_lt_zero k)] at h; cases h
  | x :: xs, a, hs, k, h => by
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
    rcases flattenInsns_cases hi with ⟨rfl, -⟩ | ⟨m, rfl, hm⟩
    · exact .refl _
    · refine .step ?_
      have h0 : (ir.getSlot a).slotStride = x.slots := hs 0 x (flattenInsns_head x xs)
      rw [h0, ← Nat.add_assoc]
      exact strides_of_flatten (fun k i h => by
        rw [Nat.add_assoc]; exact hs _ i (by rw [flattenInsns_tail]; exact h)) m (by rw [hm]; rfl)

/-! ## 2. Straight-line emitters -/

private theorem plain_mov {d s : Reg} (hd : d.toNat < 10) (hs : s.toNat < 11) :
    Plain (.alu64Reg .mov d s) := fun _ _ _ _ => by
  refine ⟨?_, ⟨nofun, nofun⟩, nofun⟩
  simp only [IrOpView.ofInsn, IrOpView.operandOk, wregOk, rregOk, alu64RegOpOk, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨⟨hd, hs⟩, trivial⟩

private theorem plain_imm {op : AluOp} {d : Reg} (v : Int32) (hd : d.toNat < 10) :
    Plain (.alu64Imm op d v) := fun _ _ _ _ => by
  refine ⟨?_, ⟨nofun, nofun⟩, nofun⟩
  simp only [IrOpView.ofInsn, IrOpView.operandOk, wregOk, Bool.or_eq_true, decide_eq_true_eq]
  exact .inl hd

private theorem plain_lddw {d : Reg} (v : UInt64) (hd : d.toNat < 10) : Plain (.lddw d v) :=
  fun _ _ _ hle => by
    refine ⟨?_, ⟨nofun, nofun⟩, nofun⟩
    simp only [IrOpView.ofInsn, IrOpView.operandOk, wregOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hd, hle⟩

private theorem plain_ldx {w : MemWidth} {d r : Reg} {off : Int16} (hd : d.toNat < 10)
    (hr : r.toNat < 11) : Plain (.ldx w d r off) := fun _ _ _ _ => by
  refine ⟨?_, ⟨nofun, nofun⟩, nofun⟩
  simp only [IrOpView.ofInsn, IrOpView.operandOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hd, hr⟩

private theorem plain_stx {w : MemWidth} {a r : Reg} {off : Int16} (ha : a.toNat < 11)
    (hr : r.toNat < 11) : Plain (.stx w a r off) := fun _ _ _ _ => by
  refine ⟨?_, ⟨nofun, nofun⟩, nofun⟩
  simp only [IrOpView.ofInsn, IrOpView.operandOk, rregOk, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨ha, hr⟩

private theorem plain_stImm {w : MemWidth} {a : Reg} {off : Int16} {i : Int32} (ha : a.toNat < 11) :
    Plain (.stImm w a off i) := fun _ _ _ _ => by
  refine ⟨?_, ⟨nofun, nofun⟩, nofun⟩
  simp only [IrOpView.ofInsn, IrOpView.operandOk, rregOk, decide_eq_true_eq]
  exact ha

theorem plain_exit : Plain .exit := fun _ _ _ _ => ⟨rfl, ⟨nofun, nofun⟩, nofun⟩

private theorem plain_nil : ∀ i ∈ ([] : List Insn), Plain i := fun _ hi => by cases hi

private theorem reg_ok {l : Nat} (h : l < 10) : (locReg l).toNat < 10 := by rw [locReg_toNat h]; exact h

theorem emitLoadU64_plain {dst : Reg} (v : UInt64) (hd : dst.toNat < 10) :
    ∀ i ∈ emitLoadU64 dst v, Plain i := by
  unfold emitLoadU64
  dsimp only
  split
  · exact plain_singleton (plain_imm _ hd)
  · exact plain_singleton (plain_lddw _ hd)

private theorem loadLoc_plain {d : Reg} (l : Nat) (hd : d.toNat < 10) : ∀ i ∈ loadLoc d l, Plain i := by
  unfold loadLoc
  split
  · rename_i h
    split
    · exact plain_nil
    · exact plain_singleton (plain_mov hd (Nat.lt_succ_of_lt (reg_ok h)))
  · exact plain_singleton (plain_ldx hd (by decide))

private theorem frameStore_plain (l : Nat) {r : Reg} (hr : r.toNat < 10) : Plain (frameStore l r) :=
  plain_stx (by decide) (Nat.lt_succ_of_lt hr)

private theorem writeBack_plain (l : Nat) : ∀ i ∈ writeBack l, Plain i := by
  unfold writeBack
  split
  · exact plain_nil
  · exact plain_singleton (frameStore_plain l (by decide))

private theorem emitConst_plain (l : Nat) (v : UInt64) : ∀ i ∈ emitConst l v, Plain i := by
  unfold emitConst
  split
  · rename_i h; exact emitLoadU64_plain v (reg_ok h)
  · split
    · exact plain_singleton (plain_stImm (by decide))
    · exact plain_append (a := [_]) (plain_singleton (plain_lddw _ (by decide)))
        (plain_singleton (frameStore_plain l (by decide)))

private theorem moveInsns_plain (d s : Nat) : ∀ i ∈ moveInsns (.mov d s), Plain i := by
  unfold moveInsns
  dsimp only
  split
  · rename_i h; exact loadLoc_plain s (reg_ok h)
  · split
    · rename_i h; exact plain_singleton (frameStore_plain d (reg_ok h))
    · exact plain_append (a := [_]) (plain_singleton (plain_ldx (by decide) (by decide)))
        (plain_singleton (frameStore_plain d (by decide)))

theorem emitArgMoves_plain {regMap : RegMap} {dsts : List Nat} {args : List LcnfArg}
    {insns : List Insn} (h : emitArgMoves regMap dsts args = .ok insns) : ∀ i ∈ insns, Plain i := by
  unfold emitArgMoves at h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; rotate_left; · cases h
  injection h with h; subst h
  refine plain_append (fun i hi => ?_) (fun i hi => ?_)
  · obtain ⟨⟨d, s⟩, _, hi⟩ := List.mem_flatMap.mp hi
    exact moveInsns_plain d s i hi
  · obtain ⟨c, _, hi⟩ := List.mem_flatMap.mp hi
    exact emitConst_plain _ _ i hi

theorem emitLoadArg_plain {dst : Reg} {regMap : RegMap} {a : LcnfArg} {insns : List Insn}
    (hd : dst.toNat < 10) (h : emitLoadArg dst regMap a = .ok insns) :
    ∀ i ∈ insns, Plain i := by
  cases a with
  | erased => cases h
  | litU64 v => injection h with h; subst h; exact emitLoadU64_plain v hd
  | var id =>
    unfold emitLoadArg at h
    dsimp only at h
    cases hlu : regMapLookup regMap id with
    | none => rw [hlu] at h; cases h
    | some l => rw [hlu] at h; injection h with h; subst h; exact loadLoc_plain l hd

theorem argReg_plain {scratch : Reg} {regMap : RegMap} {a : LcnfArg} {pre : List Insn} {r : Reg}
    (hs : scratch.toNat < 10) (h : argReg scratch regMap a = .ok (pre, r)) :
    (∀ i ∈ pre, Plain i) ∧ r.toNat < 10 := by
  cases a with
  | erased => cases h
  | litU64 v => injection h with h; cases h; exact ⟨emitLoadU64_plain v hs, hs⟩
  | var id =>
    unfold argReg at h
    dsimp only at h
    cases hlu : regMapLookup regMap id with
    | none => rw [hlu] at h; cases h
    | some l =>
      rw [hlu] at h
      injection h with h
      split at h
      · rename_i hl; cases h; exact ⟨plain_nil, reg_ok hl⟩
      · cases h; exact ⟨plain_singleton (plain_ldx hs (by decide)), hs⟩

theorem aluInsn_plain {op : LcnfPrimOp} {w : AluWidth} {aop : AluOp} {d s : Reg}
    (hop : primOpAlu? op = some (w, aop)) (hd : d.toNat < 10) (hs : s.toNat < 10) :
    Plain (w.insn aop d s) := by
  intro S n pc _
  have hd' : wregOk d = true := by simp only [wregOk, decide_eq_true_eq]; exact hd
  have hs' : rregOk s = true := by simp only [rregOk, decide_eq_true_eq]; omega
  cases op <;> simp only [primOpAlu?, primOpToAlu64?, primOpToAlu32?, Option.map_some,
    Option.map_none, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hop <;>
    (obtain ⟨rfl, rfl⟩ := hop
     refine ⟨?_, ⟨nofun, nofun⟩, nofun⟩
     simp only [AluWidth.insn, IrOpView.ofInsn, IrOpView.operandOk, hd', hs', alu64RegOpOk,
       alu32OpOk, Bool.and_self])

private theorem immInsn_plain {op : LcnfPrimOp} {v : UInt64} {w : AluWidth} {aop : AluOp} {i : Int32}
    {d : Reg} (hop : aluImm? op v = some (w, aop, i)) (hd : d.toNat < 10) :
    Plain (w.immInsn aop d i) := by
  cases w with
  | w64 => exact plain_imm i hd
  | w32 =>
    intro S n pc _
    have hd' : wregOk d = true := by simp only [wregOk, decide_eq_true_eq]; exact hd
    refine ⟨?_, ⟨nofun, nofun⟩, nofun⟩
    simp only [AluWidth.immInsn, IrOpView.ofInsn, IrOpView.operandOk, hd', Bool.true_and]
    unfold aluImm? at hop
    dsimp only at hop
    cases op <;> simp only [reduceCtorEq] at hop <;> split at hop <;>
      simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at hop <;>
      (obtain ⟨rfl, _⟩ := hop; rfl)

theorem emitAluOp_plain {regMap : RegMap} {dst : Reg} {op : LcnfPrimOp} {w : AluWidth}
    {aop : AluOp} {lhs rhs : LcnfArg} {insns : List Insn}
    (hop : primOpAlu? op = some (w, aop)) (hd : dst.toNat < 10)
    (h : emitAluOp regMap dst w aop lhs rhs = .ok insns) : ∀ i ∈ insns, Plain i := by
  simp only [emitAluOp, bind, Except.bind] at h
  cases hR : argReg 9 regMap rhs with
  | error _ => simp [hR] at h
  | ok p =>
    obtain ⟨rPre, rS⟩ := p
    obtain ⟨hpre, hrS⟩ := argReg_plain (by decide) hR
    simp only [hR] at h
    split at h
    · cases hL : emitLoadArg dst regMap lhs with
      | error _ => simp [hL] at h
      | ok li =>
        simp only [hL, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact plain_append (plain_append hpre (emitLoadArg_plain hd hL))
          (plain_singleton (aluInsn_plain hop hd hrS))
    · split at h
      · cases hL : argReg 8 regMap lhs with
        | error _ => simp [hL] at h
        | ok q =>
          obtain ⟨hl, hrL⟩ := argReg_plain (by decide) hL
          simp only [hL, pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact plain_append hl (plain_singleton (aluInsn_plain hop hd hrL))
      · cases hL : emitLoadArg 8 regMap lhs with
        | error _ => simp [hL] at h
        | ok li =>
          simp only [hL, pure, Except.pure, Except.ok.injEq] at h
          subst h
          refine plain_append (emitLoadArg_plain (by decide) hL) ?_
          intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact aluInsn_plain hop (by decide) hd
          · exact plain_mov hd (by decide)

/-! ## 3. Compares and jumps -/

/-- The right operand of a compare is an immediate or one of `r0..r9`. -/
def SrcOk : CmpSrc → Prop
  | .reg r => r.toNat < 10
  | .imm _ => True

theorem emitCmpOperands_plain {regMap : RegMap} {lhs rhs : LcnfArg} {pre : List Insn} {rL : Reg}
    {src : CmpSrc} (h : emitCmpOperands regMap lhs rhs = .ok (pre, rL, src)) :
    (∀ i ∈ pre, Plain i) ∧ rL.toNat < 10 ∧ SrcOk src := by
  simp only [emitCmpOperands, bind, Except.bind] at h
  cases hL : argReg 8 regMap lhs with
  | error _ => simp [hL] at h
  | ok p =>
    obtain ⟨hl, hrL⟩ := argReg_plain (by decide) hL
    simp only [hL] at h
    cases hI : argImm? rhs with
    | some i =>
      simp only [hI, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hl, hrL, trivial⟩
    | none =>
      simp only [hI] at h
      cases hR : argReg 9 regMap rhs with
      | error _ => simp [hR] at h
      | ok q =>
        obtain ⟨hr, hrR⟩ := argReg_plain (by decide) hR
        simp only [hR, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨plain_append hl hr, hrL, hrR⟩

theorem emitCond_plain {regMap : RegMap} {cond cond' : JmpCond} {lhs rhs : LcnfArg}
    {pre : List Insn} {rL : Reg} {src : CmpSrc}
    (h : emitCond regMap cond lhs rhs = .ok (pre, cond', rL, src)) :
    (∀ i ∈ pre, Plain i) ∧ rL.toNat < 10 ∧ SrcOk src := by
  simp only [emitCond, bind, Except.bind] at h
  split at h
  · cases hc : emitCmpOperands regMap rhs lhs with
    | error _ => simp [hc] at h
    | ok t =>
      simp only [hc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl, rfl⟩ := h
      exact emitCmpOperands_plain hc
  · cases hc : emitCmpOperands regMap lhs rhs with
    | error _ => simp [hc] at h
    | ok t =>
      simp only [hc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl, rfl⟩ := h
      exact emitCmpOperands_plain hc

theorem jccInsn_ok {S : Nat → Prop} {n pc : Nat} {cond : JmpCond} {rL : Reg} {off : Int16} {src : CmpSrc}
    (hS : ∀ q, S q → q < n) (hL : rL.toNat < 10) (hs : SrcOk src) (ht : S (jumpTargetPc pc off)) :
    InsnOk S n pc (jccInsn cond rL off src) := by
  have hlt := hS _ ht
  cases src with
  | reg r =>
    refine ⟨?_, ⟨nofun, nofun⟩, fun t h => by injection h with h; exact h ▸ ht⟩
    simp only [jccInsn, IrOpView.ofInsn, IrOpView.operandOk, rregOk, jumpOk, Bool.and_eq_true,
      decide_eq_true_eq]
    have hs' : r.toNat < 10 := hs
    exact ⟨⟨by omega, by omega⟩, hlt⟩
  | imm i =>
    refine ⟨?_, ⟨nofun, nofun⟩, fun t h => by injection h with h; exact h ▸ ht⟩
    simp only [jccInsn, IrOpView.ofInsn, IrOpView.operandOk, rregOk, jumpOk, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨by omega, hlt⟩

theorem ja_ok {S : Nat → Prop} {n pc : Nat} {off : Int16} (hS : ∀ q, S q → q < n)
    (ht : S (jumpTargetPc pc off)) : InsnOk S n pc (.ja off) := by
  refine ⟨?_, ⟨nofun, nofun⟩, fun t h => by injection h with h; exact h ▸ ht⟩
  simp only [IrOpView.ofInsn, IrOpView.operandOk, jumpOk, decide_eq_true_eq]
  exact hS _ ht

private theorem S_eq {S : Nat → Prop} {a b : Nat} (h : S a) (e : a = b) : S b := e ▸ h

theorem jccInsn_slots (cond : JmpCond) (rL : Reg) (off : Int16) (src : CmpSrc) :
    (jccInsn cond rL off src).slots = 1 := by cases src <;> rfl

theorem jumpTargetPc_two (pc : Nat) : jumpTargetPc pc (2 : Int16) = pc + 3 :=
  jumpTargetPc_fwd_of_checked (skip := 2) (by rfl)

/-- A compare used as a value jumps to the slot after itself, so control may land there. -/
theorem emitPrimOp_ok {regMap : RegMap} {dst : Reg} {op : LcnfPrimOp} {lhs rhs : LcnfArg}
    {insns : List Insn} {S : Nat → Prop} {n pc : Nat} (hS : ∀ q, S q → q < n) (hd : dst.toNat < 10)
    (h : emitPrimOp regMap dst op lhs rhs = .ok insns)
    (hw : StartsIn S pc insns) (hend : S (pc + slotsLen insns)) : CodeOk S n pc insns := by
  have hlt := hS _ hend
  unfold emitPrimOp at h
  split at h
  · rename_i w aop i himm
    dsimp only [bind, Except.bind, pure, Except.pure] at h
    cases hl : emitLoadArg dst regMap lhs with
    | error _ => rw [hl] at h; cases h
    | ok li =>
      rw [hl] at h; injection h with h; subst h
      have himm' : ∃ v, aluImm? op v = some (w, aop, i) := by
        cases rhs with
        | litU64 v => exact ⟨v, himm⟩
        | var _ => cases himm
        | erased => cases himm
      obtain ⟨v, himm'⟩ := himm'
      exact .of_plain (plain_append (emitLoadArg_plain hd hl)
        (plain_singleton (immInsn_plain himm' hd))) (by omega)
  cases halu : primOpAlu? op with
  | some p =>
    simp only [halu] at h
    exact .of_plain (emitAluOp_plain (w := p.1) (aop := p.2) halu hd h) (by omega)
  | none =>
    simp only [halu] at h
    cases hcmp : primOpToCmp? op with
    | none => simp [hcmp, throw, throwThe, MonadExceptOf.throw] at h
    | some cond =>
      simp only [hcmp, bind, Except.bind] at h
      cases hc : emitCmpOperands regMap lhs rhs with
      | error _ => simp [hc] at h
      | ok t =>
        obtain ⟨pre, rL, src⟩ := t
        obtain ⟨hpre, hrL, hsrc⟩ := emitCmpOperands_plain hc
        simp only [hc, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨-, -, -, h3, -⟩ := hw.split.2
        simp only [slotsLen_append, slotsLen_cons, slotsLen_nil, jccInsn_slots] at hlt hend h3
        simp only [Insn.slots] at hlt hend h3
        refine .append (.of_plain hpre (by omega)) ⟨jccInsn_ok hS hrL hsrc ?_, ?_, ?_, ?_, trivial⟩
        · rw [jumpTargetPc_two]; exact S_eq h3 (by omega)
        · rw [jccInsn_slots]
          exact (plain_imm 0 hd) _ _ _ (by simp only [Insn.slots]; omega)
        · refine ja_ok hS ?_
          rw [jumpTargetPc_one, jccInsn_slots]
          exact S_eq hend (by simp only [Insn.slots]; omega)
        · rw [jccInsn_slots]
          exact (plain_imm 1 hd) _ _ _ (by simp only [Insn.slots]; omega)

theorem emitManyRhs_ok {regMap : RegMap} {dst : Reg} {rhs : LcnfLetRhs} {insns : List Insn}
    {S : Nat → Prop} {n pc : Nat} (hS : ∀ q, S q → q < n) (hd : dst.toNat < 10)
    (h : emitManyRhs regMap dst rhs = .ok insns) (hw : StartsIn S pc insns)
    (hend : S (pc + slotsLen insns)) : CodeOk S n pc insns := by
  have hlt := hS _ hend
  cases rhs with
  | erasedProof => cases h
  | arg a => exact .of_plain (emitLoadArg_plain hd h) (by omega)
  | endian k a =>
    unfold emitManyRhs at h
    dsimp only [bind, Except.bind, pure, Except.pure] at h
    cases ha : emitLoadArg dst regMap a with
    | error _ => rw [ha] at h; cases h
    | ok ai =>
      rw [ha] at h; dsimp only at h
      injection h with h; subst h
      refine .of_plain (plain_append (emitLoadArg_plain hd ha) (plain_singleton ?_)) (by omega)
      intro S n pc _
      refine ⟨?_, ⟨nofun, nofun⟩, nofun⟩
      simp only [IrOpView.ofInsn, IrOpView.operandOk, wregOk, decide_eq_true_eq]
      exact hd
  | primOp op lhs rhs => exact emitPrimOp_ok hS hd h hw hend

/-- The code of a binding. Its last instruction may jump to its end. -/
theorem placeLet_ok {pl : AllocPlan} {jpMap : JpMap} {regMap : RegMap} {used : List Nat} {x l : Nat}
    {rhs : LcnfLetRhs} {insns : List Insn} {S : Nat → Prop} {n pc : Nat} (hS : ∀ q, S q → q < n)
    (h : placeLet pl jpMap regMap used x rhs = .ok (l, insns)) (hw : StartsIn S pc insns)
    (hend : S (pc + slotsLen insns)) : CodeOk S n pc insns := by
  have hlt := hS _ hend
  unfold placeLet at h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · split at h
    · cases h
    · cases h; trivial
  · split at h
    · cases h
    · split at h
      · cases h; exact .of_plain (emitConst_plain _ _) (by omega)
      · split at h
        · cases h
        · rename_i ri hri
          cases h
          rw [slotsLen_append] at hlt
          refine .append (emitManyRhs_ok hS (dstReg_lt _) hri hw.split.1 ?_)
            (.of_plain (writeBack_plain _) (by omega))
          -- the writing back starts, or the binding ends, where the computation ends
          have h2 := hw.split.2
          rw [slotsLen_append] at hend
          cases hwb : writeBack l with
          | nil => rw [hwb] at hend; exact hend
          | cons a as => rw [hwb] at h2; exact h2.1

theorem placeLoad_plain {pl : AllocPlan} {jpMap : JpMap} {regMap : RegMap} {used : List Nat}
    {x l : Nat} {w : MemWidth} {addr : LcnfArg} {off : Int16} {insns : List Insn}
    (h : placeLoad pl jpMap regMap used x w addr off = .ok (l, insns)) : ∀ i ∈ insns, Plain i := by
  unfold placeLoad at h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; rotate_left; · cases h
  split at h; · cases h
  rename_i q ha
  obtain ⟨pre, rA⟩ := q
  obtain ⟨hp, hr⟩ := argReg_plain (by decide) ha
  cases h
  exact plain_append (plain_append hp (plain_singleton (plain_ldx (dstReg_lt _) (Nat.lt_succ_of_lt hr))))
    (writeBack_plain _)

theorem emitStore_plain {regMap : RegMap} {w : MemWidth} {addr val : LcnfArg} {off : Int16}
    {insns : List Insn} (h : emitStore regMap w addr off val = .ok insns) : ∀ i ∈ insns, Plain i := by
  unfold emitStore at h
  dsimp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i q ha
  obtain ⟨aPre, rA⟩ := q
  obtain ⟨hp, hr⟩ := argReg_plain (by decide) ha
  dsimp only at h
  split at h
  · cases h; exact plain_append hp (plain_singleton (plain_stImm (Nat.lt_succ_of_lt hr)))
  · split at h; · cases h
    rename_i q hv
    obtain ⟨vPre, rV⟩ := q
    obtain ⟨hp', hr'⟩ := argReg_plain (by decide) hv
    cases h
    exact plain_append (plain_append hp hp') (plain_singleton (plain_stx (Nat.lt_succ_of_lt hr) (Nat.lt_succ_of_lt hr')))

theorem emitCasesArmBranch_ok {S : Nat → Prop} {n pc : Nat} {rS : Reg} {tagVal : UInt64} {off : Int16} {skip : Nat}
    (hr : rS.toNat < 10) (hS : ∀ q, S q → q < n) (hoff : checkedInt16Off (skip : Int) = .ok off)
    (ht : S (pc + casesArmHeaderSlots tagVal + skip)) :
    CodeOk S n pc (emitCasesArmBranch rS tagVal off) := by
  unfold emitCasesArmBranch
  unfold casesArmHeaderSlots at ht
  dsimp only at ht ⊢
  split at ht <;> rename_i hc
  · rw [ite_eq_left hc]
    refine ⟨jccInsn_ok (src := .imm _) hS hr trivial ?_, trivial⟩
    rw [jumpTargetPc_fwd_of_checked hoff]; exact ht
  · rw [ite_eq_right hc]
    have hlt := hS _ ht
    refine ⟨(plain_lddw tagVal (by decide)) _ _ _ (by simp only [Insn.slots]; omega),
      jccInsn_ok (src := .reg 9) hS hr (show (9 : Reg).toNat < 10 by decide) ?_, trivial⟩
    rw [jumpTargetPc_fwd_of_checked hoff]
    exact ht

/-! ## 4. The compiler -/

/-- A join point in scope: control may land on its code. -/
structure JpOk (S : Nat → Prop) (c : CompiledJp) : Prop where
  target : S c.targetPc

private theorem jps_cons {S : Nat → Prop} {c : CompiledJp} {jpMap : JpMap} (hc : JpOk S c)
    (h : ∀ c ∈ jpMap, JpOk S c) : ∀ c' ∈ c :: jpMap, JpOk S c' := fun c' hc' => by
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact hc
  · exact h c' hc'

/-- Where compiled code may end. Code that nothing follows may end the program. Code that falls
    into a join point ends where control may land. -/
def EndOk (S : Nat → Prop) (n : Nat) (fall : Option Nat) (stop : Nat) : Prop :=
  stop ≤ n ∧ (fall ≠ none → S stop)

private theorem EndOk.fallUnder {S : Nat → Prop} {n stop jpId : Nat} {fall : Option Nat}
    (h : EndOk S n fall stop) : EndOk S n (fallUnder jpId fall) stop :=
  ⟨h.1, fun hf => h.2 (fun hn => hf (by rw [hn]; rfl))⟩

/-- Control may land where nonempty or followed code starts. -/
private theorem EndOk.start {S : Nat → Prop} {n start : Nat} {fall : Option Nat} {code : List Insn}
    (h : EndOk S n fall (start + slotsLen code)) (hw : StartsIn S start code)
    (hne : fall = none → 0 < slotsLen code) : S start := by
  cases code with
  | nil => exact h.2 fun hf => absurd (hne hf) (Nat.lt_irrefl 0)
  | cons i is => exact hw.1

mutual
theorem compileCode_ok {S : Nat → Prop} {n : Nat} (hS : ∀ q, S q → q < n) :
    ∀ (c : LcnfCode) (pl : AllocPlan) (regMap : RegMap) (jpMap : JpMap) (fall : Option Nat) (pc : Nat)
      (insns : List Insn),
      compileCode pl regMap jpMap fall pc c = .ok insns →
      (fall = none → 0 < slotsLen insns) ∧
      ((∀ c ∈ jpMap, JpOk S c) → EndOk S n fall (pc + slotsLen insns) →
        StartsIn S pc insns → CodeOk S n pc insns)
  | .letVal param rhs body, pl, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    cases hq : param.qty with
    | zero => rw [hq] at h; exact compileCode_ok hS body pl regMap jpMap fall pc insns h
    | one  => rw [hq] at h; exact compileCode_ok hS body pl regMap jpMap fall pc insns h
    | many =>
      rw [hq] at h
      dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      split at h; · cases h
      rename_i q hr
      obtain ⟨l, ri⟩ := q
      dsimp only at h
      cases hb : compileCode pl _ jpMap _ _ body with
      | error _ => rw [hb] at h; cases h
      | ok bi =>
        rw [hb] at h; dsimp only at h
        injection h with h; subst h
        have hbp := compileCode_ok hS body pl _ jpMap _ _ bi hb
        rw [slotsLen_append]
        refine ⟨fun hf => by have := hbp.1 hf; omega, fun hj he hw => ?_⟩
        rw [← Nat.add_assoc] at he
        exact .append (placeLet_ok hS hr hw.split.1 (he.start hw.split.2 hbp.1))
          (hbp.2 hj he hw.split.2)
  | .letMemLoad vp tok w addr off _ body, pl, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h; · cases h
    split at h; · cases h
    rename_i q hl
    obtain ⟨l, li⟩ := q
    dsimp only at h
    cases hb : compileCode pl _ jpMap _ _ body with
    | error _ => rw [hb] at h; cases h
    | ok bi =>
      rw [hb] at h; dsimp only at h
      injection h with h; subst h
      have hbp := compileCode_ok hS body pl _ jpMap _ _ bi hb
      rw [slotsLen_append]
      refine ⟨fun hf => by have := hbp.1 hf; omega, fun hj he hw => ?_⟩
      rw [← Nat.add_assoc] at he
      exact .append (.of_plain (placeLoad_plain hl) (Nat.le_of_lt (hS _ (he.start hw.split.2 hbp.1))))
        (hbp.2 hj he hw.split.2)
  | .letMemStore tok w addr off val _ body, pl, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h; · cases h
    split at h; · cases h
    rename_i li hl
    cases hb : compileCode pl _ jpMap _ _ body with
    | error _ => rw [hb] at h; cases h
    | ok bi =>
      rw [hb] at h; dsimp only at h
      injection h with h; subst h
      have hbp := compileCode_ok hS body pl _ jpMap _ _ bi hb
      rw [slotsLen_append]
      refine ⟨fun hf => by have := hbp.1 hf; omega, fun hj he hw => ?_⟩
      rw [← Nat.add_assoc] at he
      exact .append (.of_plain (emitStore_plain hl) (Nat.le_of_lt (hS _ (he.start hw.split.2 hbp.1))))
        (hbp.2 hj he hw.split.2)
  | .assertGuard cond lhs rhs errCode _ body, pl, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    cases hc : emitCond regMap cond lhs rhs with
    | error _ => rw [hc] at h; cases h
    | ok t =>
      obtain ⟨pre, cond', rL, src⟩ := t
      obtain ⟨hpre, hrL, hsrc⟩ := emitCond_plain hc
      rw [hc] at h; dsimp only at h
      cases hoff : checkedInt16Off _ with
      | error _ => rw [hoff] at h; cases h
      | ok off =>
        rw [hoff] at h; dsimp only at h
        cases hb : compileCode pl regMap jpMap _ _ body with
        | error _ => rw [hb] at h; cases h
        | ok bi =>
          rw [hb] at h; dsimp only at h
          injection h with h; subst h
          have hbp := compileCode_ok hS body pl regMap jpMap _ _ bi hb
          have habort : ∀ i ∈ emitLoadU64 0 errCode ++ [.exit], Plain i :=
            plain_append (emitLoadU64_plain errCode (by decide)) (plain_singleton plain_exit)
          rw [slotsLen_append]
          refine ⟨fun hf => by have := hbp.1 hf; omega, fun hj he hw => ?_⟩
          rw [← Nat.add_assoc] at he
          have hs := he.start hw.split.2 hbp.1
          refine .append ?_ (hbp.2 hj he hw.split.2)
          clear hw
          generalize emitLoadU64 0 errCode ++ [Insn.exit] = ab at *
          simp only [slotsLen_append, slotsLen_jccInsn] at hs
          have hlt := hS _ hs
          refine .append (.append (.of_plain hpre (by omega)) ⟨jccInsn_ok hS hrL hsrc ?_, trivial⟩)
            (.of_plain habort ?_)
          · rw [jumpTargetPc_fwd_of_checked hoff]; exact S_eq hs (by omega)
          · simp only [slotsLen_append, slotsLen_jccInsn]; omega
  | .jpDecl jpId params jpBody body, pl, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h; rotate_left; · cases h
    rename_i prs hprs
    split at h
    · cases hjp : compileCode pl _ jpMap _ _ jpBody with
      | error _ => rw [hjp] at h; cases h
      | ok ji =>
        rw [hjp] at h; dsimp only at h
        cases hoff : checkedInt16Off _ with
        | error _ => rw [hoff] at h; cases h
        | ok off =>
          rw [hoff] at h; dsimp only at h
          cases hb : compileCode pl regMap _ _ _ body with
          | error _ => rw [hb] at h; cases h
          | ok bi =>
            rw [hb] at h; dsimp only at h
            injection h with h; subst h
            have hjpp := compileCode_ok hS jpBody pl _ jpMap _ _ ji hjp
            have hbp := compileCode_ok hS body pl regMap _ _ _ bi hb
            have hlen : slotsLen ([Insn.ja off] ++ ji ++ bi) = 1 + slotsLen ji + slotsLen bi := by
              simp only [slotsLen_append, slotsLen_cons, slotsLen_nil, Insn.slots]
            rw [hlen]
            refine ⟨fun _ => by omega, fun hj he hw => ?_⟩
            have hjpos := hjpp.1 rfl
            obtain ⟨hwj, hwb⟩ := hw.split
            have hwj : StartsIn S (pc + 1) ji := hwj.split.2
            rw [slotsLen_append, ← Nat.add_assoc] at hwb
            have hwb : StartsIn S (pc + 1 + slotsLen ji) bi := hwb
            have he' : EndOk S n (fallUnder jpId fall) (pc + 1 + slotsLen ji + slotsLen bi) := by
              have e : pc + (1 + slotsLen ji + slotsLen bi) = pc + 1 + slotsLen ji + slotsLen bi := by
                omega
              rw [e] at he
              exact he.fallUnder
            have hs := he'.start hwb hbp.1
            have hje : EndOk S n none (pc + 1 + slotsLen ji) :=
              ⟨Nat.le_of_lt (hS _ hs), fun hf => absurd rfl hf⟩
            refine .append (.append ⟨ja_ok hS ?_, trivial⟩ (hjpp.2 hj hje hwj)) ?_
            · rw [jumpTargetPc_fwd_of_checked hoff]; exact hs
            · have hcode := hbp.2 (jps_cons ⟨hje.start hwj hjpp.1⟩ hj) he' hwb
              simp only [slotsLen_append, slotsLen_cons, slotsLen_nil, Insn.slots]
              have e : pc + (1 + 0 + slotsLen ji) = pc + 1 + slotsLen ji := by omega
              rw [e]
              exact hcode
    · cases hpr : compileCode pl regMap _ _ _ body with
      | error _ => rw [hpr] at h; cases h
      | ok pi =>
        rw [hpr] at h; dsimp only at h
        cases hb : compileCode pl regMap _ _ _ body with
        | error _ => rw [hb] at h; cases h
        | ok bi =>
          rw [hb] at h; dsimp only at h
          split at h; · cases h
          rename_i hlay
          have hlay' : slotsLen bi = slotsLen pi := by
            simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using hlay
          cases hjp : compileCode pl _ jpMap _ _ jpBody with
          | error _ => rw [hjp] at h; cases h
          | ok ji =>
            rw [hjp] at h; dsimp only at h
            injection h with h; subst h
            have hjpp := compileCode_ok hS jpBody pl _ jpMap _ _ ji hjp
            have hbp := compileCode_ok hS body pl regMap _ _ _ bi hb
            rw [slotsLen_append]
            refine ⟨fun hf => by have := hjpp.1 hf; omega, fun hj he hw => ?_⟩
            rw [← Nat.add_assoc, hlay'] at he
            obtain ⟨hwb, hwj⟩ := hw.split
            rw [hlay'] at hwj
            have hs := he.start hwj hjpp.1
            refine .append (hbp.2 (jps_cons ⟨hs⟩ hj) ?_ hwb) ?_
            · rw [hlay']; exact ⟨Nat.le_of_lt (hS _ hs), fun _ => hs⟩
            · rw [hlay']; exact hjpp.2 hj he hwj
  | .jpLoop jpId params initArgs loopBody, pl, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h; rotate_left; · cases h
    rename_i prs hprs
    split at h; · cases h
    cases hi : emitArgMoves regMap _ _ with
    | error _ => rw [hi] at h; cases h
    | ok ii =>
      rw [hi] at h; dsimp only at h
      cases hb : compileCode pl _ _ _ _ loopBody with
      | error _ => rw [hb] at h; cases h
      | ok bi =>
        rw [hb] at h; dsimp only at h
        injection h with h; subst h
        have hbp := compileCode_ok hS loopBody pl _ _ _ _ bi hb
        rw [slotsLen_append]
        refine ⟨fun hf => by have := hbp.1 (by rw [hf]; rfl); omega, fun hj he hw => ?_⟩
        rw [← Nat.add_assoc] at he
        have he' := he.fallUnder (jpId := jpId)
        have hs := he'.start hw.split.2 hbp.1
        exact .append (.of_plain (emitArgMoves_plain hi) (Nat.le_of_lt (hS _ hs)))
          (hbp.2 (jps_cons ⟨hs⟩ hj) he' hw.split.2)
  | .jmp jpId args, pl, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h; rotate_left; · cases h
    rename_i cjp hfind
    have hmem := List.mem_of_find?_eq_some hfind
    split at h; · cases h
    cases hm : emitArgMoves regMap _ _ with
    | error _ => rw [hm] at h; cases h
    | ok mi =>
      rw [hm] at h; dsimp only at h
      split at h
      · rename_i hf
        injection h with h; subst h
        refine ⟨fun hn => by subst hn; simp at hf, fun hj he hw => ?_⟩
        exact .of_plain (emitArgMoves_plain hm) he.1
      · cases hoff : checkedInt16Off _ with
        | error _ => rw [hoff] at h; cases h
        | ok off =>
          rw [hoff] at h; dsimp only at h
          injection h with h; subst h
          simp only [slotsLen_append, slotsLen_cons, slotsLen_nil, Insn.slots]
          refine ⟨fun _ => by omega, fun hj he hw => ?_⟩
          have hc := hj cjp hmem
          have hle := he.1
          refine .append (.of_plain (emitArgMoves_plain hm) (by omega))
            ⟨ja_ok hS ?_, trivial⟩
          rw [jumpTargetPc_of_checked hoff]
          exact hc.target
  | .ifCond cond lhs rhs thenBranch elseBranch, pl, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    cases hc : emitCond regMap cond lhs rhs with
    | error _ => rw [hc] at h; cases h
    | ok t =>
      obtain ⟨pre, cond', rL, src⟩ := t
      obtain ⟨hpre, hrL, hsrc⟩ := emitCond_plain hc
      rw [hc] at h; dsimp only at h
      cases he : compileCode pl regMap jpMap _ _ elseBranch with
      | error _ => rw [he] at h; cases h
      | ok ei =>
        rw [he] at h; dsimp only at h
        cases hoff : checkedInt16Off _ with
        | error _ => rw [hoff] at h; cases h
        | ok off =>
          rw [hoff] at h; dsimp only at h
          cases ht : compileCode pl regMap jpMap _ _ thenBranch with
          | error _ => rw [ht] at h; cases h
          | ok ti =>
            rw [ht] at h; dsimp only at h
            injection h with h; subst h
            have hep := compileCode_ok hS elseBranch pl regMap jpMap _ _ ei he
            have htp := compileCode_ok hS thenBranch pl regMap jpMap _ _ ti ht
            simp only [slotsLen_append, slotsLen_jccInsn]
            refine ⟨fun hf => by have := htp.1 hf; omega, fun hj hend hw => ?_⟩
            have e : pc + (slotsLen pre + 1 + slotsLen ei + slotsLen ti) =
                pc + slotsLen pre + 1 + slotsLen ei + slotsLen ti := by omega
            rw [e] at hend
            obtain ⟨hwe, hwt⟩ := hw.split
            have hwe := hwe.split.2
            simp only [slotsLen_append, slotsLen_jccInsn, ← Nat.add_assoc] at hwe hwt
            have hs := hend.start hwt htp.1
            have hlt := hS _ hs
            refine .append (.append (.append (.of_plain hpre (by omega))
              ⟨jccInsn_ok hS hrL hsrc ?_, trivial⟩) ?_) ?_
            · rw [jumpTargetPc_fwd_of_checked hoff]; exact hs
            · simp only [slotsLen_append, slotsLen_jccInsn, ← Nat.add_assoc]
              exact hep.2 hj ⟨Nat.le_of_lt hlt, fun hf => absurd rfl hf⟩ hwe
            · simp only [slotsLen_append, slotsLen_jccInsn, ← Nat.add_assoc]
              exact htp.2 hj hend hwt
  | .casesTag scrut arms defaultArm, pl, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    cases hs : argReg 8 regMap scrut with
    | error _ => rw [hs] at h; cases h
    | ok q =>
      obtain ⟨si, rS⟩ := q
      obtain ⟨hsp, hrS⟩ := argReg_plain (by decide) hs
      rw [hs] at h; dsimp only at h
      cases hd : compileCode pl regMap jpMap _ _ defaultArm with
      | error _ => rw [hd] at h; cases h
      | ok di =>
        rw [hd] at h; dsimp only at h
        cases ha : compileCasesArms pl regMap jpMap rS _ di arms with
        | error _ => rw [ha] at h; cases h
        | ok ai =>
          rw [ha] at h; dsimp only at h
          injection h with h; subst h
          have hdp := compileCode_ok hS defaultArm pl regMap jpMap _ _ di hd
          have hap := compileCasesArms_ok hS arms pl regMap jpMap rS _ di ai hrS (hdp.1 rfl) ha
          rw [slotsLen_append]
          refine ⟨fun _ => by have := hap.1; omega, fun hj he hw => ?_⟩
          have hle := he.1
          refine .append (.of_plain (hsp) (by omega)) ?_
          exact hap.2.2 hj (by omega) hw.split.2 (fun hle' => hdp.2 hj ⟨hle', fun hf => absurd rfl hf⟩)
  | .abortWith errCode _, pl, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [pure, Except.pure] at h
    injection h with h; subst h
    refine ⟨fun _ => by rw [slotsLen_append]; simp [Insn.slots], fun _ he _ => ?_⟩
    exact .of_plain (plain_append (emitLoadU64_plain errCode (by decide))
      (plain_singleton plain_exit)) he.1
  | .ret retVal _, pl, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure] at h
    cases hr : emitLoadArg 0 regMap retVal with
    | error _ => rw [hr] at h; cases h
    | ok ri =>
      rw [hr] at h; dsimp only at h
      injection h with h; subst h
      refine ⟨fun _ => by rw [slotsLen_append]; simp [Insn.slots], fun _ he _ => ?_⟩
      exact .of_plain (plain_append (emitLoadArg_plain (by decide) hr)
        (plain_singleton plain_exit)) he.1

theorem compileCasesArms_ok {S : Nat → Prop} {n : Nat} (hS : ∀ q, S q → q < n) :
    ∀ (arms : List (UInt64 × LcnfCode)) (pl : AllocPlan) (regMap : RegMap) (jpMap : JpMap) (rS : Reg) (pc : Nat)
      (defInsns insns : List Insn),
      rS.toNat < 10 → 0 < slotsLen defInsns →
      compileCasesArms pl regMap jpMap rS pc defInsns arms = .ok insns →
      0 < slotsLen insns ∧ casesHeaderSlots arms + slotsLen defInsns ≤ slotsLen insns ∧
      ((∀ c ∈ jpMap, JpOk S c) → pc + slotsLen insns ≤ n → StartsIn S pc insns →
        (pc + casesHeaderSlots arms + slotsLen defInsns ≤ n →
          StartsIn S (pc + casesHeaderSlots arms) defInsns →
          CodeOk S n (pc + casesHeaderSlots arms) defInsns) →
        CodeOk S n pc insns)
  | [], _, _, _, _, pc, defInsns, _, _, hpos, h => by
    unfold compileCasesArms at h
    dsimp only [pure, Except.pure] at h
    injection h with h; subst h
    refine ⟨hpos, by simp [casesHeaderSlots], fun _ hle hw hdef => ?_⟩
    exact hdef hle hw
  | (tagVal, armCode) :: rest, pl, regMap, jpMap, rS, pc, defInsns, insns, hrS, hpos, h => by
    unfold compileCasesArms at h
    dsimp only [bind, Except.bind, pure, Except.pure] at h
    cases hr : compileCasesArms pl regMap jpMap rS _ defInsns rest with
    | error _ => rw [hr] at h; cases h
    | ok ri =>
      rw [hr] at h; dsimp only at h
      cases hoff : checkedInt16Off _ with
      | error _ => rw [hoff] at h; cases h
      | ok off =>
        rw [hoff] at h; dsimp only at h
        cases ha : compileCode pl regMap jpMap _ _ armCode with
        | error _ => rw [ha] at h; cases h
        | ok ai =>
          rw [ha] at h; dsimp only at h
          injection h with h; subst h
          have hrp := compileCasesArms_ok hS rest pl regMap jpMap rS _ defInsns ri hrS hpos hr
          have hap := compileCode_ok hS armCode pl regMap jpMap _ _ ai ha
          have hapos := hap.1 rfl
          simp only [slotsLen_append, slotsLen_emitCasesArmBranch, casesHeaderSlots]
          refine ⟨by omega, by have := hrp.2.1; omega, fun hj hle hw hdef => ?_⟩
          obtain ⟨hwr, hwa⟩ := hw.split
          have hwr := hwr.split.2
          simp only [slotsLen_append, slotsLen_emitCasesArmBranch, ← Nat.add_assoc] at hwr hwa
          have hae : EndOk S n none (pc + casesArmHeaderSlots tagVal + slotsLen ri + slotsLen ai) :=
            ⟨by omega, fun hf => absurd rfl hf⟩
          refine .append (.append (emitCasesArmBranch_ok hrS hS hoff (hae.start hwa hap.1)) ?_) ?_
          · rw [slotsLen_emitCasesArmBranch]
            refine hrp.2.2 hj (by omega) hwr (fun hle' hwd => ?_)
            rw [← Nat.add_assoc] at hdef
            exact hdef hle' hwd
          · simp only [slotsLen_append, slotsLen_emitCasesArmBranch, ← Nat.add_assoc]
            exact hap.2 hj hae hwa
end

/-! ## 5. The lifted program -/

private theorem array_set_bang_true_preserves_true (a : Array Bool) (p : Nat)
    (h0 : a[0]! = true) : (a.set! p true)[0]! = true := by
  by_cases hp : p = 0
  · subst hp
    by_cases hsz : 0 < a.size
    · exact getElem_bang_set_bang_self a 0 true hsz
    · have hnoop : a.set! 0 true = a := by
        rw [Array.set!_eq_setIfInBounds]
        unfold Array.setIfInBounds
        simp [hsz]
      rw [hnoop]; exact h0
  · rw [getElem_bang_set_bang_ne a p 0 true hp]; exact h0

private theorem mark_preserves_zero (numSlots : Nat) (a : Array Bool) (p : Nat)
    (h0 : a[0]! = true) : (if p < numSlots then a.set! p true else a)[0]! = true := by
  split
  · exact array_set_bang_true_preserves_true a p h0
  · exact h0

private theorem mark_cases {numSlots : Nat} {a : Array Bool} {p j : Nat}
    (h : (if p < numSlots then a.set! p true else a)[j]! = true) : j = p ∨ a[j]! = true := by
  split at h
  · exact set_bang_cases h
  · exact .inr h

private theorem computeLeaders_go_succ (insns : Array (Option Insn)) (k : Nat) (init : Array Bool) :
    computeLeaders.go insns (k + 1) init =
      let acc := computeLeaders.go insns k init
      if hk : k < insns.size then
        match insns[k] with
        | none => acc
        | some insn =>
          let mark (a : Array Bool) (p : Nat) : Array Bool :=
            if p < insns.size then a.set! p true else a
          match insn with
          | .ja off =>
            mark (mark acc (jumpTargetPc k off)) (k + 1)
          | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
          | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
            mark (mark acc (jumpTargetPc k off)) (k + 1)
          | .callImm tgt =>
            mark (mark acc tgt) (k + 1)
          | .callSyscall _ | .callReg _ | .exit =>
            mark acc (k + 1)
          | _ => acc
      else acc := rfl

private theorem computeLeaders_go_preserves_zero (insns : Array (Option Insn)) (i : Nat)
    (init : Array Bool) (h0 : init[0]! = true) :
    (computeLeaders.go insns i init)[0]! = true := by
  induction i with
  | zero => exact h0
  | succ k ih =>
    rw [computeLeaders_go_succ]
    dsimp only
    split
    · cases insns[k] with
      | none => exact ih
      | some insn =>
        cases insn <;> dsimp only
        all_goals first
          | exact ih
          | exact mark_preserves_zero _ _ _ ih
          | exact mark_preserves_zero _ _ _ (mark_preserves_zero _ _ _ ih)
    · exact ih

/-- In a program without internal calls whose branches go to instructions, a leader was one before,
    is an instruction, or follows an instruction of one slot. -/
private theorem computeLeaders_go_marked (insns : Array (Option Insn)) (init : Array Bool)
    (hj : ∀ i insn t, insns[i]! = some insn → branchTarget i insn = some t → (insns[t]!).isSome = true)
    (hc : ∀ i t : Nat, insns[i]! ≠ some (Insn.callImm t)) (i : Nat) :
    Marked insns 0 i init (computeLeaders.go insns i init) := by
  refine ⟨fun i insn t _ _ => hj i insn t, ?_⟩
  induction i with
  | zero => exact fun j h => .inl h
  | succ k ih =>
    intro j h
    have old : (computeLeaders.go insns k init)[j]! = true → init[j]! = true ∨ (insns[j]!).isSome = true ∨
        ∃ i insn, insns[i]! = some insn ∧ insn.slots = 1 ∧ j = i + 1 ∧ i < k + 1 := fun h => by
      rcases ih j h with h | h | ⟨a, b, h1, h2, h3, h4⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨a, b, h1, h2, h3, by omega⟩)
    have occupied : (insns[j]!).isSome = true → init[j]! = true ∨ (insns[j]!).isSome = true ∨
        ∃ i insn, insns[i]! = some insn ∧ insn.slots = 1 ∧ j = i + 1 ∧ i < k + 1 := fun h => .inr (.inl h)
    have behind : ∀ insn, insns[k]! = some insn → insn.slots = 1 → j = k + 1 → init[j]! = true ∨
        (insns[j]!).isSome = true ∨
        ∃ i insn, insns[i]! = some insn ∧ insn.slots = 1 ∧ j = i + 1 ∧ i < k + 1 := fun insn h1 h2 h3 =>
      .inr (.inr ⟨k, insn, h1, h2, h3, Nat.lt_succ_self k⟩)
    generalize (init[j]! = true ∨ (insns[j]!).isSome = true ∨
      ∃ i insn, insns[i]! = some insn ∧ insn.slots = 1 ∧ j = i + 1 ∧ i < k + 1) = P at old occupied behind ⊢
    rw [computeLeaders_go_succ] at h
    dsimp only at h
    split at h
    · rename_i hk
      cases hi : insns[k] with
      | none => rw [hi] at h; exact old h
      | some insn =>
        rw [hi] at h
        have hb : insns[k]! = some insn := by rw [getElem!_pos _ k hk, hi]
        have next : ∀ {a : Array Bool}, insn.slots = 1 → (a[j]! = true → P) →
            (if k + 1 < insns.size then a.set! (k + 1) true else a)[j]! = true → P :=
          fun h1 ha h => (mark_cases h).elim (behind insn hb h1) ha
        have jump : ∀ {t : Nat}, branchTarget k insn = some t →
            (if t < insns.size then (computeLeaders.go insns k init).set! t true
              else computeLeaders.go insns k init)[j]! = true → P :=
          fun ht h => (mark_cases h).elim (fun e => occupied (e ▸ hj k insn _ hb ht)) old
        cases insn with
        | ja | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg => exact next rfl (jump rfl) h
        | callSyscall | callReg | exit => exact next rfl old h
        | callImm t => exact absurd hb (hc k t)
        | _ => exact old h
    · exact old h

private theorem computeLeaders_zero_true (insns : Array (Option Insn)) (hpos : 0 < insns.size) :
    (computeLeaders insns)[0]! = true := by
  unfold computeLeaders
  dsimp only
  have hinit : (if insns.size > 0 then (Array.replicate insns.size false).set! 0 true else #[])[0]! = true := by
    simp only [hpos, ↓reduceIte]
    exact getElem_bang_set_bang_self (Array.replicate insns.size false) 0 true (by simp [hpos])
  exact computeLeaders_go_preserves_zero insns insns.size _ hinit

/-- **Code whose jumps go to its own instructions starts its blocks at operations.** -/
theorem buildVerifiedProgram_heads {n : Nat} (code : List Insn)
    (hok : CodeOk (fun q => ((flattenInsns code)[q]!).isSome = true) n 0 code)
    (hpos : 0 < (flattenInsns code).size) :
    Backend.Reach.HeadsWf (liftVerifiedProgram (buildVerifiedProgram code)) := by
  have hat := hok.at
  simp only [Nat.zero_add] at hat
  refine lift_heads_of_walk (buildVerifiedProgram code) _
    ((Array.replicate (flattenInsns code).size false).set! 0 true) (fun q _ h => ?_) ?_ (fun j h => ?_) fun _ => ?_
  · have := strides_of_flatten (ir := liftVerifiedProgram (buildVerifiedProgram code)) (code := code) (a := 0)
      (fun k i h => ?_) q h
    · rwa [Nat.zero_add] at this
    · have hk : k < (buildVerifiedProgram code).numSlots := by
        show k < (flattenInsns code).size
        by_cases hk : k < (flattenInsns code).size
        · exact hk
        · rw [getElem!_neg _ k hk] at h; cases h
      have hi : (buildVerifiedProgram code).insns[k]! = some i := h
      rw [Nat.zero_add, liftVerifiedProgram_getSlot _ k hk, hi]
      exact IrOpView.slotStride_ofInsn i
  · have := computeLeaders_go_marked (flattenInsns code)
      ((Array.replicate (flattenInsns code).size false).set! 0 true)
      (fun i insn t h => (hat i insn h).lands t) (fun i t h => (hat i _ h).noCall.1 t rfl) (flattenInsns code).size
    have e : (buildVerifiedProgram code).isLeader = computeLeaders.go (flattenInsns code) (flattenInsns code).size
        ((Array.replicate (flattenInsns code).size false).set! 0 true) := by
      show computeLeaders (flattenInsns code) = _
      unfold computeLeaders
      dsimp only
      rw [ite_eq_left hpos]
    rw [e]
    exact this
  · rcases set_bang_cases h with h | h
    · exact .inl h
    · exact absurd h replicate_false_bang
  · show ((flattenInsns code)[0]!).isSome = true
    cases code with
    | nil => exact absurd hpos (Nat.lt_irrefl 0)
    | cons i is => rw [flattenInsns_head]; rfl

/-- **Compiled LCNF programs satisfy the backend contract.** The lifted program is `TargetIrWf`,
    and the program has no internal call. -/
theorem compileLcnfToSbpf_ir_props (f : LcnfFun) (sbpfProg : VerifiedProgram)
    (hcomp : compileLcnfToSbpf f = .ok sbpfProg) :
    TargetIrWf (liftVerifiedProgram sbpfProg) ∧
    (∀ pc tgt, pc < sbpfProg.numSlots → sbpfProg.insns[pc]! = some (.callImm tgt) → tgt < 2 ^ 32) ∧
    (∀ pc r, pc < sbpfProg.numSlots → sbpfProg.insns[pc]! ≠ some (.callReg r)) := by
  obtain ⟨pl, insns, -, -, hwith, rfl⟩ := compileLcnfToSbpf_spec hcomp
  obtain ⟨-, -, hsz, m, entry, body, hplace, hbody, rfl⟩ := compileWith_spec hwith
  have hentry : ∀ i ∈ entry, Plain i := by
    unfold placeParams at hplace
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hplace
    split at hplace; rotate_left; · cases hplace
    split at hplace; · cases hplace
    rename_i hmv
    cases hplace
    exact emitArgMoves_plain hmv
  generalize hins : entry ++ body = insns at hsz ⊢
  · have hsize : (flattenInsns insns).size = slotsLen insns := flattenInsns_size insns
    have hS : ∀ q, ((flattenInsns insns)[q]!).isSome = true → q < slotsLen insns := fun q h => by
      by_cases hq : q < (flattenInsns insns).size
      · omega
      · rw [getElem!_neg _ q hq] at h; cases h
    have hok := compileCode_ok hS f.body pl _ [] none _ body hbody
    have hstarts : StartsIn (fun q => ((flattenInsns insns)[q]!).isSome = true) 0 insns :=
      .of_flatten fun k h => by rwa [Nat.zero_add]
    have hbpos := hok.1 rfl
    have hlen : slotsLen insns = slotsLen entry + slotsLen body := by rw [← hins, slotsLen_append]
    have hcode : CodeOk (fun q => ((flattenInsns insns)[q]!).isSome = true) (slotsLen insns) 0 insns := by
      subst hins
      refine .append (.of_plain hentry (by omega)) ?_
      have hw := hstarts.split.2
      rw [Nat.zero_add] at hw ⊢
      exact hok.2 (fun _ h => by cases h) ⟨by omega, fun h => absurd rfl h⟩ hw
    have hpos : 0 < (flattenInsns insns).size := by omega
    have hat : ∀ pc i, (buildVerifiedProgram insns).insns[pc]! = some i →
        InsnOk (fun q => ((flattenInsns insns)[q]!).isSome = true) (slotsLen insns) pc i := fun pc i h => by
      have := hcode.at pc i h
      rwa [Nat.zero_add] at this
    refine ⟨{
      toPackedIrWf := liftVerifiedProgram_wf_of_bounds (buildVerifiedProgram insns) hpos
        (computeLeaders_zero_true (flattenInsns insns) hpos)
      operands := fun pc hpc => ?_
      frames := fun q hq => liftVerifiedProgramWithRaw_frameOps _ _ q hq
      rawOps := fun ⟨pc, r, hpc, h⟩ => by
        rw [liftVerifiedProgram_getSlot _ pc hpc] at h
        cases hi : (buildVerifiedProgram insns).insns[pc]! with
        | none => rw [hi] at h; cases h
        | some i =>
          have hn := (hat pc i hi).noCall.2
          rw [hi] at h
          cases i <;> first | exact absurd rfl (hn _) | cases h
      text := fun ⟨pc, r, hpc, h⟩ => by
        rw [liftVerifiedProgram_getSlot _ pc hpc] at h
        cases hi : (buildVerifiedProgram insns).insns[pc]! with
        | none => rw [hi] at h; cases h
        | some i =>
          have hn := (hat pc i hi).noCall.2
          rw [hi] at h
          cases i <;> first | exact absurd rfl (hn _) | cases h
      tails := (fresh_liftVerifiedProgram _).tails
      fits := fun q hq => (fresh_liftVerifiedProgram _ q hq).2
      heads := fun _ => buildVerifiedProgram_heads insns hcode hpos
      slots_lt := by show (flattenInsns insns).size < 2 ^ 23; omega
      noGaps := rfl
      callDepth_pos := by show 0 < (64 : Nat); decide
      callDepth_lt := by show (64 : Nat) < 2 ^ 31; decide
      frameSize_lt := by show (4096 : Nat) < 2 ^ 31; decide }, ?_, ?_⟩
    · rw [liftVerifiedProgram_getSlot _ pc hpc]
      show (match (buildVerifiedProgram insns).insns[pc]! with
        | none => IrOpView.empty
        | some insn => IrOpView.ofInsn insn).operandOk .v3 (flattenInsns insns).size pc = true
      rw [hsize]
      cases hi : (buildVerifiedProgram insns).insns[pc]! with
      | none => rfl
      | some i => exact (hat pc i hi).operands
    · intro pc tgt _ h
      exact absurd rfl ((hat pc _ h).noCall.1 tgt)
    · intro pc r _ h
      exact (hat pc _ h).noCall.2 r rfl

#trjitt_verify_axioms compileCode_ok
#trjitt_verify_axioms buildVerifiedProgram_heads
#trjitt_verify_axioms compileLcnfToSbpf_ir_props

end Trjitt.Lcnf
