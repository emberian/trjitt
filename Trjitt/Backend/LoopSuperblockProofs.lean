import Trjitt.Ir.PackedSem
import Trjitt.Backend.LoopSuperblock

/-! Guest executions of selected loops under `packedSemantics`.

    `scan` accepts a chain of straight-line operations ending in a latch.
    One funded pass over such a chain is a `Trip`. The unrolled copies debit
    separately, so the four-trip threshold funds every copy it admits. -/

namespace Trjitt.Backend.LoopSuperblock

open Trjitt.Ir Trjitt.Sbpf

/-! ## The slots a successful scan walks -/

/-- Supported interior operations from `pc`, then the latch at `t.pc`. The
    last index is the exact sum of the charges. -/
inductive Chain (ir : PackedIrProg) (k : SliceKind) (mem : Bool) (stop : Nat) (t : Tail) :
    Nat → Nat → Prop
  | latch : t.pc + (ir.getSlot t.pc).slotStride = stop →
      preserves k (ir.getSlot t.pc) = true →
      dest? t.pc (ir.getSlot t.pc) = some t.target →
      Chain ir k mem stop t t.pc (ir.getSlot t.pc).maxCu
  | step {pc cu : Nat} : pc + (ir.getSlot pc).slotStride < stop →
      preserves k (ir.getSlot pc) = true → supported mem (ir.getSlot pc) = true →
      Chain ir k mem stop t (pc + (ir.getSlot pc).slotStride) cu →
      Chain ir k mem stop t pc ((ir.getSlot pc).maxCu + cu)

theorem Chain.lt_stop {ir : PackedIrProg} {k : SliceKind} {mem : Bool} {stop pc cu : Nat}
    {t : Tail} (c : Chain ir k mem stop t pc cu) : pc < stop := by
  cases c with
  | latch last _ _ => have := (ir.getSlot t.pc).slotStride_pos; omega
  | step lt _ _ _ => omega

theorem Chain.le_tail {ir : PackedIrProg} {k : SliceKind} {mem : Bool} {stop pc cu : Nat}
    {t : Tail} (c : Chain ir k mem stop t pc cu) : pc ≤ t.pc := by
  induction c with
  | latch _ _ _ => exact Nat.le_refl _
  | step _ _ _ _ ih => omega

theorem Chain.tail_end {ir : PackedIrProg} {k : SliceKind} {mem : Bool} {stop pc cu : Nat}
    {t : Tail} (c : Chain ir k mem stop t pc cu) :
    t.pc + (ir.getSlot t.pc).slotStride = stop ∧
      dest? t.pc (ir.getSlot t.pc) = some t.target ∧ (ir.getSlot t.pc).maxCu ≤ cu := by
  induction c with
  | latch last _ dest => exact ⟨last, dest, Nat.le_refl _⟩
  | step _ _ _ _ ih => exact ⟨ih.1, ih.2.1, by omega⟩

theorem Chain.visited {ir : PackedIrProg} {k : SliceKind} {mem : Bool} {stop pc cu : Nat}
    {t : Tail} (c : Chain ir k mem stop t pc cu) : Visited ir stop pc t.pc := by
  induction c with
  | latch _ _ _ => exact .head _
  | step lt _ _ _ ih => exact .next lt ih

/-- Every visited slot other than the latch is a supported operation. -/
theorem Chain.interior {ir : PackedIrProg} {k : SliceKind} {mem : Bool} {stop pc cu q : Nat}
    {t : Tail} (c : Chain ir k mem stop t pc cu) (visit : Visited ir stop pc q) :
    q ≤ t.pc ∧ preserves k (ir.getSlot q) = true ∧
      (q ≠ t.pc → supported mem (ir.getSlot q) = true) := by
  induction c with
  | latch last keep _ =>
    cases visit with
    | head => exact ⟨Nat.le_refl _, keep, fun ne => absurd rfl ne⟩
    | next lt _ => omega
  | step _ keep ok rest ih =>
    cases visit with
    | head => exact ⟨by have := rest.le_tail; omega, keep, fun _ => ok⟩
    | next _ v => exact ih v

theorem scan_chain {ir : PackedIrProg} {k : SliceKind} {mem : Bool} {stop n pc cu : Nat}
    {t : Tail} (ok : scan ir k mem stop n pc cu = some t) : Chain ir k mem stop t pc cu := by
  induction n generalizing pc cu with
  | zero => cases ok
  | succ n ih =>
    rw [scan] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i h
    obtain ⟨_, keep, fit⟩ := h
    split at ok
    · rename_i last
      split at ok <;> try contradiction
      rename_i all
      cases hd : dest? pc (ir.getSlot pc) with
      | none => rw [hd] at ok; cases ok
      | some d =>
        rw [hd] at ok
        cases ok
        have e : (ir.getSlot pc).maxCu = cu := by simpa using all
        rw [← e]
        exact Chain.latch last keep hd
    · split at ok <;> try contradiction
      rename_i sup
      have next := ih ok
      have e : (ir.getSlot pc).maxCu + (cu - (ir.getSlot pc).maxCu) = cu := by omega
      rw [← e]
      exact Chain.step next.lt_stop keep sup next

/-- A chain is exactly what `scan` accepts. -/
theorem chain_scan {ir : PackedIrProg} {k : SliceKind} {mem : Bool} {stop pc cu : Nat}
    {t : Tail} (c : Chain ir k mem stop t pc cu) :
    ∃ n, ∀ m, n ≤ m → scan ir k mem stop m pc cu = some t := by
  induction c with
  | latch last keep dest =>
    refine ⟨1, fun m le => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have lt : t.pc < stop := by have := (ir.getSlot t.pc).slotStride_pos; omega
    rw [scan]
    simp only [lt, keep, Nat.le_refl, and_self, ↓reduceIte, last, beq_self_eq_true, dest,
      Option.map_some]
  | @step pc cu lt keep ok rest ih =>
    obtain ⟨n, run⟩ := ih
    refine ⟨n + 1, fun m le => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have here : pc < stop := by omega
    rw [scan]
    simp only [here, keep, Nat.le_add_right, and_self, ↓reduceIte, Nat.ne_of_lt lt, ok,
      Nat.add_sub_cancel_left]
    exact run m (by omega)

#trjitt_verify_axioms scan_chain
#trjitt_verify_axioms chain_scan
#trjitt_verify_axioms Chain.interior

/-! ## Compute-unit and operation facts -/

theorem cu_sub_toInt (cu : Int64) (k : Nat) (fund : (k : Int) ≤ cu.toInt) :
    (cu - Int64.ofInt k).toInt = cu.toInt - k := by
  have hi := cu.toInt_lt
  have lo := cu.le_toInt
  rw [Int64.toInt_sub, Int64.toInt_ofInt_of_le (by omega) (by omega)]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem cu_pos {cu : Int64} (fund : 1 ≤ cu.toInt) : ¬ cu ≤ 0 := by
  intro le
  have := Int64.le_iff_toInt_le.mp le
  rw [Int64.toInt_zero] at this
  omega

theorem nop_cu (c : UInt8) : (IrOpView.nop c).maxCu = Nat.max 1 c.toNat := by
  show (if c == 0 then 1 else c.toNat) = Nat.max 1 c.toNat
  by_cases z : c = 0
  · subst z
    rfl
  · have ne : c.toNat ≠ 0 := fun e => z (UInt8.toNat_inj.mp e)
    rw [ite_eq_right (by simpa using z)]
    exact (Nat.max_eq_right (by omega)).symm

theorem evalAlu64_safe {a : AluOp} (safe : safeAlu a = true) (ver : Version) (i : Bool)
    (x y : UInt64) : ∃ v, evalAlu64 ver a i x y = some v := by
  cases a <;> first
    | exact absurd safe (by decide)
    | exact ⟨_, rfl⟩
    | (unfold evalAlu64; dsimp only; split <;> exact ⟨_, rfl⟩)

/-- `safeAlu` admits `hor64`, which has no 32-bit evaluation. -/
theorem evalAlu32_hor64 (ver : Version) (i : Bool) (x y : UInt64) :
    evalAlu32 ver .hor64 i x y = none := rfl

theorem evalAlu32_safe {a : AluOp} (safe : safeAlu a = true) (wide : a ≠ .hor64)
    (ver : Version) (i : Bool) (x y : UInt64) : ∃ v, evalAlu32 ver a i x y = some v := by
  cases a <;> first
    | exact absurd safe (by decide)
    | exact absurd rfl wide
    | exact ⟨_, rfl⟩
    | (unfold evalAlu32; dsimp only; split <;> exact ⟨_, rfl⟩)

theorem evalAlu64_ne_none {a : AluOp} (safe : safeAlu a = true) (ver : Version) (i : Bool)
    (x y : UInt64) : evalAlu64 ver a i x y ≠ none := by
  obtain ⟨v, e⟩ := evalAlu64_safe safe ver i x y
  rw [e]
  exact Option.some_ne_none v

theorem evalAlu32_ne_none {a : AluOp} (safe : safeAlu a = true) (wide : a ≠ .hor64)
    (ver : Version) (i : Bool) (x y : UInt64) : evalAlu32 ver a i x y ≠ none := by
  obtain ⟨v, e⟩ := evalAlu32_safe safe wide ver i x y
  rw [e]
  exact Option.some_ne_none v

theorem regBit_ne_zero {r : Reg} (lt : r.toNat < 11) : IrOpView.regBit r ≠ 0 := by
  have all : ∀ n : Fin 11, IrOpView.regBit (UInt8.ofNat n.val) ≠ 0 := by decide
  have := all ⟨r.toNat, lt⟩
  rwa [UInt8.ofNat_toNat] at this

/-- A write to `dst` leaves every register whose bit is clear of `dst`. -/
theorem getReg_setReg_clear {vm : VmState} {dst r : Reg} {v : UInt64} (lt : r.toNat < 11)
    (clear : IrOpView.regBit dst &&& IrOpView.regBit r = 0) :
    (vm.setReg dst v).getReg r = vm.getReg r := by
  apply vmState_getReg_setReg_ne
  intro e
  subst e
  rw [UInt16.and_self] at clear
  exact regBit_ne_zero lt clear

/-- The ALU half of a fused latch leaves every register its `defRegMask` is clear of: all of
    them for the test `and`, all but `dst` otherwise. -/
theorem fused_regs_clear {regs : Array UInt64} {a : AluOp} {dst r : Reg} {v : UInt64}
    (lt : r.toNat < 11)
    (clear : (if fusedWritesDst a = true then IrOpView.regBit dst else 0) &&& IrOpView.regBit r = 0) :
    (if fusedWritesDst a = true then regs.set! dst.toNat v else regs)[r.toNat]! = regs[r.toNat]! := by
  cases h : fusedWritesDst a
  · rfl
  · rw [h] at clear
    exact getReg_setReg_clear (vm := ⟨regs, 0, 0, #[], default, 0, 0, 0, .empty, .empty⟩) lt clear

/-! ## Production steps through one operation -/

theorem step_hot {ir : PackedIrProg} {sys : SyscallHandler} {s : PackedIrState}
    (fund : 1 ≤ s.vm.cu.toInt) (inb : s.vm.pc < ir.numSlots) (hot : s.coldMidBlock = false) :
    stepPackedIr ir sys s =
      stepOpView ir sys (ir.getSlot s.vm.pc) { s with coldMidBlock := false } false := by
  unfold stepPackedIr
  rw [ite_eq_right (cu_pos fund), ite_eq_right (Nat.not_le.mpr inb), hot]
  rfl

/-- One continuing production step at `s`. The operation's units are both
    its charge and its fuel. -/
structure Hop (ir : PackedIrProg) (sys : SyscallHandler) (s t : PackedIrState) : Prop where
  step : ((ir.getSlot s.vm.pc).maxCu = 1 ∧ stepPackedIr ir sys s = .cont t) ∨
    (2 ≤ (ir.getSlot s.vm.pc).maxCu ∧
      ∃ short, stepPackedIr ir sys s = .contSpan ((ir.getSlot s.vm.pc).maxCu - 1) t short)
  debit : t.vm.cu.toInt = s.vm.cu.toInt - (ir.getSlot s.vm.pc).maxCu
  hot : t.coldMidBlock = false
  frames : t.vm.frames = s.vm.frames
  layout : MemLayoutEq s.vm.mem t.vm.mem
  regs : ∀ r : Reg, r.toNat < 11 → written (ir.getSlot s.vm.pc) &&& IrOpView.regBit r = 0 →
    t.vm.getReg r = s.vm.getReg r

theorem Hop.of {ir : PackedIrProg} {sys : SyscallHandler} {s t : PackedIrState} {op : IrOpView}
    (here : ir.getSlot s.vm.pc = op)
    (step : (op.maxCu = 1 ∧ stepPackedIr ir sys s = .cont t) ∨
      (2 ≤ op.maxCu ∧ ∃ short, stepPackedIr ir sys s = .contSpan (op.maxCu - 1) t short))
    (debit : t.vm.cu.toInt = s.vm.cu.toInt - op.maxCu)
    (hot : t.coldMidBlock = false) (frames : t.vm.frames = s.vm.frames)
    (layout : MemLayoutEq s.vm.mem t.vm.mem)
    (regs : ∀ r : Reg, r.toNat < 11 → written op &&& IrOpView.regBit r = 0 →
      t.vm.getReg r = s.vm.getReg r) : Hop ir sys s t := by
  subst here
  exact ⟨step, debit, hot, frames, layout, regs⟩

theorem Hop.unit {ir : PackedIrProg} {sys : SyscallHandler} {s t : PackedIrState} {op : IrOpView}
    (here : ir.getSlot s.vm.pc = op) (one : op.maxCu = 1) (fund : 1 ≤ s.vm.cu.toInt)
    (step : stepPackedIr ir sys s = .cont t) (cu : t.vm.cu = s.vm.cu - 1)
    (hot : t.coldMidBlock = false) (frames : t.vm.frames = s.vm.frames)
    (layout : MemLayoutEq s.vm.mem t.vm.mem)
    (regs : ∀ r : Reg, r.toNat < 11 → written op &&& IrOpView.regBit r = 0 →
      t.vm.getReg r = s.vm.getReg r) : Hop ir sys s t :=
  Hop.of here (.inl ⟨one, step⟩) (by rw [cu, one]; exact cu_sub_toInt s.vm.cu 1 fund)
    hot frames layout regs

theorem Hop.run {ir : PackedIrProg} {sys : SyscallHandler} {s t : PackedIrState}
    (h : Hop ir sys s t) (rest : Nat) :
    packedSemantics.runState ir sys ((ir.getSlot s.vm.pc).maxCu + rest) s =
      packedSemantics.runState ir sys rest t := by
  rcases h.step with ⟨one, st⟩ | ⟨two, short, st⟩
  · rw [one, Nat.add_comm, PackedSemantics.runState]
    simp only [packedSemantics, st]
  · obtain ⟨n, hn⟩ : ∃ n, (ir.getSlot s.vm.pc).maxCu = n + 2 := ⟨_, (Nat.sub_add_cancel two).symm⟩
    rw [hn] at st ⊢
    rw [show n + 2 + rest = (n + 1 + rest) + 1 by omega, PackedSemantics.runState]
    simp only [packedSemantics, st]
    rw [ite_eq_left (by omega)]
    congr 1
    omega

/-- Operations whose guest step reads or writes memory. -/
def touchesMemory : IrOpView → Bool
  | .fastWinLoad .. | .fastWinStoreReg .. | .fastWinStoreImm ..
  | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastFrameStoreImm .. => true
  | _ => false

/-- A 32-bit `hor64`. The scan accepts it and `evalAlu32` rejects it. -/
def hor32 : IrOpView → Bool
  | .alu32Imm .hor64 .. | .alu32Reg .hor64 .. | .fusedCmpBranch true _ .hor64 .. => true
  | _ => false

/-- The ways a supported operation or a latch can stop the machine: an
    access violation at a memory operation, or `evalAlu32` rejecting `hor64`. -/
def Faults (op : IrOpView) (code : ExitCode) : Prop :=
  (code = .accessViolation ∧ touchesMemory op = true) ∨
    (code = .divByZeroOrOverflow ∧ hor32 op = true)

theorem execFastWinStore_layout {vm : VmState} {win : Option LiveWindow} {w : MemWidth}
    {base : Reg} {origOff : Int16} {delta : UInt16} {val : UInt64} {mem' : GuestMem}
    (h : execFastWinStore vm win w base origOff delta val = some mem') :
    MemLayoutEq vm.mem mem' := by
  unfold execFastWinStore at h
  split at h
  · split at h
    · cases h
      exact memLayoutEq_writeRegionBytes _ _ _ _ _
    · exact memLayoutEq_guestMem_store h
  · exact memLayoutEq_guestMem_store h

theorem winStore_layout {cfg : AgaveConfig} {c : Prop} [Decidable c] {m : GuestMem}
    {vm : VmState} {win : Option LiveWindow} {w : MemWidth} {base : Reg} {origOff : Int16}
    {delta : UInt16} {addr val : UInt64} {mem' : GuestMem}
    (h : (if c then m.storeWithCfg cfg w addr val
      else execFastWinStore vm win w base origOff delta val) = some mem')
    (same : vm.mem = m) : MemLayoutEq m mem' := by
  subst same
  split at h
  · exact memLayoutEq_guestMem_storeWithCfg h
  · exact execFastWinStore_layout h

/-- A funded supported operation continues to the next slot or faults. -/
theorem supported_step {ir : PackedIrProg} {sys : SyscallHandler} {s : PackedIrState}
    {mem : Bool} (hot : s.coldMidBlock = false) (inb : s.vm.pc < ir.numSlots)
    (ok : supported mem (ir.getSlot s.vm.pc) = true)
    (fund : ((ir.getSlot s.vm.pc).maxCu : Int) ≤ s.vm.cu.toInt) :
    (∃ t, Hop ir sys s t ∧ t.vm.pc = s.vm.pc + (ir.getSlot s.vm.pc).slotStride) ∨
    (∃ code vm, stepPackedIr ir sys s = .halt code vm ∧ vm.cu = s.vm.cu - 1 ∧
      vm.pc = s.vm.pc ∧ Faults (ir.getSlot s.vm.pc) code) := by
  have pos : 1 ≤ s.vm.cu.toInt := by
    have : 0 < (ir.getSlot s.vm.pc).maxCu := by
      cases e : ir.getSlot s.vm.pc <;> rw [e] at ok <;>
        first | exact absurd ok Bool.false_ne_true | exact Nat.one_pos | skip
      rw [nop_cu]
      exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
    omega
  have h := step_hot (sys := sys) pos inb hot
  generalize here : ir.getSlot s.vm.pc = op at ok fund h ⊢
  cases op with
  | nop c =>
    have cost := nop_cu c
    simp only [stepOpView, stepMacroFixed, stepMacroCond, Bool.false_and] at h
    have e : Nat.max 1 (Nat.max 1 c.toNat) = (IrOpView.nop c).maxCu := by
      rw [cost]
      exact Nat.max_eq_right (Nat.le_max_left _ _)
    rw [e, ← cost, ite_eq_right (by omega)] at h
    have ge : 1 ≤ (IrOpView.nop c).maxCu := by
      rw [cost]
      exact Nat.le_max_left _ _
    have debit := cu_sub_toInt s.vm.cu _ fund
    by_cases one : (IrOpView.nop c).maxCu ≤ 1
    · rw [ite_eq_left one] at h
      exact .inl ⟨_, Hop.of here (.inl ⟨by omega, h⟩) debit rfl rfl (memLayoutEq_refl _)
        (fun _ _ _ => rfl), rfl⟩
    · rw [ite_eq_right one] at h
      exact .inl ⟨_, Hop.of here (.inr ⟨by omega, _, h⟩) debit rfl rfl (memLayoutEq_refl _)
        (fun _ _ _ => rfl), rfl⟩
  | endian kind dst =>
    simp only [stepOpView, Bool.false_and] at h
    exact .inl ⟨_, Hop.unit here rfl pos h rfl rfl rfl (memLayoutEq_refl _)
      (fun r lt clear => getReg_setReg_clear lt clear), rfl⟩
  | lddw dst imm =>
    simp only [stepOpView, Bool.false_and] at h
    exact .inl ⟨_, Hop.unit here rfl pos h rfl rfl rfl (memLayoutEq_refl _)
      (fun r lt clear => getReg_setReg_clear lt clear), rfl⟩
  | alu64Imm a dst imm =>
    simp only [stepOpView, Bool.false_and] at h
    split at h
    · rename_i bad
      exact absurd bad (evalAlu64_ne_none (Bool.and_eq_true _ _ |>.mp ok).1 _ _ _ _)
    · exact .inl ⟨_, Hop.unit here rfl pos h rfl rfl rfl (memLayoutEq_refl _)
        (fun r lt clear => getReg_setReg_clear lt clear), rfl⟩
  | alu64Reg a dst src =>
    simp only [stepOpView, Bool.false_and] at h
    split at h
    · rename_i bad
      exact absurd bad (evalAlu64_ne_none ok _ _ _ _)
    · exact .inl ⟨_, Hop.unit here rfl pos h rfl rfl rfl (memLayoutEq_refl _)
        (fun r lt clear => getReg_setReg_clear lt clear), rfl⟩
  | alu32Imm a dst imm =>
    simp only [stepOpView, Bool.false_and] at h
    split at h
    · rename_i bad
      by_cases wide : a = .hor64
      · subst wide
        exact .inr ⟨_, _, h, rfl, rfl, .inr ⟨rfl, rfl⟩⟩
      · exact absurd bad (evalAlu32_ne_none ok wide _ _ _ _)
    · exact .inl ⟨_, Hop.unit here rfl pos h rfl rfl rfl (memLayoutEq_refl _)
        (fun r lt clear => getReg_setReg_clear lt clear), rfl⟩
  | alu32Reg a dst src =>
    simp only [stepOpView, Bool.false_and] at h
    split at h
    · rename_i bad
      by_cases wide : a = .hor64
      · subst wide
        exact .inr ⟨_, _, h, rfl, rfl, .inr ⟨rfl, rfl⟩⟩
      · exact absurd bad (evalAlu32_ne_none ok wide _ _ _ _)
    · exact .inl ⟨_, Hop.unit here rfl pos h rfl rfl rfl (memLayoutEq_refl _)
        (fun r lt clear => getReg_setReg_clear lt clear), rfl⟩
  | fastFrameLoad w dst off =>
    simp only [stepOpView, Bool.false_and] at h
    split at h
    · exact .inr ⟨_, _, h, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · exact .inl ⟨_, Hop.unit here rfl pos h rfl rfl rfl (memLayoutEq_refl _)
        (fun r lt clear => getReg_setReg_clear lt clear), rfl⟩
  | fastFrameStoreReg w src off =>
    simp only [stepOpView, Bool.false_and] at h
    split at h
    · exact .inr ⟨_, _, h, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · rename_i wrote
      exact .inl ⟨_, Hop.unit here rfl pos h rfl rfl rfl
        (memLayoutEq_guestMem_storeWithCfg wrote) (fun _ _ _ => rfl), rfl⟩
  | fastFrameStoreImm w off imm =>
    simp only [stepOpView, Bool.false_and] at h
    split at h
    · exact .inr ⟨_, _, h, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · rename_i wrote
      exact .inl ⟨_, Hop.unit here rfl pos h rfl rfl rfl
        (memLayoutEq_guestMem_storeWithCfg wrote) (fun _ _ _ => rfl), rfl⟩
  | fastWinLoad ws w dst base origOff delta =>
    simp only [stepOpView, Bool.false_and] at h
    split at h
    · exact .inr ⟨_, _, h, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · exact .inl ⟨_, Hop.unit here rfl pos h rfl rfl rfl (memLayoutEq_refl _)
        (fun r lt clear => getReg_setReg_clear lt clear), rfl⟩
  | fastWinStoreReg ws w base src origOff delta =>
    simp only [stepOpView, Bool.false_and] at h
    split at h
    · exact .inr ⟨_, _, h, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · rename_i wrote
      exact .inl ⟨_, Hop.unit here rfl pos h rfl rfl rfl
        (winStore_layout wrote rfl) (fun _ _ _ => rfl), rfl⟩
  | fastWinStoreImm ws w base origOff delta imm =>
    simp only [stepOpView, Bool.false_and] at h
    split at h
    · exact .inr ⟨_, _, h, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · rename_i wrote
      exact .inl ⟨_, Hop.unit here rfl pos h rfl rfl rfl
        (winStore_layout wrote rfl) (fun _ _ _ => rfl), rfl⟩
  | _ => exact absurd ok Bool.false_ne_true

theorem none_ne {α : Type} {x : α} (h : (none : Option α) = some x) : False := by
  cases h

theorem latch_cost {pc tgt : Nat} {op : IrOpView} (dest : dest? pc op = some tgt) :
    1 ≤ op.maxCu := by
  cases op <;> first | exact (none_ne dest).elim | exact Nat.le_refl 1 | exact Nat.le_succ 1

theorem ite_pc (c : Prop) [Decidable c] (a b : Nat) :
    (if c then a else b) = a ∨ (if c then a else b) = b := by
  split
  · exact .inl rfl
  · exact .inr rfl

/-- A funded latch continues to its target or to the next slot, through
    `clearWins`, leaving memory alone. Its `Hop` says which registers it keeps:
    all of them, except the destination of a writing fused latch. A fused latch
    with a 32-bit `hor64` faults instead. -/
theorem latch_step {ir : PackedIrProg} {sys : SyscallHandler} {s : PackedIrState} {tgt : Nat}
    (hot : s.coldMidBlock = false) (inb : s.vm.pc < ir.numSlots)
    (dest : dest? s.vm.pc (ir.getSlot s.vm.pc) = some tgt)
    (fund : ((ir.getSlot s.vm.pc).maxCu : Int) ≤ s.vm.cu.toInt) :
    (∃ t, Hop ir sys s t ∧
      (t.vm.pc = tgt ∨ t.vm.pc = s.vm.pc + (ir.getSlot s.vm.pc).slotStride) ∧
      t.win0 = none ∧ t.win1 = none ∧ t.vm.mem = s.vm.mem) ∨
    (∃ code vm, stepPackedIr ir sys s = .halt code vm ∧ vm.cu = s.vm.cu - 1 ∧
      vm.pc = s.vm.pc ∧ Faults (ir.getSlot s.vm.pc) code) := by
  have pos : 1 ≤ s.vm.cu.toInt := by
    have := latch_cost dest
    omega
  have h := step_hot (sys := sys) pos inb hot
  generalize here : ir.getSlot s.vm.pc = op at dest fund h ⊢
  cases op with
  | jcc64Imm cond dst off imm =>
    cases dest
    simp only [stepOpView, Bool.false_and] at h
    exact .inl ⟨_, Hop.unit here rfl pos h rfl rfl rfl (memLayoutEq_refl _) (fun _ _ _ => rfl),
      ite_pc _ _ _, rfl, rfl, rfl⟩
  | jcc64Reg cond dst src off =>
    cases dest
    simp only [stepOpView, Bool.false_and] at h
    exact .inl ⟨_, Hop.unit here rfl pos h rfl rfl rfl (memLayoutEq_refl _) (fun _ _ _ => rfl),
      ite_pc _ _ _, rfl, rfl, rfl⟩
  | jcc32Imm cond dst off imm =>
    cases dest
    simp only [stepOpView, Bool.false_and] at h
    exact .inl ⟨_, Hop.unit here rfl pos h rfl rfl rfl (memLayoutEq_refl _) (fun _ _ _ => rfl),
      ite_pc _ _ _, rfl, rfl, rfl⟩
  | jcc32Reg cond dst src off =>
    cases dest
    simp only [stepOpView, Bool.false_and] at h
    exact .inl ⟨_, Hop.unit here rfl pos h rfl rfl rfl (memLayoutEq_refl _) (fun _ _ _ => rfl),
      ite_pc _ _ _, rfl, rfl, rfl⟩
  | fusedCmpBranch is32 isImm a cond dst src off aluImm cmpImm =>
    have two : (2 : Int) ≤ s.vm.cu.toInt := fund
    have safe : safeAlu a = true := by
      cases sa : safeAlu a
      · simp [dest?, sa] at dest
      · rfl
    have tgtEq : jumpTargetPc (s.vm.pc + 1) off = tgt := by
      simpa [dest?, safe] using dest
    have one : (s.vm.cu - 1).toInt = s.vm.cu.toInt - 1 := cu_sub_toInt s.vm.cu 1 pos
    have left : ¬ (s.vm.cu - 1 ≤ 0) := cu_pos (by omega)
    have debit : (s.vm.cu - 1 - 1).toInt = s.vm.cu.toInt - (2 : Nat) := by
      have := cu_sub_toInt (s.vm.cu - 1) 1 (by omega)
      change (s.vm.cu - 1 - 1).toInt = _ at this
      omega
    subst tgtEq
    cases is32 <;>
      simp only [stepOpView, Bool.false_eq_true, ↓reduceIte] at h <;>
      split at h
    · rename_i bad
      exact absurd bad (evalAlu64_ne_none safe _ _ _ _)
    · rw [ite_eq_right left] at h
      exact .inl ⟨_, Hop.of here (.inr ⟨Nat.le_refl 2, _, h⟩) debit rfl rfl (memLayoutEq_refl _)
        (fun _ lt clear => fused_regs_clear lt clear), ite_pc _ _ _, rfl, rfl, rfl⟩
    · rename_i bad
      by_cases wide : a = .hor64
      · subst wide
        exact .inr ⟨_, _, h, rfl, rfl, .inr ⟨rfl, rfl⟩⟩
      · exact absurd bad (evalAlu32_ne_none safe wide _ _ _ _)
    · rw [ite_eq_right left] at h
      exact .inl ⟨_, Hop.of here (.inr ⟨Nat.le_refl 2, _, h⟩) debit rfl rfl (memLayoutEq_refl _)
        (fun _ lt clear => fused_regs_clear lt clear), ite_pc _ _ _, rfl, rfl, rfl⟩
  | _ => exact (none_ne dest).elim

/-! ## Bodies, passes and stops -/

/-- Consecutive continuing steps through straight-line slots whose
    operations satisfy `P`. The index is the total charge and the fuel. -/
inductive Body (ir : PackedIrProg) (sys : SyscallHandler) (P : IrOpView → Prop) :
    Nat → PackedIrState → PackedIrState → Prop
  | nil (s : PackedIrState) : Body ir sys P 0 s s
  | cons {n : Nat} {s t u : PackedIrState} : P (ir.getSlot s.vm.pc) → Hop ir sys s t →
      t.vm.pc = s.vm.pc + (ir.getSlot s.vm.pc).slotStride → Body ir sys P n t u →
      Body ir sys P ((ir.getSlot s.vm.pc).maxCu + n) s u

theorem Body.run {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {n : Nat}
    {s u : PackedIrState} (b : Body ir sys P n s u) (rest : Nat) :
    packedSemantics.runState ir sys (n + rest) s = packedSemantics.runState ir sys rest u := by
  induction b with
  | nil => rw [Nat.zero_add]
  | cons _ hop _ _ ih => rw [Nat.add_assoc, hop.run, ih]

theorem Body.debit {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {n : Nat}
    {s u : PackedIrState} (b : Body ir sys P n s u) : u.vm.cu.toInt = s.vm.cu.toInt - n := by
  induction b with
  | nil => simp
  | cons _ hop _ _ ih => rw [ih, hop.debit]; omega

theorem Body.hot {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {n : Nat}
    {s u : PackedIrState} (b : Body ir sys P n s u) (hot : s.coldMidBlock = false) :
    u.coldMidBlock = false := by
  induction b with
  | nil => exact hot
  | cons _ hop _ _ ih => exact ih hop.hot

theorem Body.frames {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {n : Nat}
    {s u : PackedIrState} (b : Body ir sys P n s u) : u.vm.frames = s.vm.frames := by
  induction b with
  | nil => rfl
  | cons _ hop _ _ ih => exact ih.trans hop.frames

theorem Body.layout {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {n : Nat}
    {s u : PackedIrState} (b : Body ir sys P n s u) : MemLayoutEq s.vm.mem u.vm.mem := by
  induction b with
  | nil => exact memLayoutEq_refl _
  | cons _ hop _ _ ih => exact memLayoutEq_trans hop.layout ih

theorem Body.pc_le {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {n : Nat}
    {s u : PackedIrState} (b : Body ir sys P n s u) : s.vm.pc ≤ u.vm.pc := by
  induction b with
  | nil => exact Nat.le_refl _
  | cons _ _ next _ ih => omega

/-- A register no body operation writes is unchanged. -/
theorem Body.regs {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {n : Nat}
    {s u : PackedIrState} (b : Body ir sys P n s u) {r : Reg} (lt : r.toNat < 11)
    (clear : ∀ op, P op → written op &&& IrOpView.regBit r = 0) :
    u.vm.getReg r = s.vm.getReg r := by
  induction b with
  | nil => rfl
  | cons p hop _ _ ih => exact ih.trans (hop.regs r lt (clear _ p))

theorem Body.mono {ir : PackedIrProg} {sys : SyscallHandler} {P Q : IrOpView → Prop} {n : Nat}
    {s u : PackedIrState} (b : Body ir sys P n s u) (imp : ∀ op, P op → Q op) :
    Body ir sys Q n s u := by
  induction b with
  | nil => exact .nil _
  | cons p hop next _ ih => exact .cons (imp _ p) hop next ih

/-- One whole iteration: `n` units of body, then the latch at `t.pc`. -/
structure Pass (ir : PackedIrProg) (sys : SyscallHandler) (P : IrOpView → Prop) (t : Tail)
    (cost : Nat) (a b : PackedIrState) : Prop where
  path : ∃ n m, Body ir sys P n a m ∧ m.vm.pc = t.pc ∧ Hop ir sys m b ∧
    n + (ir.getSlot t.pc).maxCu = cost ∧ b.vm.mem = m.vm.mem
  win0 : b.win0 = none
  win1 : b.win1 = none

theorem Pass.trip {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {t : Tail}
    {cost : Nat} {a b : PackedIrState} (p : Pass ir sys P t cost a b) :
    Trip packedSemantics ir sys cost cost a b := by
  obtain ⟨n, m, body, here, hop, sum, _⟩ := p.path
  rw [← here] at sum
  refine ⟨?_, fun rest => ?_⟩
  · rw [hop.debit, body.debit]
    omega
  · rw [← sum, Nat.add_assoc, body.run, hop.run]

theorem Pass.hot {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {t : Tail}
    {cost : Nat} {a b : PackedIrState} (p : Pass ir sys P t cost a b) :
    b.coldMidBlock = false := by
  obtain ⟨_, _, _, _, hop, _⟩ := p.path
  exact hop.hot

theorem Pass.frames {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {t : Tail}
    {cost : Nat} {a b : PackedIrState} (p : Pass ir sys P t cost a b) :
    b.vm.frames = a.vm.frames := by
  obtain ⟨_, _, body, _, hop, _⟩ := p.path
  exact hop.frames.trans body.frames

theorem Pass.layout {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {t : Tail}
    {cost : Nat} {a b : PackedIrState} (p : Pass ir sys P t cost a b) :
    MemLayoutEq a.vm.mem b.vm.mem := by
  obtain ⟨_, _, body, _, hop, _⟩ := p.path
  exact memLayoutEq_trans body.layout hop.layout

/-- A register that neither the body nor the latch writes comes out of the pass unchanged. -/
theorem Pass.regs {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {t : Tail}
    {cost : Nat} {a b : PackedIrState} (p : Pass ir sys P t cost a b) {r : Reg}
    (lt : r.toNat < 11) (clear : ∀ op, P op → written op &&& IrOpView.regBit r = 0)
    (latch : written (ir.getSlot t.pc) &&& IrOpView.regBit r = 0) :
    b.vm.getReg r = a.vm.getReg r := by
  obtain ⟨_, _, body, here, hop, _, _⟩ := p.path
  exact (hop.regs r lt (by rw [here]; exact latch)).trans (body.regs lt clear)

/-- An iteration that halts inside the block after `n` units of body. -/
def Stops (ir : PackedIrProg) (sys : SyscallHandler) (P : IrOpView → Prop) (n : Nat)
    (a : PackedIrState) (code : ExitCode) (vm : VmState) : Prop :=
  ∃ q, Body ir sys P n a q ∧ stepPackedIr ir sys q = .halt code vm ∧ vm.cu = q.vm.cu - 1 ∧
    vm.pc = q.vm.pc ∧ Faults (ir.getSlot q.vm.pc) code

theorem Stops.run {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {n : Nat}
    {a : PackedIrState} {code : ExitCode} {vm : VmState} (h : Stops ir sys P n a code vm)
    (rest : Nat) : packedSemantics.runState ir sys (n + (rest + 1)) a = .halt code vm := by
  obtain ⟨q, body, step, _⟩ := h
  rw [body.run, PackedSemantics.runState]
  simp only [packedSemantics, step]

/-- The faulting operation is charged one unit on top of the body. -/
theorem Stops.debit {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {n : Nat}
    {a : PackedIrState} {code : ExitCode} {vm : VmState} (h : Stops ir sys P n a code vm)
    (fund : (n : Int) + 1 ≤ a.vm.cu.toInt) : vm.cu.toInt = a.vm.cu.toInt - (n + 1 : Nat) := by
  obtain ⟨q, body, _, cu, _⟩ := h
  have := body.debit
  rw [cu, show (1 : Int64) = Int64.ofInt (1 : Nat) from rfl, cu_sub_toInt _ 1 (by omega)]
  omega

/-- What `scan` demands of an interior operation. -/
def Interior (k : SliceKind) (mem : Bool) (op : IrOpView) : Prop :=
  supported mem op = true ∧ preserves k op = true

/-- **One funded iteration.** From the head of a scanned chain with the
    chain's whole charge available, the production semantics either completes
    the pass, leaving through the latch target or the fallthrough, or halts
    at a faulting operation. -/
theorem Chain.run {ir : PackedIrProg} {k : SliceKind} {mem : Bool} {stop pc cu : Nat} {t : Tail}
    (c : Chain ir k mem stop t pc cu) (inside : stop ≤ ir.numSlots) (sys : SyscallHandler)
    {s : PackedIrState} (here : s.vm.pc = pc) (hot : s.coldMidBlock = false)
    (fund : (cu : Int) ≤ s.vm.cu.toInt) :
    (∃ b, Pass ir sys (Interior k mem) t cu s b ∧ (b.vm.pc = t.target ∨ b.vm.pc = stop)) ∨
    (∃ n code vm, n < cu ∧ Stops ir sys (Interior k mem) n s code vm) := by
  induction c generalizing s with
  | latch last _ dest =>
    have inb : s.vm.pc < ir.numSlots := by
      have := (ir.getSlot t.pc).slotStride_pos
      omega
    rw [← here] at dest fund last
    rcases latch_step (sys := sys) hot inb dest fund with
      ⟨b, hop, pcs, w0, w1, mems⟩ | ⟨code, vm, step, cu, pc, why⟩
    · refine .inl ⟨b, ⟨⟨0, s, .nil s, here, hop, by rw [← here, Nat.zero_add], mems⟩,
        w0, w1⟩, ?_⟩
      rw [last] at pcs
      exact pcs
    · refine .inr ⟨0, code, vm, ?_, s, .nil s, step, cu, pc, why⟩
      rw [← here]
      exact latch_cost dest
  | @step pc cu lt keep ok rest ih =>
    subst here
    have inb : s.vm.pc < ir.numSlots := by
      have := (ir.getSlot s.vm.pc).slotStride_pos
      omega
    rcases supported_step (sys := sys) hot inb ok (by omega) with
      ⟨m, hop, next⟩ | ⟨code, vm, step, cu', pc', why⟩
    · have fund' : (cu : Int) ≤ m.vm.cu.toInt := by rw [hop.debit]; omega
      rcases ih next hop.hot fund' with ⟨b, pass, out⟩ | ⟨n, code, vm, small, q, body, stop⟩
      · obtain ⟨n, mid, body, at', latch, sum, mems⟩ := pass.path
        exact .inl ⟨b, ⟨⟨_, mid, .cons ⟨ok, keep⟩ hop next body, at', latch,
          by omega, mems⟩, pass.win0, pass.win1⟩, out⟩
      · exact .inr ⟨_, code, vm, by omega, q, .cons ⟨ok, keep⟩ hop next body, stop⟩
    · have := rest.tail_end.2.2
      have := latch_cost rest.tail_end.2.1
      exact .inr ⟨0, code, vm, by omega, s, .nil s, step, cu', pc', why⟩

theorem Stops.code {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {n : Nat}
    {a : PackedIrState} {code : ExitCode} {vm : VmState} (h : Stops ir sys P n a code vm) :
    code = .accessViolation ∨ code = .divByZeroOrOverflow := by
  obtain ⟨_, _, _, _, _, why⟩ := h
  rcases why with ⟨c, _⟩ | ⟨c, _⟩
  · exact .inl c
  · exact .inr c

/-- **Guest trip construction.** One funded pass over what `scan` accepted
    is a `Trip` of the production semantics whose charge and fuel are both
    the scanned budget, ending at the latch target or the fallthrough with
    both windows cleared. Otherwise the run halts at a faulting operation
    after `m` units of body, charged `m + 1`. -/
theorem scan_trip {ir : PackedIrProg} {k : SliceKind} {mem : Bool} {stop n pc cu : Nat}
    {t : Tail} (ok : scan ir k mem stop n pc cu = some t) (inside : stop ≤ ir.numSlots)
    (sys : SyscallHandler) {a : PackedIrState} (here : a.vm.pc = pc)
    (hot : a.coldMidBlock = false) (fund : (cu : Int) ≤ a.vm.cu.toInt) :
    (∃ b, Trip packedSemantics ir sys cu cu a b ∧ (b.vm.pc = t.target ∨ b.vm.pc = stop) ∧
      b.coldMidBlock = false ∧ b.win0 = none ∧ b.win1 = none ∧ b.vm.frames = a.vm.frames ∧
      MemLayoutEq a.vm.mem b.vm.mem ∧ Pass ir sys (Interior k mem) t cu a b) ∨
    (∃ m code vm, m < cu ∧ Stops ir sys (Interior k mem) m a code vm ∧
      (code = .accessViolation ∨ code = .divByZeroOrOverflow) ∧
      vm.cu.toInt = a.vm.cu.toInt - ((m + 1 : Nat) : Int) ∧
      ∀ rest, packedSemantics.runState ir sys (m + (rest + 1)) a = .halt code vm) := by
  rcases (scan_chain ok).run inside sys here hot fund with
    ⟨b, pass, out⟩ | ⟨m, code, vm, small, halt⟩
  · exact .inl ⟨b, pass.trip, out, pass.hot, pass.win0, pass.win1, pass.frames, pass.layout,
      pass⟩
  · exact .inr ⟨m, code, vm, small, halt, halt.code, halt.debit (by omega), halt.run⟩

#trjitt_verify_axioms supported_step
#trjitt_verify_axioms latch_step
#trjitt_verify_axioms Pass.trip
#trjitt_verify_axioms Chain.run
#trjitt_verify_axioms scan_trip

/-! ## Running out of units inside the block -/

theorem supported_cost {mem : Bool} {op : IrOpView} (ok : supported mem op = true) :
    1 ≤ op.maxCu := by
  cases op <;> first | exact absurd ok Bool.false_ne_true | exact Nat.le_refl 1 | skip
  rw [nop_cu]
  exact Nat.le_max_left _ _

/-- Registers reported when a run starves at `op`. Every operation stops before it runs, except
    a writing fused latch holding exactly one unit: its ALU half has run and committed `dst`. -/
def starvedRegs (ver : Version) (op : IrOpView) (vm : VmState) : Array UInt64 :=
  match op with
  | .fusedCmpBranch is32 isImm a _ dst src _ aluImm _ =>
    match (if is32 then evalAlu32 ver a isImm (vm.getReg dst)
              (if isImm then sext32To64 aluImm else vm.getReg src)
           else evalAlu64 ver a isImm (vm.getReg dst)
              (if isImm then sext32To64 aluImm else vm.getReg src)) with
    | some v => if fusedWritesDst a = true ∧ vm.cu.toInt = 1 then (vm.setReg dst v).regs else vm.regs
    | none => vm.regs
  | _ => vm.regs

theorem starvedRegs_zero (ver : Version) (op : IrOpView) (vm : VmState) (z : vm.cu.toInt = 0) :
    starvedRegs ver op vm = vm.regs := by
  cases op <;> first | rfl | skip
  simp only [starvedRegs, z]
  split <;> simp

theorem starved_zero (vm : VmState) (z : vm.cu.toInt = 0) :
    ({ vm with cu := 0, pc := vm.pc + vm.cu.toInt.toNat } : VmState) = vm := by
  have zero : vm.cu = 0 := Int64.toInt_inj.mp (by rw [z, Int64.toInt_zero])
  cases vm
  dsimp only at zero
  subst zero
  rfl

/-- An operation the remaining units cannot pay for reports out-of-compute
    with no units left, the pc advanced by the units that were left, and the
    registers of `starvedRegs`. A fused 32-bit `hor64` with one unit faults
    before the meter is read. -/
theorem starve_step {ir : PackedIrProg} {sys : SyscallHandler} {s : PackedIrState} {mem : Bool}
    (hot : s.coldMidBlock = false) (inb : s.vm.pc < ir.numSlots)
    (ok : supported mem (ir.getSlot s.vm.pc) = true ∨
      ∃ tgt, dest? s.vm.pc (ir.getSlot s.vm.pc) = some tgt)
    (nonneg : 0 ≤ s.vm.cu.toInt) (low : s.vm.cu.toInt < (ir.getSlot s.vm.pc).maxCu) :
    (∀ fuel, s.vm.cu.toInt.toNat < fuel → packedSemantics.runState ir sys fuel s =
      .halt .outOfCompute { s.vm with
        regs := starvedRegs ir.version (ir.getSlot s.vm.pc) s.vm,
        cu := 0, pc := s.vm.pc + s.vm.cu.toInt.toNat }) ∨
    (∃ code vm, 1 ≤ s.vm.cu.toInt ∧ stepPackedIr ir sys s = .halt code vm ∧
      vm.cu = s.vm.cu - 1 ∧ vm.pc = s.vm.pc ∧ Faults (ir.getSlot s.vm.pc) code) := by
  by_cases z : s.vm.cu.toInt = 0
  · refine .inl fun fuel lt => ?_
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have le : s.vm.cu ≤ 0 := Int64.le_iff_toInt_le.mpr (by rw [z, Int64.toInt_zero]; exact Int.le_refl 0)
    rw [runState_cu_le_zero ir sys s le, starvedRegs_zero _ _ _ z]
    exact congrArg _ (starved_zero s.vm z).symm
  have pos : 1 ≤ s.vm.cu.toInt := by omega
  have h := step_hot (sys := sys) pos inb hot
  generalize here : ir.getSlot s.vm.pc = op at ok low h ⊢
  cases op with
  | nop c =>
    have cost := nop_cu c
    simp only [starvedRegs]
    simp only [stepOpView, stepMacroFixed, stepMacroCond, Bool.false_and] at h
    have e : Nat.max 1 (Nat.max 1 c.toNat) = (IrOpView.nop c).maxCu := by
      rw [cost]
      exact Nat.max_eq_right (Nat.le_max_left _ _)
    rw [e, ite_eq_left low] at h
    refine .inl fun fuel lt => ?_
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [PackedSemantics.runState]
    by_cases small : s.vm.cu.toInt.toNat ≤ 1
    · rw [ite_eq_left small] at h
      simp only [packedSemantics, h]
    · rw [ite_eq_right small] at h
      simp only [packedSemantics, h]
      rw [ite_eq_left (by omega)]
  | fusedCmpBranch is32 isImm a cond dst src off aluImm cmpImm =>
    have one : s.vm.cu.toInt = 1 := by
      have : s.vm.cu.toInt < (2 : Nat) := low
      omega
    have safe : safeAlu a = true := by
      rcases ok with o | ⟨tgt, d⟩
      · exact absurd o Bool.false_ne_true
      · cases sa : safeAlu a
        · simp [dest?, sa] at d
        · rfl
    have spent : s.vm.cu - 1 = 0 :=
      Int64.toInt_inj.mp (by
        rw [show (1 : Int64) = Int64.ofInt (1 : Nat) from rfl, cu_sub_toInt _ 1 (by omega), one]
        rfl)
    have gone : s.vm.cu - 1 ≤ 0 := by rw [spent]; exact Int64.le_refl 0
    have regsEq : ∀ v : UInt64,
        (if is32 = true then evalAlu32 ir.version a isImm (s.vm.getReg dst)
            (if isImm = true then sext32To64 aluImm else s.vm.getReg src)
          else evalAlu64 ir.version a isImm (s.vm.getReg dst)
            (if isImm = true then sext32To64 aluImm else s.vm.getReg src)) = some v →
        starvedRegs ir.version (.fusedCmpBranch is32 isImm a cond dst src off aluImm cmpImm) s.vm =
          if fusedWritesDst a = true then (s.vm.setReg dst v).regs else s.vm.regs := by
      intro v hv
      simp only [starvedRegs, hv, one, and_true]
    cases is32 <;>
      simp only [stepOpView, Bool.false_eq_true, ↓reduceIte] at h regsEq <;>
      split at h
    · rename_i bad
      exact absurd bad (evalAlu64_ne_none safe _ _ _ _)
    · rename_i v hv
      rw [ite_eq_left gone] at h
      refine .inl fun fuel lt => ?_
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [PackedSemantics.runState]
      simp only [packedSemantics, h, spent, one, regsEq v hv]
      rfl
    · rename_i bad
      by_cases wide : a = .hor64
      · subst wide
        exact .inr ⟨_, _, pos, h, rfl, rfl, .inr ⟨rfl, rfl⟩⟩
      · exact absurd bad (evalAlu32_ne_none safe wide _ _ _ _)
    · rename_i v hv
      rw [ite_eq_left gone] at h
      refine .inl fun fuel lt => ?_
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [PackedSemantics.runState]
      simp only [packedSemantics, h, spent, one, regsEq v hv]
      rfl
  | macroOp kind span cuT cuA r0 r1 r2 r3 arg0 arg1 =>
    rcases ok with o | ⟨tgt, d⟩
    · exact absurd o Bool.false_ne_true
    · exact (none_ne d).elim
  | _ =>
    have : s.vm.cu.toInt < (1 : Nat) := low
    omega

/-- A run that exhausts its units at an operation `q` of the block. -/
def Starves (ir : PackedIrProg) (sys : SyscallHandler) (P : IrOpView → Prop) (t : Tail)
    (a : PackedIrState) : Prop :=
  ∃ n q, Body ir sys P n a q ∧ q.vm.pc ≤ t.pc ∧ 0 ≤ q.vm.cu.toInt ∧
    q.vm.cu.toInt < (ir.getSlot q.vm.pc).maxCu ∧
    ∀ fuel, a.vm.cu.toInt.toNat < fuel → packedSemantics.runState ir sys fuel a =
      .halt .outOfCompute { q.vm with
        regs := starvedRegs ir.version (ir.getSlot q.vm.pc) q.vm,
        cu := 0, pc := q.vm.pc + q.vm.cu.toInt.toNat }

/-- **One underfunded iteration.** With fewer units than the chain charges,
    the run executes the funded prefix and then reports out-of-compute at the
    first operation it cannot pay for, unless an earlier operation faults. -/
theorem Chain.starve {ir : PackedIrProg} {k : SliceKind} {mem : Bool} {stop pc cu : Nat}
    {t : Tail} (c : Chain ir k mem stop t pc cu) (inside : stop ≤ ir.numSlots)
    (sys : SyscallHandler) {s : PackedIrState} (here : s.vm.pc = pc)
    (hot : s.coldMidBlock = false) (nonneg : 0 ≤ s.vm.cu.toInt) (low : s.vm.cu.toInt < cu) :
    Starves ir sys (Interior k mem) t s ∨
    (∃ (n : Nat) (code : ExitCode) (vm : VmState), (n : Int) < s.vm.cu.toInt ∧
      Stops ir sys (Interior k mem) n s code vm) := by
  induction c generalizing s with
  | latch last _ dest =>
    have inb : s.vm.pc < ir.numSlots := by
      have := (ir.getSlot t.pc).slotStride_pos
      omega
    rw [← here] at dest low
    rcases starve_step (sys := sys) (mem := mem) hot inb (.inr ⟨_, dest⟩) nonneg low with
      run | ⟨code, vm, pos, step, cu, pc, why⟩
    · exact .inl ⟨0, s, .nil s, Nat.le_of_eq here, nonneg, low, run⟩
    · exact .inr ⟨0, code, vm, by omega, s, .nil s, step, cu, pc, why⟩
  | @step pc cu lt keep ok rest ih =>
    subst here
    have inb : s.vm.pc < ir.numSlots := by
      have := (ir.getSlot s.vm.pc).slotStride_pos
      omega
    have reach : s.vm.pc ≤ t.pc := by
      have := rest.le_tail
      omega
    by_cases fund : ((ir.getSlot s.vm.pc).maxCu : Int) ≤ s.vm.cu.toInt
    · have one := supported_cost ok
      rcases supported_step (sys := sys) hot inb ok fund with
        ⟨m, hop, next⟩ | ⟨code, vm, step, cu', pc', why⟩
      · have debit := hop.debit
        rcases ih next hop.hot (by omega) (by omega) with
          ⟨n, q, body, bound, qpos, qlow, run⟩ | ⟨n, code, vm, small, q, body, stop⟩
        · refine .inl ⟨_, q, .cons ⟨ok, keep⟩ hop next body, bound, qpos, qlow,
            fun fuel big => ?_⟩
          rw [show fuel = (ir.getSlot s.vm.pc).maxCu + (fuel - (ir.getSlot s.vm.pc).maxCu) by
            omega, hop.run]
          exact run _ (by omega)
        · exact .inr ⟨_, code, vm, by omega, q, .cons ⟨ok, keep⟩ hop next body, stop⟩
      · exact .inr ⟨0, code, vm, by omega, s, .nil s, step, cu', pc', why⟩
    · rcases starve_step (sys := sys) hot inb (.inl ok) nonneg (by omega) with
        run | ⟨code, vm, pos, step, cu', pc', why⟩
      · exact .inl ⟨0, s, .nil s, reach, nonneg, by omega, run⟩
      · exact .inr ⟨0, code, vm, by omega, s, .nil s, step, cu', pc', why⟩

#trjitt_verify_axioms fused_regs_clear
#trjitt_verify_axioms starvedRegs_zero
#trjitt_verify_axioms starve_step
#trjitt_verify_axioms Chain.starve

/-! ## A probed window survives the iteration -/

def Guards : SliceKind → WindowGuardPlan → Prop
  | .plain, _ => False
  | .guarded1 a, g => g = a
  | .guarded2 a b, g => g = a ∨ g = b

theorem preserves_keeps {k : SliceKind} {op : IrOpView} {g : WindowGuardPlan}
    (kept : preserves k op = true) (guard : Guards k g) : keeps op g = true := by
  cases k with
  | plain => exact guard.elim
  | guarded1 a =>
    cases guard
    exact kept
  | guarded2 a b =>
    simp only [preserves, Bool.and_eq_true] at kept
    rcases guard with rfl | rfl
    · exact kept.1.2
    · exact kept.2

theorem keeps_base {op : IrOpView} {g : WindowGuardPlan} (kept : keeps op g = true) :
    g.baseReg.toNat < 11 ∧ written op &&& IrOpView.regBit g.baseReg = 0 := by
  simp only [keeps, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at kept
  exact ⟨by omega, kept.1.2⟩

/-- The probe reads only the region layout, which no store changes. -/
theorem checkWindow_layout {m m' : GuestMem} (same : MemLayoutEq m m') (base : Reg)
    (v : UInt64) (minOff : Int) (span : Nat) (wr : Bool) :
    checkWindow m' base v minOff span wr = checkWindow m base v minOff span wr := by
  rcases same with ⟨s1, s2, s3, i1, i2, i3, h1, h2, h3, r1, r2, _⟩
  unfold checkWindow MemRegion.offsetOf regionDisjoint
  simp only [s1, s2, s3, i1, i2, i3, h1, h2, h3, r1, r2]

/-- **Window persistence.** Across a continuing pass over a scanned chain
    the guard's base register and the region layout are unchanged, so a
    window valid before the pass is valid after it and the probe returns the
    same answer. This is what lets the probe sit outside the loop. -/
theorem Chain.window {ir : PackedIrProg} {sys : SyscallHandler} {k : SliceKind} {mem : Bool}
    {stop pc cu : Nat} {t : Tail} (c : Chain ir k mem stop t pc cu) {cost : Nat}
    {a b : PackedIrState} (p : Pass ir sys (Interior k mem) t cost a b) {g : WindowGuardPlan}
    (guard : Guards k g) :
    b.vm.getReg g.baseReg = a.vm.getReg g.baseReg ∧
    (∀ lw : LiveWindow, lw.baseReg = g.baseReg → WinValid a.vm lw → WinValid b.vm lw) ∧
    checkWindow b.vm.mem g.baseReg (b.vm.getReg g.baseReg) g.minOff.toInt g.span.toNat
        g.writable =
      checkWindow a.vm.mem g.baseReg (a.vm.getReg g.baseReg) g.minOff.toInt g.span.toNat
        g.writable := by
  have latch := keeps_base (preserves_keeps (c.interior c.visited).2.1 guard)
  have lt := latch.1
  have base : b.vm.getReg g.baseReg = a.vm.getReg g.baseReg :=
    p.regs lt (fun op inner => (keeps_base (preserves_keeps inner.2 guard)).2) latch.2
  refine ⟨base, fun lw eq valid => ?_, ?_⟩
  · exact winValid_of_memLayoutEq valid (by rw [eq]; exact base) p.layout
  · rw [base]
    exact checkWindow_layout p.layout _ _ _ _ _

#trjitt_verify_axioms checkWindow_layout
#trjitt_verify_axioms Chain.window

/-! ## What a selection established -/

theorem guard_bind {α : Type} {p : Prop} [Decidable p] {f : Unit → Option α} {x : α}
    (h : (guard p : Option Unit).bind f = some x) : p ∧ f () = some x := by
  by_cases hp : p
  · exact ⟨hp, by simpa [guard, hp] using h⟩
  · simp only [guard, hp, ↓reduceIte] at h
    exact (none_ne h).elim

/-- The header block of a selected loop. -/
structure Selected (ir : PackedIrProg) (b : MachBlock) (kind : SliceKind) (plan : Plan) :
    Prop where
  nonempty : b.startPc.toNat < b.endPc.toNat
  inside : b.endPc.toNat ≤ ir.numSlots
  costly : 0 < b.blockMaxCu
  small : b.blockMaxCu ≤ 0x1fffffff
  chain : Chain ir kind (guarded kind) b.endPc.toNat plan.first b.startPc.toNat
    b.blockMaxCu.toNat

/-- The second block of a two-block loop. It has no window operations,
    keeps the header's guards, and its latch returns to the header. -/
structure Paired (ir : PackedIrProg) (b : MachBlock) (kind : SliceKind)
    (child : Option MachBlock) (plan : Plan) (u : Tail) (c : MachBlock) : Prop where
  child : child = some c
  adjacent : c.startPc = b.endPc
  inside : c.endPc.toNat ≤ ir.numSlots
  costly : 0 < c.blockMaxCu
  chain : Chain ir kind false c.endPc.toNat u b.endPc.toNat c.blockMaxCu.toNat
  back : u.target = b.startPc.toNat
  checked : plan.unroll = false
  guarded : guarded kind = true

theorem select_spec {ir : PackedIrProg} {b : MachBlock} {kind : SliceKind}
    {child : Option MachBlock} {plan : Plan} (sel : select? ir b kind child = some plan) :
    Selected ir b kind plan ∧
    (plan.second = none → plan.first.target = b.startPc.toNat) ∧
    (∀ u, plan.second = some u → ∃ c, Paired ir b kind child plan u c) ∧
    (plan.unroll = true → plan.second = none) := by
  cases hg : guarded kind
  · simp [select?, hg] at sel
    obtain ⟨⟨⟨⟨len, inside⟩, costly⟩, small⟩, sel⟩ := guard_bind sel
    obtain ⟨-, sel⟩ := guard_bind sel
    obtain ⟨-, sel⟩ := guard_bind sel
    obtain ⟨t, sc, sel⟩ := Option.bind_eq_some_iff.mp sel
    have chain := scan_chain sc
    split at sel
    · rename_i back
      cases sel
      exact ⟨⟨by omega, inside, costly, small, by rw [hg]; exact chain⟩, fun _ => back,
        (fun u h => by cases h), fun _ => rfl⟩
    · obtain ⟨f, -⟩ := guard_bind sel
      exact f.elim
  · simp [select?, hg] at sel
    obtain ⟨⟨⟨⟨len, inside⟩, costly⟩, small⟩, sel⟩ := guard_bind sel
    obtain ⟨-, sel⟩ := guard_bind sel
    obtain ⟨-, sel⟩ := guard_bind sel
    obtain ⟨t, sc, sel⟩ := Option.bind_eq_some_iff.mp sel
    obtain ⟨-, sel⟩ := guard_bind sel
    have chain := scan_chain sc
    have header : Selected ir b kind ⟨t, plan.second, plan.unroll⟩ :=
      ⟨by omega, inside, costly, small, by rw [hg]; exact chain⟩
    split at sel
    · rename_i back
      cases sel
      exact ⟨header, fun _ => back, (fun u h => by cases h), fun _ => rfl⟩
    · obtain ⟨-, sel⟩ := guard_bind sel
      obtain ⟨c, hc, sel⟩ := Option.bind_eq_some_iff.mp sel
      obtain ⟨⟨⟨⟨⟨adj, cin⟩, ccost⟩, -⟩, -⟩, sel⟩ := guard_bind sel
      obtain ⟨u, sc2, sel⟩ := Option.bind_eq_some_iff.mp sel
      obtain ⟨back, sel⟩ := guard_bind sel
      cases sel
      refine ⟨header, ?_, ?_, ?_⟩
      · intro h
        cases h
      · intro u' h
        cases h
        exact ⟨c, hc, adj, cin, ccost, scan_chain sc2, back, rfl, hg⟩
      · intro h
        cases h

#trjitt_verify_axioms select_spec

/-! ## Batches of copies -/

/-- A pass from the loop head whose latch returns there, as a link for `Trips`. -/
def Taken (ir : PackedIrProg) (sys : SyscallHandler) (P : IrOpView → Prop) (t : Tail)
    (head cost : Nat) (f : Nat) (x y : PackedIrState) : Prop :=
  f = cost ∧ x.vm.pc = head ∧ x.coldMidBlock = false ∧ Pass ir sys P t cost x y ∧ y.vm.pc = head

theorem Taken.trip {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {t : Tail}
    {head cost : Nat} (f : Nat) (x y : PackedIrState) (h : Taken ir sys P t head cost f x y) :
    Trip packedSemantics ir sys cost f x y := by
  obtain ⟨rfl, _, _, pass, _⟩ := h
  exact pass.trip

theorem Trips.head {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {t : Tail}
    {head cost j f : Nat} {a e : PackedIrState} (run : Trips (Taken ir sys P t head cost) j f a e)
    (here : a.vm.pc = head) (hot : a.coldMidBlock = false) :
    e.vm.pc = head ∧ e.coldMidBlock = false ∧ f = j * cost := by
  induction run with
  | nil a => exact ⟨here, hot, (Nat.zero_mul _).symm⟩
  | cons link _ ih =>
    obtain ⟨rfl, _, _, pass, back⟩ := link
    obtain ⟨pc, cold, fuel⟩ := ih back pass.hot
    exact ⟨pc, cold, by rw [fuel, Nat.succ_mul, Nat.add_comm]⟩

/-- Guest view of a batch of `n` copies entered at the loop head: every
    latch is taken, or a copy leaves through its fallthrough, or a copy
    halts at a faulting operation. -/
inductive Batch (ir : PackedIrProg) (sys : SyscallHandler) (P : IrOpView → Prop) (t : Tail)
    (head stop cost n : Nat) (a : PackedIrState) : Prop
  | again {f : Nat} (e : PackedIrState) : Trips (Taken ir sys P t head cost) n f a e →
      Batch ir sys P t head stop cost n a
  | leave {j f : Nat} (d e : PackedIrState) : j < n →
      Trips (Taken ir sys P t head cost) j f a d → Pass ir sys P t cost d e → e.vm.pc = stop →
      Batch ir sys P t head stop cost n a
  | halt {j f m : Nat} (d : PackedIrState) (code : ExitCode) (vm : VmState) : j < n →
      Trips (Taken ir sys P t head cost) j f a d → m < cost → Stops ir sys P m d code vm →
      Batch ir sys P t head stop cost n a

/-- With `n` charges available at the head of a self-loop, the run is a
    batch of `n` copies and no copy needs a check of its own. -/
theorem Chain.batch {ir : PackedIrProg} {k : SliceKind} {mem : Bool} {stop pc cost : Nat}
    {t : Tail} (c : Chain ir k mem stop t pc cost) (inside : stop ≤ ir.numSlots)
    (sys : SyscallHandler) (back : t.target = pc) (n : Nat) {a : PackedIrState}
    (here : a.vm.pc = pc) (hot : a.coldMidBlock = false)
    (budget : ((n * cost : Nat) : Int) ≤ a.vm.cu.toInt) :
    Batch ir sys (Interior k mem) t pc stop cost n a := by
  induction n generalizing a with
  | zero => exact .again a (.nil a)
  | succ n ih =>
    rw [Nat.succ_mul] at budget
    rcases c.run inside sys here hot (by omega) with ⟨b, pass, out⟩ | ⟨m, code, vm, small, halt⟩
    · rcases out with taken | left
      · have debit := pass.trip.debit
        have link : Taken ir sys (Interior k mem) t pc cost cost a b :=
          ⟨rfl, here, hot, pass, taken.trans back⟩
        cases ih (taken.trans back) pass.hot (by omega) with
        | again e run => exact .again e (.cons link run)
        | leave d e lt run last out =>
          exact .leave d e (Nat.succ_lt_succ lt) (.cons link run) last out
        | halt d code vm lt run small halt =>
          exact .halt d code vm (Nat.succ_lt_succ lt) (.cons link run) small halt
      · exact .leave a b (Nat.succ_pos n) (.nil a) pass left
    · exact .halt a code vm (Nat.succ_pos n) (.nil a) small halt

/-- Every back edge of a batch re-enters after the probe, so the window
    probed before the first copy is the window every later copy uses. -/
theorem Chain.windows {ir : PackedIrProg} {sys : SyscallHandler} {k : SliceKind} {mem : Bool}
    {stop pc cu : Nat} {t : Tail} (c : Chain ir k mem stop t pc cu) {head cost j f : Nat}
    {a e : PackedIrState} (run : Trips (Taken ir sys (Interior k mem) t head cost) j f a e)
    {g : WindowGuardPlan} (guard : Guards k g) :
    e.vm.getReg g.baseReg = a.vm.getReg g.baseReg ∧
    (∀ lw : LiveWindow, lw.baseReg = g.baseReg → WinValid a.vm lw → WinValid e.vm lw) ∧
    checkWindow e.vm.mem g.baseReg (e.vm.getReg g.baseReg) g.minOff.toInt g.span.toNat
        g.writable =
      checkWindow a.vm.mem g.baseReg (a.vm.getReg g.baseReg) g.minOff.toInt g.span.toNat
        g.writable := by
  induction run with
  | nil a => exact ⟨rfl, fun _ _ valid => valid, rfl⟩
  | cons link _ ih =>
    obtain ⟨base, valid, probe⟩ := c.window link.2.2.2.1 guard
    obtain ⟨base', valid', probe'⟩ := ih
    exact ⟨base'.trans base, fun lw eq v => valid' lw eq (valid lw eq v), probe'.trans probe⟩

/-- The outcomes of one checked iteration: funded, it passes or faults;
    underfunded, it starves or faults. -/
structure Checked (ir : PackedIrProg) (sys : SyscallHandler) (P : IrOpView → Prop) (t : Tail)
    (stop cost : Nat) (a : PackedIrState) : Prop where
  funded : (cost : Int) ≤ a.vm.cu.toInt →
    (∃ e, Pass ir sys P t cost a e ∧ (e.vm.pc = t.target ∨ e.vm.pc = stop)) ∨
    (∃ n code vm, n < cost ∧ Stops ir sys P n a code vm)
  starved : 0 ≤ a.vm.cu.toInt → a.vm.cu.toInt < cost →
    Starves ir sys P t a ∨
    (∃ (n : Nat) (code : ExitCode) (vm : VmState), (n : Int) < a.vm.cu.toInt ∧
      Stops ir sys P n a code vm)

theorem Chain.checked {ir : PackedIrProg} {k : SliceKind} {mem : Bool} {stop pc cost : Nat}
    {t : Tail} (c : Chain ir k mem stop t pc cost) (inside : stop ≤ ir.numSlots)
    (sys : SyscallHandler) {a : PackedIrState} (here : a.vm.pc = pc)
    (hot : a.coldMidBlock = false) : Checked ir sys (Interior k mem) t stop cost a :=
  ⟨c.run inside sys here hot, c.starve inside sys here hot⟩

/-! ## The three emitted shapes -/

/-- **Unrolled superblock, guest side.** Past the four-trip threshold the
    run from the loop head is a batch of four copies. -/
theorem unrollLoopSuperblock_guest {ir : PackedIrProg} {b : MachBlock} {kind : SliceKind}
    {child : Option MachBlock} {plan : Plan} (sel : select? ir b kind child = some plan)
    (un : plan.unroll = true) (sys : SyscallHandler) {a : PackedIrState}
    (here : a.vm.pc = b.startPc.toNat) (hot : a.coldMidBlock = false)
    (budget : (threshold b.blockMaxCu).toNat ≤ a.vm.cu.toInt) :
    Batch ir sys (Interior kind (guarded kind)) plan.first b.startPc.toNat b.endPc.toNat
      b.blockMaxCu.toNat copies.length a := by
  obtain ⟨found, self, _, single⟩ := select_spec sel
  rw [(threshold_exact _ found.small).1] at budget
  exact found.chain.batch found.inside sys (self (single un)) _ here hot budget

/-- **Unrolled superblock.** `R i` relates the guest at the loop head to the
    host at the entry of copy `i`, after the threshold guard and before that
    copy's debit. Given a simulation of one copy for each way it can end, the
    host follows the guest through the batch: back to the head after four
    taken latches (`R 4`), out through the fallthrough of some copy (`Q`), or
    to a halt (`H`). No hypothesis asks a copy to check its own units: the
    threshold supplies `cost ≤ cu` at every copy. -/
theorem unrollLoopSuperblock_sound {σ : Type} {M : HostMachine σ} {ir : PackedIrProg}
    {b : MachBlock} {kind : SliceKind} {child : Option MachBlock} {plan : Plan}
    {sys : SyscallHandler} {a : PackedIrState}
    (sel : select? ir b kind child = some plan) (un : plan.unroll = true)
    (here : a.vm.pc = b.startPc.toNat) (hot : a.coldMidBlock = false)
    (budget : (threshold b.blockMaxCu).toNat ≤ a.vm.cu.toInt)
    (R : Nat → PackedIrState → σ → Prop) (Q : PackedIrState → σ → Prop)
    (H : ExitCode → VmState → σ → Prop)
    (again : ∀ i x y s, i < copies.length → x.vm.pc = b.startPc.toNat →
      x.coldMidBlock = false → (b.blockMaxCu.toNat : Int) ≤ x.vm.cu.toInt →
      Pass ir sys (Interior kind (guarded kind)) plan.first b.blockMaxCu.toNat x y →
      y.vm.pc = b.startPc.toNat → R i x s → ∃ k t, StepN M k s t ∧ R (i+1) y t)
    (leave : ∀ i x y s, i < copies.length → x.vm.pc = b.startPc.toNat →
      x.coldMidBlock = false → (b.blockMaxCu.toNat : Int) ≤ x.vm.cu.toInt →
      Pass ir sys (Interior kind (guarded kind)) plan.first b.blockMaxCu.toNat x y →
      y.vm.pc = b.endPc.toNat → R i x s → ∃ k t, StepN M k s t ∧ Q y t)
    (fault : ∀ i x m code vm s, i < copies.length → x.vm.pc = b.startPc.toNat →
      x.coldMidBlock = false → (b.blockMaxCu.toNat : Int) ≤ x.vm.cu.toInt →
      m < b.blockMaxCu.toNat → Stops ir sys (Interior kind (guarded kind)) m x code vm →
      R i x s → ∃ k t, StepN M k s t ∧ H code vm t)
    {s : σ} (start : R 0 a s) :
    (∃ e k t, StepN M k s t ∧ R copies.length e t ∧ e.vm.pc = b.startPc.toNat ∧
      e.coldMidBlock = false ∧
      Trip packedSemantics ir sys (copies.length * b.blockMaxCu.toNat)
        (copies.length * b.blockMaxCu.toNat) a e) ∨
    (∃ j e k t, j < copies.length ∧ StepN M k s t ∧ Q e t ∧ e.vm.pc = b.endPc.toNat ∧
      e.coldMidBlock = false ∧
      Trip packedSemantics ir sys ((j+1) * b.blockMaxCu.toNat) ((j+1) * b.blockMaxCu.toNat)
        a e) ∨
    (∃ j m code vm k t, j < copies.length ∧ m < b.blockMaxCu.toNat ∧ StepN M k s t ∧
      H code vm t ∧
      vm.cu.toInt = a.vm.cu.toInt - ((j * b.blockMaxCu.toNat + m + 1 : Nat) : Int) ∧
      ∀ rest, packedSemantics.runState ir sys (j * b.blockMaxCu.toNat + (m + (rest + 1))) a =
        .halt code vm) := by
  have small := (select_spec sel).1.small
  have one : ∀ i x y f s, i < copies.length →
      Taken ir sys (Interior kind (guarded kind)) plan.first b.startPc.toNat
        b.blockMaxCu.toNat f x y →
      (b.blockMaxCu.toNat : Int) ≤ x.vm.cu.toInt → R i x s →
      ∃ k t, StepN M k s t ∧ R (i+1) y t :=
    fun i x y _ s lt link fund r =>
      again i x y s lt link.2.1 link.2.2.1 fund link.2.2.2.1 link.2.2.2.2 r
  cases unrollLoopSuperblock_guest sel un sys here hot budget with
  | again e run =>
    obtain ⟨⟨k, t, steps, r⟩, _, _, _⟩ :=
      trips_sim small budget run (Nat.le_refl _) Taken.trip R one start
    obtain ⟨pc, cold, fuel⟩ := run.head here hot
    have whole := run.trip Taken.trip
    rw [fuel] at whole
    exact .inl ⟨e, k, t, steps, r, pc, cold, whole⟩
  | @leave j f d e lt run last out =>
    obtain ⟨⟨k, t, steps, r⟩, _, fund, _⟩ :=
      trips_sim small budget run (Nat.le_of_lt lt) Taken.trip R one start
    obtain ⟨pc, cold, fuel⟩ := run.head here hot
    have whole := run.trip Taken.trip
    rw [fuel] at whole
    obtain ⟨k', t', steps', q⟩ := leave j d e t lt pc cold (fund lt) last out r
    have final := last.trip
    refine .inr (.inl ⟨j, e, _, t', lt, steps.trans steps', q, out, last.hot, ?_, fun rest => ?_⟩)
    · rw [final.debit, whole.debit, Nat.succ_mul]
      omega
    · rw [Nat.succ_mul, Nat.add_assoc, whole.run, final.run]
  | @halt j f m d code vm lt run less stop =>
    obtain ⟨⟨k, t, steps, r⟩, _, fund, _⟩ :=
      trips_sim small budget run (Nat.le_of_lt lt) Taken.trip R one start
    obtain ⟨pc, cold, fuel⟩ := run.head here hot
    have whole := run.trip Taken.trip
    rw [fuel] at whole
    obtain ⟨k', t', steps', h⟩ := fault j d m code vm t lt pc cold (fund lt) less stop r
    have paid := stop.debit (by have := fund lt; omega)
    refine .inr (.inr ⟨j, m, code, vm, _, t', lt, less, steps.trans steps', h, ?_, fun rest => ?_⟩)
    · rw [paid, whole.debit]
      omega
    · rw [whole.run, stop.run]

/-- **Checked iteration.** A selected self-loop entered through its debit:
    the scalar remainder of an unrolled loop, and every iteration of a loop
    that is not unrolled. -/
theorem checkedLoopSuperblock_guest {ir : PackedIrProg} {b : MachBlock} {kind : SliceKind}
    {child : Option MachBlock} {plan : Plan} (sel : select? ir b kind child = some plan)
    (single : plan.second = none) (sys : SyscallHandler) {a : PackedIrState}
    (here : a.vm.pc = b.startPc.toNat) (hot : a.coldMidBlock = false) :
    plan.first.target = b.startPc.toNat ∧
    Checked ir sys (Interior kind (guarded kind)) plan.first b.endPc.toNat b.blockMaxCu.toNat
      a := by
  obtain ⟨found, self, _, _⟩ := select_spec sel
  exact ⟨self single, found.chain.checked found.inside sys here hot⟩

/-- **Two-block loop.** The header is a checked iteration whose latch may
    leave. Its fallthrough enters the private copy of the child, a second
    checked iteration with the child's own charge whose latch returns to the
    header. -/
theorem pairLoopSuperblock_guest {ir : PackedIrProg} {b : MachBlock} {kind : SliceKind}
    {child : Option MachBlock} {plan : Plan} {u : Tail}
    (sel : select? ir b kind child = some plan) (pair : plan.second = some u)
    (sys : SyscallHandler) {a : PackedIrState} (here : a.vm.pc = b.startPc.toNat)
    (hot : a.coldMidBlock = false) :
    ∃ c, Paired ir b kind child plan u c ∧
      Checked ir sys (Interior kind (guarded kind)) plan.first b.endPc.toNat
        b.blockMaxCu.toNat a ∧
      ∀ m, Pass ir sys (Interior kind (guarded kind)) plan.first b.blockMaxCu.toNat a m →
        m.vm.pc = b.endPc.toNat →
        Checked ir sys (Interior kind false) u c.endPc.toNat c.blockMaxCu.toNat m := by
  obtain ⟨found, _, second, _⟩ := select_spec sel
  obtain ⟨c, paired⟩ := second u pair
  exact ⟨c, paired, found.chain.checked found.inside sys here hot,
    fun m pass at' => paired.chain.checked paired.inside sys at' pass.hot⟩

#trjitt_verify_axioms Chain.batch
#trjitt_verify_axioms Chain.windows
#trjitt_verify_axioms unrollLoopSuperblock_guest
#trjitt_verify_axioms unrollLoopSuperblock_sound
#trjitt_verify_axioms checkedLoopSuperblock_guest
#trjitt_verify_axioms pairLoopSuperblock_guest

/-! ## The simulation hypotheses are satisfiable -/

/-- The guest as its own host: one production step that continues. -/
def guestMachine (ir : PackedIrProg) (sys : SyscallHandler) : HostMachine PackedIrState where
  step s t := stepPackedIr ir sys s = .cont t ∨ ∃ d short, stepPackedIr ir sys s = .contSpan d t short

theorem Hop.guest {ir : PackedIrProg} {sys : SyscallHandler} {s t : PackedIrState}
    (h : Hop ir sys s t) : StepN (guestMachine ir sys) 1 s t := by
  refine .succ ?_ (.zero t)
  rcases h.step with ⟨_, st⟩ | ⟨_, short, st⟩
  · exact .inl st
  · exact .inr ⟨_, short, st⟩

theorem Body.guest {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {n : Nat}
    {s u : PackedIrState} (b : Body ir sys P n s u) : ∃ k, StepN (guestMachine ir sys) k s u := by
  induction b with
  | nil s => exact ⟨0, .zero s⟩
  | cons _ hop _ _ ih =>
    obtain ⟨k, rest⟩ := ih
    exact ⟨_, hop.guest.trans rest⟩

theorem Pass.guest {ir : PackedIrProg} {sys : SyscallHandler} {P : IrOpView → Prop} {t : Tail}
    {cost : Nat} {a b : PackedIrState} (p : Pass ir sys P t cost a b) :
    ∃ k, StepN (guestMachine ir sys) k a b := by
  obtain ⟨_, _, body, _, hop, _⟩ := p.path
  obtain ⟨k, steps⟩ := body.guest
  exact ⟨_, steps.trans hop.guest⟩

/-- `unrollLoopSuperblock_sound` with the guest simulating itself. Every
    simulation hypothesis is discharged, so they are jointly satisfiable. -/
theorem unrollLoopSuperblock_self {ir : PackedIrProg} {b : MachBlock} {kind : SliceKind}
    {child : Option MachBlock} {plan : Plan} {sys : SyscallHandler} {a : PackedIrState}
    (sel : select? ir b kind child = some plan) (un : plan.unroll = true)
    (here : a.vm.pc = b.startPc.toNat) (hot : a.coldMidBlock = false)
    (budget : (threshold b.blockMaxCu).toNat ≤ a.vm.cu.toInt) :
    (∃ e k, StepN (guestMachine ir sys) k a e ∧ e.vm.pc = b.startPc.toNat ∧
      e.coldMidBlock = false ∧
      Trip packedSemantics ir sys (copies.length * b.blockMaxCu.toNat)
        (copies.length * b.blockMaxCu.toNat) a e) ∨
    (∃ j e k, j < copies.length ∧ StepN (guestMachine ir sys) k a e ∧
      e.vm.pc = b.endPc.toNat ∧ e.coldMidBlock = false ∧
      Trip packedSemantics ir sys ((j+1) * b.blockMaxCu.toNat) ((j+1) * b.blockMaxCu.toNat)
        a e) ∨
    (∃ j m code vm k q, j < copies.length ∧ m < b.blockMaxCu.toNat ∧
      StepN (guestMachine ir sys) k a q ∧ stepPackedIr ir sys q = .halt code vm ∧
      (code = .accessViolation ∨ code = .divByZeroOrOverflow) ∧
      vm.cu.toInt = a.vm.cu.toInt - ((j * b.blockMaxCu.toNat + m + 1 : Nat) : Int) ∧
      ∀ rest, packedSemantics.runState ir sys (j * b.blockMaxCu.toNat + (m + (rest + 1))) a =
        .halt code vm) := by
  rcases unrollLoopSuperblock_sound (M := guestMachine ir sys) sel un here hot budget
      (fun _ x s => s = x) (fun e s => s = e)
      (fun code vm s => stepPackedIr ir sys s = .halt code vm ∧
        (code = .accessViolation ∨ code = .divByZeroOrOverflow))
      (fun i x y s _ _ _ _ pass _ r => by
        subst r
        obtain ⟨k, steps⟩ := pass.guest
        exact ⟨k, y, steps, rfl⟩)
      (fun i x y s _ _ _ _ pass _ r => by
        subst r
        obtain ⟨k, steps⟩ := pass.guest
        exact ⟨k, y, steps, rfl⟩)
      (fun i x m code vm s _ _ _ _ _ stop r => by
        subst r
        have why := stop.code
        obtain ⟨q, body, step, _⟩ := stop
        obtain ⟨k, steps⟩ := body.guest
        exact ⟨k, q, steps, step, why⟩)
      rfl with
    ⟨e, k, t, steps, r, pc, cold, trip⟩ | ⟨j, e, k, t, lt, steps, r, pc, cold, trip⟩ |
    ⟨j, m, code, vm, k, t, lt, less, steps, ⟨step, why⟩, cu, run⟩
  · subst r
    exact .inl ⟨_, k, steps, pc, cold, trip⟩
  · subst r
    exact .inr (.inl ⟨j, _, k, lt, steps, pc, cold, trip⟩)
  · exact .inr (.inr ⟨j, m, code, vm, k, t, lt, less, steps, step, why, cu, run⟩)

#trjitt_verify_axioms unrollLoopSuperblock_self

#trjitt_verify_axioms evalAlu64_safe
#trjitt_verify_axioms evalAlu32_safe
#trjitt_verify_axioms evalAlu32_hor64

end Trjitt.Backend.LoopSuperblock
