import Trjitt.Backend.X64ColdBroke
import Trjitt.Backend.X64WindowGuard

/-!
# Which programs the simulation covers, as a computation

`coverB` decides, from the program and its plan, everything `compiledSim` asks of the blocks: their slots, and
how their underfunded entries run. `covered_of_check` is its soundness.
-/

namespace Trjitt.Backend.X64CoverCheck

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64SliceSim Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.FrameGuest Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64Emit Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64OpSimFused
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64RunSlots Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64ColdBroke
open Trjitt.Backend.X64OpSimAluAll Trjitt.Backend.X64OpSimDivMacro Trjitt.Backend.ColdOp
open Trjitt.Backend.X64SingletonSim Trjitt.Backend.X64SingletonExit Trjitt.Backend.X64ReturnSites

/-! ## Slots -/

/-- An eight-byte frame access the vector plan leaves in memory. -/
def frameHomeB (xmm : X64Xmm.Plan) (pc : Nat) : MemWidth → Bool
  | .b8 => (X64Xmm.hint xmm pc).frame == 0
  | _ => true

/-- `SlotOk`, given that the operands are admissible. -/
def slotB (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (pc : Nat) : IrOpView → Bool
  | .alu64Imm _ d _ => wregOk d
  | .alu64Reg .. | .alu32Imm .. | .alu32Reg .. | .endian .. | .lddw .. | .ldx .. | .stx .. | .stImm .. | .ja ..
  | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .fusedCmpBranch .. | .nop _ | .checkedWindow ..
  | .empty | .callImm _ | .callSyscall _ | .callReg _ | .exit => true
  | .frameBump _ => !fast
  | .fastFrameLoad w _ off | .fastFrameStoreReg w _ off => fast && frameFits F w off && frameHomeB xmm pc w
  | .fastFrameStoreImm w off _ => fast && frameFits F w off
  | _ => false

theorem fin_reg {d : Sbpf.Reg} (h : wregOk d = true) : ∃ f : Fin 10, d = f.val.toUInt8 := by
  have h' : d.toNat < 10 := by simpa [wregOk] using h
  exact ⟨⟨d.toNat, h'⟩, UInt8.toNat_inj.mp (by simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show d.toNat < 256 by omega)])⟩

theorem frameHome_of {xmm : X64Xmm.Plan} {pc : Nat} {w : MemWidth} (h : frameHomeB xmm pc w = true) (d : Sbpf.Reg) (off : Int16) :
    FrameHome xmm pc (.fastFrameLoad w d off) ∧ FrameHome xmm pc (.fastFrameStoreReg w d off) := by
  cases w with
  | b8 => exact ⟨beq_iff_eq.mp h, beq_iff_eq.mp h⟩
  | _ => exact ⟨trivial, trivial⟩

theorem slotB_sound {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {ver : Version} {n pc : Nat} {op : IrOpView}
    (hw : op.operandOk ver n pc = true) (h : slotB fast F xmm pc op = true) : SlotOk fast F xmm pc op := by
  have lt11 : ∀ {r : Sbpf.Reg}, rregOk r = true → r.toNat < 11 := fun h => by simpa [rregOk] using h
  cases op with
  | alu64Imm op d imm =>
    obtain ⟨f, rfl⟩ := fin_reg h
    rcases aluView_cases (w32 := false) (isImm := true) (op := op) rfl f 0 imm with ⟨_, r⟩ | ⟨_, r⟩
    · exact .op (.run (.alu r (fun _ h => by cases h)) trivial)
    · exact .op (.run (.div r (fun _ h => by cases h)) trivial)
  | alu32Imm op d imm =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1
    rcases aluView_cases (w32 := true) (isImm := true) (op := op) hw.2 f 0 imm with ⟨_, r⟩ | ⟨_, r⟩
    · exact .op (.run (.alu r (fun _ h => by cases h)) trivial)
    · exact .op (.run (.div r (fun _ h => by cases h)) trivial)
  | alu64Reg op d src =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1.1
    rcases aluView_cases (w32 := false) (isImm := false) (op := op) hw.2 f src 0 with ⟨_, r⟩ | ⟨_, r⟩
    · exact .op (.run (.alu r (fun _ h => by cases h; exact lt11 hw.1.2)) trivial)
    · exact .op (.run (.div r (fun _ h => by cases h; exact lt11 hw.1.2)) trivial)
  | alu32Reg op d src =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1.1
    rcases aluView_cases (w32 := true) (isImm := false) (op := op) hw.2 f src 0 with ⟨_, r⟩ | ⟨_, r⟩
    · exact .op (.run (.alu r (fun _ h => by cases h; exact lt11 hw.1.2)) trivial)
    · exact .op (.run (.div r (fun _ h => by cases h; exact lt11 hw.1.2)) trivial)
  | endian k d =>
    obtain ⟨f, rfl⟩ := fin_reg hw
    exact .op (.run (.alu (.endian k f) (fun _ h => by cases h)) trivial)
  | lddw d imm =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1
    exact .op (.run (.alu (.lddw f imm) (fun _ h => by cases h)) trivial)
  | ldx w d src off =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1
    exact .op (.run (.ldx w f src off (lt11 hw.2)) trivial)
  | stx w d src off =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    exact .op (.run (.stx w d src off (lt11 hw.1) (lt11 hw.2)) trivial)
  | stImm w d off imm => exact .op (.run (.stImm w d off imm (lt11 hw)) trivial)
  | ja off => exact .op (.ja off)
  | jcc64Imm c d off imm =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    exact .op (.jcc (.imm64 c d off imm (lt11 hw.1)))
  | jcc32Imm c d off imm =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    exact .op (.jcc (.imm32 c d off imm (lt11 hw.1)))
  | jcc64Reg c d src off =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    exact .op (.jcc (.reg64 c d src off (lt11 hw.1.1) (lt11 hw.1.2)))
  | jcc32Reg c d src off =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    exact .op (.jcc (.reg32 c d src off (lt11 hw.1.1) (lt11 hw.1.2)))
  | fusedCmpBranch w32 isImm op cond d src off a c =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩ := hw
    obtain ⟨f, rfl⟩ := fin_reg h1
    exact .op (.fused w32 isImm op cond f src off a c h3 fun hi => lt11 (by rw [hi] at h2; exact h2))
  | nop c => exact .nop c
  | checkedWindow ws wr base mo span =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    have h2 : ws.toNat < 2 := by simpa [winSlotOk] using hw.1
    refine .window ws wr base mo span ?_
    rcases (by omega : ws.toNat = 0 ∨ ws.toNat = 1) with h | h
    · exact .inl (UInt8.toNat_inj.mp h)
    · exact .inr (UInt8.toNat_inj.mp h)
  | empty => exact .empty
  | callImm t => exact .call t
  | callSyscall hash => exact .syscall hash
  | exit => exact .exit
  | callReg r => exact .callReg r
  | frameBump d => exact .bump d (by simpa [slotB] using h)
  | fastFrameLoad w d off =>
    simp only [slotB, Bool.and_eq_true] at h
    obtain ⟨f, rfl⟩ := fin_reg hw
    exact .op (.run (.frameLoad w f off h.1.1 h.1.2) (frameHome_of h.2 _ off).1)
  | fastFrameStoreReg w src off =>
    simp only [slotB, Bool.and_eq_true] at h
    exact .op (.run (.frameStoreReg w src off (lt11 hw) h.1.1 h.1.2) (frameHome_of h.2 _ off).2)
  | fastFrameStoreImm w off imm =>
    simp only [slotB, Bool.and_eq_true] at h
    exact .op (.run (.frameStoreImm w off imm h.1 h.2) trivial)
  | _ => cases h

/-! ## Blocks -/

/-- Every slot the walk from `pc` meets in front of `e` passes `P`. -/
def walkAll (ir : PackedIrProg) (P : Nat → IrOpView → Bool) (e : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, pc => if e ≤ pc then true else P pc (ir.getSlot pc) && walkAll ir P e n (pc + (ir.getSlot pc).slotStride)

theorem walkAll_sound {ir : PackedIrProg} {P : Nat → IrOpView → Bool} {e : Nat} : ∀ (n pc : Nat), walkAll ir P e n pc = true →
    ∀ q, Strides ir pc q → q < e → P q (ir.getSlot q) = true
  | 0, _, h => by cases h
  | n + 1, pc, h => fun q hs hq => by
    unfold walkAll at h
    have hle := hs.le
    rw [ite_eq_right (by omega)] at h
    simp only [Bool.and_eq_true] at h
    cases hs with
    | refl => exact h.1
    | step hs => exact walkAll_sound n _ h.2 q hs hq

/-- The slots `[pc, pc + n)` pass `P`. -/
def rangeAll (ir : PackedIrProg) (P : IrOpView → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc => P (ir.getSlot pc) && rangeAll ir P n (pc + 1)

theorem rangeAll_sound {ir : PackedIrProg} {P : IrOpView → Bool} : ∀ (n pc : Nat), rangeAll ir P n pc = true →
    ∀ q, pc ≤ q → q < pc + n → P (ir.getSlot q) = true
  | 0, _, _ => fun q h1 h2 => by omega
  | n + 1, pc, h => fun q h1 h2 => by
    simp only [rangeAll, Bool.and_eq_true] at h
    by_cases hq : q = pc
    · rw [hq]; exact h.1
    · exact rangeAll_sound n _ h.2 q (by omega) (by omega)

/-- The walk from `pc` lands on `e`, and every slot it meets passes `P`. -/
def walkTo (ir : PackedIrProg) (P : Nat → IrOpView → Bool) (e : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, pc => if pc = e then true else decide (pc < e) && (P pc (ir.getSlot pc) && walkTo ir P e n (pc + (ir.getSlot pc).slotStride))

theorem walkTo_sound {ir : PackedIrProg} {P : Nat → IrOpView → Bool} {e : Nat} : ∀ (n pc : Nat), walkTo ir P e n pc = true →
    Strides ir pc e ∧ ∀ q, Strides ir pc q → q < e → P q (ir.getSlot q) = true
  | 0, _, h => by cases h
  | n + 1, pc, h => by
    unfold walkTo at h
    by_cases he : pc = e
    · subst he
      exact ⟨.refl _, fun q hq hlt => by have := hq.le; omega⟩
    · rw [ite_eq_right he] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := walkTo_sound n _ h.2.2
      refine ⟨.step h1, fun q hq hlt => ?_⟩
      cases hq with
      | refl => exact h.2.1
      | step hq => exact h2 q hq hlt

/-- What the slots of the walk from `pc` to `e` cost. -/
def costTo (ir : PackedIrProg) (e : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, pc => if pc < e then (ir.getSlot pc).maxCu + costTo ir e n (pc + (ir.getSlot pc).slotStride) else 0

theorem costTo_eq {ir : PackedIrProg} {e : Nat} : ∀ (n pc : Nat), e - pc < n → costTo ir e n pc = blockCuSum ir pc e
  | 0, _, h => by omega
  | n + 1, pc, h => by
    unfold costTo
    by_cases hlt : pc < e
    · have hp := (ir.getSlot pc).slotStride_pos
      rw [ite_eq_left hlt, blockCuSum_of_lt ir hlt, costTo_eq n _ (by omega)]
    · rw [ite_eq_right hlt, blockCuSum_of_ge ir (Nat.le_of_not_lt hlt)]

/-- The access of a lone slice behind guard `g`. -/
def loneOpB (g : WindowGuardPlan) : IrOpView → Bool
  | .fastWinLoad ws w d base off delta =>
    ws == 0 && delta == 0 && wregOk d && rregOk base && g.baseReg == base && g.minOff == Int32.ofInt off.toInt &&
      g.span == w.bytes.toUInt32 && !g.writable
  | .fastWinStoreReg ws w base src off delta =>
    ws == 0 && delta == 0 && rregOk src && rregOk base && g.baseReg == base && g.minOff == Int32.ofInt off.toInt &&
      g.span == w.bytes.toUInt32 && g.writable
  | .fastWinStoreImm ws w base off delta _ =>
    ws == 0 && delta == 0 && rregOk base && g.baseReg == base && g.minOff == Int32.ofInt off.toInt &&
      g.span == w.bytes.toUInt32 && g.writable
  | _ => false

theorem loneOpB_sound {g : WindowGuardPlan} {op : IrOpView} (h : loneOpB g op = true) : ∃ out, LoneOp g op out := by
  have lt11 : ∀ {r : Sbpf.Reg}, rregOk r = true → r.toNat < 11 := fun h => by simpa [rregOk] using h
  cases op with
  | fastWinLoad ws w d base off delta =>
    simp only [loneOpB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    obtain ⟨f, rfl⟩ := fin_reg h3
    exact ⟨_, .load w f base off (lt11 h4) ⟨h5, h6, h7, h8⟩⟩
  | fastWinStoreReg ws w base src off delta =>
    simp only [loneOpB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    exact ⟨_, .storeReg w base src off (lt11 h4) (lt11 h3) ⟨h5, h6, h7, h8⟩⟩
  | fastWinStoreImm ws w base off delta imm =>
    simp only [loneOpB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    exact ⟨_, .storeImm w base off imm (lt11 h4) ⟨h5, h6, h7, h8⟩⟩
  | _ => cases h

/-- An access through guard `g`: slot, base, offset, bytes and permission. -/
def throughB (g : WindowGuardPlan) (ws : UInt8) (w : MemWidth) (base : Sbpf.Reg) (off : Int16) (delta : UInt16) (wr : Bool) : Bool :=
  g.winSlot == ws && g.baseReg == base && decide (g.minOff.toInt + (delta.toNat : Int) = off.toInt) &&
    decide (delta.toNat + w.bytes.toNat ≤ g.span.toNat) && (!wr || g.writable)

/-- An operation of a slice behind the guards `gs`, given that its operands are admissible. -/
def guardOpB (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (gs : List WindowGuardPlan) (pc : Nat) : IrOpView → Bool
  | .alu64Imm op d _ => wregOk d && !trapsOnDiv op
  | .alu64Reg op _ _ | .alu32Imm op _ _ | .alu32Reg op _ _ => !trapsOnDiv op
  | .endian .. | .lddw .. | .nop _ | .checkedWindow .. => true
  | .fastFrameLoad w _ off | .fastFrameStoreReg w _ off => fast && frameFits F w off && frameHomeB xmm pc w
  | .fastFrameStoreImm w off _ => fast && frameFits F w off
  | .fastWinLoad ws w d base off delta => wregOk d && gs.any fun g => throughB g ws w base off delta false
  | .fastWinStoreReg ws w base src off delta => rregOk src && gs.any fun g => throughB g ws w base off delta true
  | .fastWinStoreImm ws w base off delta _ => gs.any fun g => throughB g ws w base off delta true
  | _ => false

theorem throughB_sound {gs : List WindowGuardPlan} {ws : UInt8} {w : MemWidth} {base : Sbpf.Reg} {off : Int16} {delta : UInt16}
    {wr : Bool} (h : (gs.any fun g => throughB g ws w base off delta wr) = true) : ∃ g ∈ gs, g.winSlot = ws ∧ g.baseReg = base ∧
      g.minOff.toInt + (delta.toNat : Int) = off.toInt ∧ delta.toNat + w.bytes.toNat ≤ g.span.toNat ∧ (wr = true → g.writable = true) := by
  obtain ⟨g, hg, h⟩ := List.any_eq_true.mp h
  simp only [throughB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨g, hg, h1, h2, h3, h4, fun hw => h5.resolve_left (by rw [hw]; decide)⟩

theorem guardOpB_sound {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {gs : List WindowGuardPlan} {ver : Version} {n pc : Nat}
    {op : IrOpView} (hw : op.operandOk ver n pc = true) (h : guardOpB fast F xmm gs pc op = true) : GuardedOp fast F xmm gs pc op := by
  have lt11 : ∀ {r : Sbpf.Reg}, rregOk r = true → r.toNat < 11 := fun h => by simpa [rregOk] using h
  have nt : ∀ {a : AluOp}, trapsOnDiv a = false → NoTrap a := fun {a} h => by cases a <;> first | trivial | cases h
  cases op with
  | alu64Imm op d imm =>
    simp only [guardOpB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨f, rfl⟩ := fin_reg h.1
    rcases aluView_cases (w32 := false) (isImm := true) (op := op) rfl f 0 imm with ⟨_, r⟩ | ⟨hn, _⟩
    · exact .alu r (fun _ h => by cases h)
    · exact absurd (nt h.2) hn
  | alu32Imm op d imm =>
    simp only [guardOpB, Bool.not_eq_true'] at h
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1
    rcases aluView_cases (w32 := true) (isImm := true) (op := op) hw.2 f 0 imm with ⟨_, r⟩ | ⟨hn, _⟩
    · exact .alu r (fun _ h => by cases h)
    · exact absurd (nt h) hn
  | alu64Reg op d src =>
    simp only [guardOpB, Bool.not_eq_true'] at h
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1.1
    rcases aluView_cases (w32 := false) (isImm := false) (op := op) hw.2 f src 0 with ⟨_, r⟩ | ⟨hn, _⟩
    · exact .alu r (fun _ h => by cases h; exact lt11 hw.1.2)
    · exact absurd (nt h) hn
  | alu32Reg op d src =>
    simp only [guardOpB, Bool.not_eq_true'] at h
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1.1
    rcases aluView_cases (w32 := true) (isImm := false) (op := op) hw.2 f src 0 with ⟨_, r⟩ | ⟨hn, _⟩
    · exact .alu r (fun _ h => by cases h; exact lt11 hw.1.2)
    · exact absurd (nt h) hn
  | endian k d =>
    obtain ⟨f, rfl⟩ := fin_reg hw
    exact .alu (.endian k f) (fun _ h => by cases h)
  | lddw d imm =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨f, rfl⟩ := fin_reg hw.1
    exact .alu (.lddw f imm) (fun _ h => by cases h)
  | nop c => exact .nop c
  | checkedWindow ws wr base mo span =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    have h2 : ws.toNat < 2 := by simpa [winSlotOk] using hw.1
    refine .window ws wr base mo span ?_
    rcases (by omega : ws.toNat = 0 ∨ ws.toNat = 1) with h | h
    · exact .inl (UInt8.toNat_inj.mp h)
    · exact .inr (UInt8.toNat_inj.mp h)
  | fastFrameLoad w d off =>
    simp only [guardOpB, Bool.and_eq_true] at h
    obtain ⟨f, rfl⟩ := fin_reg hw
    exact .frameLoad w f off h.1.1 h.1.2 (frameHome_of h.2 _ off).1
  | fastFrameStoreReg w src off =>
    simp only [guardOpB, Bool.and_eq_true] at h
    exact .frameStoreReg w src off (lt11 hw) h.1.1 h.1.2 (frameHome_of h.2 _ off).2
  | fastFrameStoreImm w off imm =>
    simp only [guardOpB, Bool.and_eq_true] at h
    exact .frameStoreImm w off imm h.1 h.2
  | fastWinLoad ws w d base off delta =>
    simp only [guardOpB, Bool.and_eq_true] at h
    obtain ⟨f, rfl⟩ := fin_reg h.1
    obtain ⟨g, hg, rfl, rfl, h3, h4, -⟩ := throughB_sound h.2
    exact .load g hg w f off delta h3 h4
  | fastWinStoreReg ws w base src off delta =>
    simp only [guardOpB, Bool.and_eq_true] at h
    obtain ⟨g, hg, rfl, rfl, h3, h4, h5⟩ := throughB_sound h.2
    exact .storeReg g hg w src (lt11 h.1) off delta h3 h4 (h5 rfl)
  | fastWinStoreImm ws w base off delta imm =>
    obtain ⟨g, hg, rfl, rfl, h3, h4, h5⟩ := throughB_sound (show (gs.any _) = true from h)
    exact .storeImm g hg w off delta imm h3 h4 (h5 rfl)
  | _ => cases h

/-- What the walk over a guarded slice `[s, e)` checks at one slot: the operation, that only the last one writes a window's base,
    and that the emitter's scan saw its scratch registers. -/
def guardSlotB (ir : PackedIrProg) (fast : Bool) (xmm : X64Xmm.Plan) (gs : List WindowGuardPlan) (s e pc : Nat) (op : IrOpView) : Bool :=
  guardOpB fast ir.cfg.stackFrameSize xmm gs pc op &&
    ((decide (e ≤ pc + op.slotStride) || gs.all fun g => op.defRegMask &&& IrOpView.regBit g.baseReg == 0) &&
    ((!(opClobbersWinRegs op).1 || (sliceClobbersWinRegs ir s e).1) && (!(opClobbersWinRegs op).2 || (sliceClobbersWinRegs ir s e).2)))

/-- Block `i` takes window checks from the block in front of it. -/
def takesB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Bool := i != 0 && routedAt ir (drvInp plan) (i - 1)

/-- Slice `sl` opens block `i`. -/
def opensB (plan : MachPlan) (i : Nat) (sl : MachSlice) : Bool := sl.startPc == ((drvInp plan).block i).startPc

theorem body_none {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {sl : MachSlice} :
    slBody ir plan i sl = none ↔ (opensB plan i sl && takesB ir plan i) = false := by
  unfold slBody opensB takesB
  cases sl.startPc == ((drvInp plan).block i).startPc with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    cases i with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k =>
      show (routeAt ir (drvInp plan) k _).map Prod.fst = none ↔ _
      unfold routeAt
      cases h : routedAt ir (drvInp plan) k <;> simp [h]

theorem route_none {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {sl : MachSlice} :
    slRoute ir plan i sl = none ↔ (opensB plan i sl && routedAt ir (drvInp plan) i) = false := by
  unfold slRoute opensB routeAt
  cases sl.startPc == ((drvInp plan).block i).startPc <;> cases routedAt ir (drvInp plan) i <;> simp

/-- Guard `f` serves an access guard `g` asks for, from the same address. -/
def servesB (f g : WindowGuardPlan) : Bool :=
  f.winSlot == g.winSlot && (f.baseReg == g.baseReg && (f.minOff == g.minOff && (f.writable == g.writable &&
    decide (g.span.toNat ≤ f.span.toNat))))

/-- Slice `sl` of block `i` may hand the windows of `gs` to block `i + 1`. -/
def edgeB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (sl : MachSlice) (gs : List WindowGuardPlan) : Bool :=
  let s := sl.startPc.toNat
  let e := sl.endPc.toNat
  let b := (drvInp plan).block i
  let c := (drvInp plan).block (i + 1)
  let k := kindAt ir (drvInp plan) (i + 1)
  WindowEdges.isConditional (ir.getSlot e) && (e + 1 == b.endPc.toNat &&
    (sl.cuConsumedBefore.toNat + costTo ir e (e - s + 1) s + 1 == b.blockMaxCu.toNat &&
    (walkAll ir (fun _ op => gs.all fun g => op.defRegMask &&& IrOpView.regBit g.baseReg == 0) e (e - s + 1) s &&
    (c.startPc.toNat == b.endPc.toNat && (!c.slices.isEmpty && (!(guardsOf k).isEmpty &&
    (guardsOf k).all fun g => gs.any (fun f => servesB f g) && !spills ir c.slices[0]! g))))))

theorem edgeB_sound {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {sl : MachSlice} {gs : List WindowGuardPlan} (wf : OperandWf ir)
    (hn : sl.endPc.toNat < ir.numSlots) (h : edgeB ir plan i sl gs = true) : EdgeOk ir plan i sl gs := by
  simp only [edgeB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [costTo_eq _ _ (Nat.lt_succ_self _)] at h3
  refine ⟨?_, h2, h3, fun g hg q hq hlt => ?_, h5, h6, fun hk => (by rw [hk] at h7; cases h7), fun g hg => ?_, fun g hg => (h8 g hg).2⟩
  · have hw := wf _ hn
    have lt11 : ∀ {r : Sbpf.Reg}, rregOk r = true → r.toNat < 11 := fun h => by simpa [rregOk] using h
    revert h1 hw
    cases ir.getSlot sl.endPc.toNat <;> intro h1 hw <;> first
      | (cases h1; done)
      | (simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
         first
           | exact ⟨_, .imm64 _ _ _ _ (lt11 hw.1)⟩
           | exact ⟨_, .imm32 _ _ _ _ (lt11 hw.1)⟩
           | exact ⟨_, .reg64 _ _ _ _ (lt11 hw.1.1) (lt11 hw.1.2)⟩
           | exact ⟨_, .reg32 _ _ _ _ (lt11 hw.1.1) (lt11 hw.1.2)⟩)
  · have := walkAll_sound _ _ h4 q hq hlt
    simp only [List.all_eq_true, beq_iff_eq] at this
    exact this g hg
  · obtain ⟨f, hf, h⟩ := List.any_eq_true.mp (h8 g hg).1
    simp only [servesB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨f, hf, h⟩

/-- A guarded slice of block `i` behind the guards `gs`. -/
def guardB (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (i : Nat) (sl : MachSlice) (gs : List WindowGuardPlan) : Bool :=
  let s := sl.startPc.toNat
  let e := sl.endPc.toNat
  let h := X64Xmm.hint (drvXmm ir (drvInp plan)) s
  let hands := opensB plan i sl && routedAt ir (drvInp plan) i
  let shares := hands || (opensB plan i sl && takesB ir plan i)
  h.first.xmm == 0 && (h.second.xmm == 0 && (h.save0 == 0 && (h.save1 == 0 && (h.repair.isEmpty && ((shares || !loneHead ir s e) &&
    ((shares || !(s + 1 == e && gs.length == 1 && gs.all fun g => X64Xmm.singletonHeadFits ir ((drvInp plan).block i) sl g)) &&
    (gs.all (fun g => (g.winSlot == 0 || g.winSlot == 1) && rregOk g.baseReg && decide (0 < g.span.toNat) && decide (g.span.toNat < 2 ^ 31)) &&
    (decide (s < e) && (walkTo ir (guardSlotB ir fast (drvXmm ir (drvInp plan)) gs s e) e (e - s + 1) s &&
    (linearDeoptEnd ir s e == e && (coldTakes ir s e 0 && (rangeAll ir unitSlot (e - s) s &&
    (!hands || (decide (e < ir.numSlots) && edgeB ir plan i sl gs))))))))))))))

theorem guardB_sound {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {i : Nat} {sl : MachSlice} {gs : List WindowGuardPlan}
    (wf : OperandWf ir) (hn : sl.endPc.toNat ≤ ir.numSlots)
    (hk : (∃ g, slKind ir plan i sl = .guarded1 g ∧ gs = [g]) ∨ ∃ g h, slKind ir plan i sl = .guarded2 g h ∧ gs = [g, h] ∧
      g.winSlot ≠ h.winSlot) (h : guardB ir plan fast i sl gs = true) : GuardOk ir plan i fast sl gs := by
  simp only [guardB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_iff, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  have alone : slBody ir plan i sl = none → slRoute ir plan i sl = none →
      ((opensB plan i sl && routedAt ir (drvInp plan) i) || (opensB plan i sl && takesB ir plan i)) = false := fun a b => by
    rw [route_none.mp b, body_none.mp a]; rfl
  obtain ⟨w1, w2⟩ := walkTo_sound _ _ h10
  have at_ : ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → _ := fun q hq hlt => by
    have := w2 q hq hlt
    simp only [guardSlotB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
    exact this
  exact
    { edge := fun hr => by
        rcases h14 with h14 | h14
        · exact absurd (route_none.mpr h14) hr
        · exact edgeB_sound wf h14.1 h14.2
      kind := hk, first := h1, second := h2, save0 := h3, save1 := h4, repair := h5
      notLone := fun a b => h6.resolve_left (fun hx => by
        have := alone a b
        rcases hx with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q] at this <;> simp at this)
      notOne := fun a b g hg hs => by
        subst hg
        replace h7 := h7.resolve_left (fun hx => by
        have := alone a b
        rcases hx with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q] at this <;> simp at this)
        simp only [hs, beq_self_eq_true, List.length_singleton, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and] at h7
        exact h7
      slot := fun g hg => (h8 g hg).1.1.1
      base := fun g hg => by have := (h8 g hg).1.1.2; simpa [rregOk] using this
      span := fun g hg => ⟨(h8 g hg).1.2, (h8 g hg).2⟩
      lt := h9, lands := w1
      ops := fun q hq hlt => guardOpB_sound (wf q (by omega)) (at_ q hq hlt).1
      bases := fun g hg q hq hlt => ((at_ q hq (by omega)).2.1.resolve_left (by omega)) g hg
      scan := fun q hq hlt => ⟨fun hc => (at_ q hq hlt).2.2.1.resolve_left (by rw [hc]; decide),
        fun hc => (at_ q hq hlt).2.2.2.resolve_left (by rw [hc]; decide)⟩
      linear := h11, takesP := h12
      unit := fun q h1 h2 => rangeAll_sound _ _ h13 q h1 (by omega) }

/-- One slice of a covered block. -/
def sliceB (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (i : Nat) (sl : MachSlice) : Bool :=
  let s := sl.startPc.toNat
  let e := sl.endPc.toNat
  let h := X64Xmm.hint (drvXmm ir (drvInp plan)) s
  let P := slotB fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan))
  match slKind ir plan i sl with
  | .plain => walkAll ir P e (e - s + 1) s
  | .guarded1 g => (!(opensB plan i sl && (takesB ir plan i || routedAt ir (drvInp plan) i)) && (h.first.xmm == 0 && (decide (h.save0.toNat < 16) && (h.save1 == 0 &&
      (((h.repair.isEmpty && loneHead ir s e) || s + 1 == e) &&
        (X64Xmm.singletonHeadFits ir ((drvInp plan).block i) sl g && (loneOpB g (ir.getSlot s) &&
          walkAll ir P e (e - s + 1) (s + 1)))))))) || guardB ir plan fast i sl [g]
  | .guarded2 g g' => !(g.winSlot == g'.winSlot) && guardB ir plan fast i sl [g, g']

/-- The slices `l` follow one another from slot `pc` with `cu` units used to the end of the block. -/
def slicesB (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (i : Nat) : List MachSlice → Nat → Nat → Bool
  | [], pc, cu => pc == ((drvInp plan).block i).endPc.toNat && cu == ((drvInp plan).block i).blockMaxCu.toNat
  | sl :: l, pc, cu =>
    let s := sl.startPc.toNat
    let e := sl.endPc.toNat
    pc == s && (cu == sl.cuConsumedBefore.toNat && (decide (s < e) && (decide (e ≤ ((drvInp plan).block i).endPc.toNat) &&
      (walkTo ir (fun _ _ => true) e (e - s + 1) s && (sliceB ir plan fast i sl &&
        slicesB ir plan fast i l e (cu + costTo ir e (e - s + 1) s))))))

theorem slicesB_sound {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {i : Nat} (wf : OperandWf ir)
    (hn : ((drvInp plan).block i).endPc.toNat ≤ ir.numSlots) :
    ∀ (l : List MachSlice) (pc cu : Nat), slicesB ir plan fast i l pc cu = true →
      SlicesOk ir plan i fast (SlotOk fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan))) l pc cu
  | [], pc, cu, h => by
    simp only [slicesB, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]; exact .nil
  | sl :: l, pc, cu, h => by
    simp only [slicesB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, h3, h4, h5, h6, h7⟩ := h
    rw [costTo_eq _ _ (Nat.lt_succ_self _)] at h7
    have ih := slicesB_sound wf hn l _ _ h7
    refine .cons sl l ?_ h3 h4 (walkTo_sound _ _ h5).1 ih
    have slots : ∀ {n q0 : Nat}, walkAll ir (slotB fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan))) sl.endPc.toNat n q0 = true →
        ∀ q, Strides ir q0 q → q < sl.endPc.toNat → SlotOk fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) q (ir.getSlot q) :=
      fun h q hq hlt => slotB_sound (wf q (by omega)) (walkAll_sound _ _ h q hq hlt)
    unfold sliceB at h6
    dsimp only at h6
    cases hk : slKind ir plan i sl with
    | plain => rw [hk] at h6; exact .plain hk (slots h6)
    | guarded1 g =>
      rw [hk] at h6
      rcases Bool.or_eq_true _ _ |>.mp h6 with h6 | h6
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h6
        obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := h6
        exact .lone g ⟨body_none.mpr (by cases ho : opensB plan i sl <;> simp_all), route_none.mpr (by cases ho : opensB plan i sl <;> simp_all), hk, g1, g2, g3, g4, g5, loneOpB_sound g6⟩ (slots g7)
      · exact .guarded [g] (guardB_sound wf (by omega) (.inl ⟨g, hk, rfl⟩) h6)
    | guarded2 g g' =>
      rw [hk] at h6
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h6
      exact .guarded [g, g'] (guardB_sound wf (by omega) (.inr ⟨g, g', hk, rfl, h6.1⟩) h6.2)

/-- A slot the emitter and the planner walk alike; an unchecked frame load needs fixed frames. -/
def opB (fast : Bool) (op : IrOpView) : Bool :=
  op.slotStride == op.slotSpan && (fast || match op with | .fastFrameLoad .. => false | _ => true)

/-- One block of a covered program. -/
def blockB (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (i : Nat) : Bool :=
  let s := plan.blocks[i]!.startPc.toNat
  let e := plan.blocks[i]!.endPc.toNat
  let c := plan.blocks[i]!.blockMaxCu.toNat
  (LoopSuperblock.select? ir ((drvInp plan).block i) (kindAt ir (drvInp plan) i)
    (if childOocAt ir (drvInp plan) i == 0xffffffff then none else childAt (drvInp plan) i)).isNone &&
  (if ((drvInp plan).block i).slices.isEmpty then
      walkAll ir (slotB fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan))) e (e - s + 1) s
    else slicesB ir plan fast i ((drvInp plan).block i).slices.toList ((drvInp plan).block i).startPc.toNat 0) &&
  walkAll ir (fun _ => opB fast) e (e - s + 1) s &&
  (decide (c ≤ 1) || isPureFixedSlotOocBlock ir s e || (rangeAll ir unitSlot (e - s) s && coldTakes ir s e c))

/-! ## Indirect calls -/

/-- The planner's call target of slot `pc`, and what the slot asks of the text (`MidOk`). -/
def midSlotB (ir : PackedIrProg) (plan : MachPlan) (tg : Array Nat) (pc : Nat) : Bool :=
  let inp := drvInp plan
  let t := tg[pc]!
  (match ir.getSlot pc with
    | .callImm _ | .callReg _ => afterB ir (pc + 1)
    | _ => true) &&
  if ir.isLeader pc then
    decide (1 ≤ t) && (decide (t - 1 < inp.headers.size) && (decide (t < X64Stream.midBase) &&
      ((inp.block (t - 1)).startPc.toNat == pc && inp.headers[t - 1]!.startPc.toNat == pc)))
  else if ir.getSlot pc == .empty then t == 0
  else t == X64Stream.midBase + pc && match decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls with
    | .ok i => wordB ir plan pc i
    | .error _ => true

/-- `MidOk`, for a program with indirect calls. -/
def midB (ir : PackedIrProg) (plan : MachPlan) : Bool :=
  !plan.hasCallReg || (decide (ir.numSlots < 2 ^ 30) && ((drvInp plan).targets.size == ir.numSlots &&
    (List.range ir.numSlots).all (midSlotB ir plan (drvInp plan).targets)))

theorem midB_sound {ir : PackedIrProg} {plan : MachPlan} (h : midB ir plan = true) (hcr : plan.hasCallReg = true) : MidOk ir plan := by
  simp only [midB, hcr, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ pc, pc < ir.numSlots → _ := fun pc hpc => Bool.and_eq_true_iff.mp (h3 pc hpc)
  refine ⟨⟨h2, fun pc hpc hl he => ?_, fun pc hpc hl he => ?_, fun pc hpc hl => ?_⟩, h1, fun pc hpc hc => ?_, fun pc hpc hl he i hi => ?_⟩
  · have k := (key pc hpc).2
    simp only [hl, he, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at k
    exact k.1
  · have k := (key pc hpc).2
    simp only [hl, he, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at k
    exact k
  · have k := (key pc hpc).2
    simp only [hl, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at k
    obtain ⟨k1, k2, k3, k4, k5⟩ := k
    exact ⟨_, k2, by omega, by omega, k4, k5⟩
  · have k := (key pc hpc).1
    rcases hc with ⟨t, hc⟩ | ⟨r, hc⟩ <;> (rw [hc] at k; exact k)
  · have k := (key pc hpc).2
    simp only [hl, he, hi, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at k
    exact k.2

/-- **The check.** -/
def coverB (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) : Bool :=
  !(ir.getSlot ir.entryPc == .empty) && (clearAt ir (drvInp plan) 0 == 0 &&
    ((List.range plan.blocks.size).all (blockB ir plan fast) && midB ir plan))

/-- **A program that passes the check is covered**, underfunded entries included. -/
theorem covered_of_check {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} (wf : TargetIrWf ir)
    (canon : CanonicalPlanWf packedSemantics ir plan) (fits : DriverFits ir plan)
    (fixed : fast = true ∨ plan.hasSyscalls = true → Trjitt.Ir.FrameSafe ir) (h : coverB ir plan fast = true) :
    Covered ir plan fast ∧ ∀ i, i < plan.blocks.size → ColdOk ir plan i := by
  simp only [coverB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have key : ∀ i, i < plan.blocks.size → BlockOk ir plan fast i ∧ ColdOk ir plan i := by
    intro i hi
    have hb := h.2.2.1 i hi
    simp only [blockB, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ := hb
    have hc := canon.toMachPlanWf.blocks_cov _ (Array.getElem_mem_toList hi)
    rw [← getElem!_pos _ i hi] at hc
    have eE : plan.blocks[i]!.endPc = ((drvInp plan).block i).endPc := by rw [ofPlan_block plan i hi]; rfl
    refine ⟨⟨Option.isNone_iff_eq_none.mp h2, ?_, fun q hq hlt => ?_⟩, ?_⟩
    · split at h3
      · rename_i hs
        exact .inl ⟨hs, fun q hq hlt => slotB_sound (wf.operands q (by omega)) (walkAll_sound _ _ h3 q hq hlt)⟩
      · rename_i hs
        exact .inr ⟨Bool.eq_false_iff.mpr hs, slicesB_sound wf.operands (by rw [← eE]; exact hc.2.1) _ _ _ h3⟩
    · have ho := walkAll_sound _ _ h4 q hq hlt
      simp only [opB, Bool.and_eq_true, beq_iff_eq] at ho
      refine ⟨ho.1, fun hf w dst off he => ?_⟩
      rw [hf, he] at ho; simp at ho
    · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h5
      rcases h5 with (h5 | h5) | ⟨h5, h6⟩
      · exact .inl (.inl h5)
      · exact .inl (.inr h5)
      · exact .inr ⟨fun pc a b => rangeAll_sound _ _ h5 pc a (by omega), h6⟩
  exact ⟨⟨wf, canon, h.1, fits, h.2.1, fixed, fun i hi => (key i hi).1, midB_sound h.2.2.2⟩, fun i hi => (key i hi).2⟩

#trjitt_verify_axioms midB_sound
#trjitt_verify_axioms edgeB_sound
#trjitt_verify_axioms guardB_sound
#trjitt_verify_axioms slicesB_sound
#trjitt_verify_axioms slotB_sound
#trjitt_verify_axioms covered_of_check

end Trjitt.Backend.X64CoverCheck
