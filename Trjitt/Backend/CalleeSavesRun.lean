import Trjitt.Backend.CalleeSavesSound
import Trjitt.Backend.ReachProofs
import Trjitt.Ir.TargetIrWf

/-!
# A run keeps to the bounds of `CalleeSaves`

`kept_of_runs`: in every reachable state, a register the innermost direct call did not have to save still has the value
its caller had in it. Each call record is related to the activation above it only (`Kept`), so a return leaves the
relation one record further down.
-/

set_option autoImplicit false

namespace Trjitt.Backend.CalleeSaves

open Trjitt.Sbpf Trjitt.Ir

/-! ## 1. The call records of a run -/

/-- The registers of the innermost activation, `r6` first. -/
def regsOf (vm : VmState) : Nat → UInt64
  | 0 => vm.getReg 6
  | 1 => vm.getReg 7
  | 2 => vm.getReg 8
  | 3 => vm.getReg 9
  | _ => vm.getReg 10

theorem regsOf_congr {vm vm' : VmState} (h : vm'.regs = vm.regs) (k : Nat) : regsOf vm' k = regsOf vm k := by
  unfold regsOf VmState.getReg; rw [h]

/-- What a call record holds of the caller, `r6` first. -/
def savedOf (f : CallFrame) : Nat → UInt64
  | 0 => f.savedR6
  | 1 => f.savedR7
  | 2 => f.savedR8
  | 3 => f.savedR9
  | _ => f.savedR10

/-- What the call in front of return address `q` saves: the bound of a direct callee, and everything for any other call. -/
def siteMask (p : PackedIrProg) (T : Table) (q : Nat) : UInt8 :=
  match p.getSlot (q - 1) with
  | .callImm t => T.saved p t.toNat
  | _ => full

/-- **The records of the active calls**, innermost first, in front of an activation with registers `g` that writes no more than `b`:
    what the call did not have to save is still in `g`, and the caller writes at least what its callee does. -/
def Kept (p : PackedIrProg) (T : Table) : List CallFrame → (Nat → UInt64) → UInt8 → Prop
  | [], _, _ => True
  | f :: fs, g, b => Sub b (siteMask p T f.returnPc) ∧ (∀ k, k < 5 → hit (siteMask p T f.returnPc) k = false → savedOf f k = g k) ∧
      ∃ b', Sub b b' ∧ (f.returnPc < p.numSlots → Sub (T.at f.returnPc) b') ∧ Kept p T fs (savedOf f) b'

theorem Kept.regs {p : PackedIrProg} {T : Table} {fs : List CallFrame} {g g' : Nat → UInt64} {b : UInt8} (h : Kept p T fs g b)
    (e : ∀ k, k < 5 → hit b k = false → g' k = g k) : Kept p T fs g' b := by
  cases fs with
  | nil => trivial
  | cons f fs =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, fun k hk hm => (h2 k hk hm).trans (e k hk ?_).symm, h3⟩
    cases hb : hit b k with
    | false => rfl
    | true => rw [h1 k hk hb] at hm; cases hm

/-- **The guest invariant.** The slot in front of the guest and, while it runs the program's text, everything is within the bound
    of the innermost activation. -/
def Inv (p : PackedIrProg) (T : Table) (st : PackedIrState) : Prop :=
  RegsWf st.vm ∧ ∃ b, (st.vm.pc < p.numSlots → Sub (T.at st.vm.pc) b) ∧ (st.coldMidBlock = true → Sub full b) ∧
    Kept p T st.vm.frames.toList.reverse (regsOf st.vm) b

/-- `P` holds of the state a step goes on in. -/
def Next (P : PackedIrState → Prop) (o : PackedStepOutcome) : Prop :=
  (∀ st', o = .cont st' → P st') ∧ ∀ n st' sv, o = .contSpan n st' sv → P st'

theorem Next.halt {P : PackedIrState → Prop} {c : ExitCode} {vm : VmState} : Next P (.halt c vm) := ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
theorem Next.cont {P : PackedIrState → Prop} {st : PackedIrState} (h : P st) : Next P (.cont st) :=
  ⟨fun _ e => by injection e with e; subst e; exact h, fun _ _ _ h => nomatch h⟩
theorem Next.span {P : PackedIrState → Prop} {st : PackedIrState} {n : Nat} {sv : Nat → VmState} (h : P st) : Next P (.contSpan n st sv) :=
  ⟨fun _ h => (nomatch h), fun _ _ _ e => by injection e with _ e _; subst e; exact h⟩
theorem Next.and {P Q : PackedIrState → Prop} {o : PackedStepOutcome} (h : Next P o) (h' : Next Q o) : Next (fun s => P s ∧ Q s) o :=
  ⟨fun s e => ⟨h.1 s e, h'.1 s e⟩, fun n s sv e => ⟨h.2 n s sv e, h'.2 n s sv e⟩⟩
theorem Next.mono {P Q : PackedIrState → Prop} {o : PackedStepOutcome} (h : Next P o) (f : ∀ s, P s → Q s) : Next Q o :=
  ⟨fun s e => f s (h.1 s e), fun n s sv e => f s (h.2 n s sv e)⟩
theorem Next.macroCond {P : PackedIrState → Prop} {st next : PackedIrState} {c : Nat} {f : Nat → Nat} (h : P next) : Next P (stepMacroCond st c f next) := by
  unfold stepMacroCond; dsimp only
  repeat' split
  all_goals first | exact .halt | exact .cont h | exact .span h | exact ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
theorem Next.macroFault {P : PackedIrState → Prop} {st : PackedIrState} {k : Nat} {c : ExitCode} {v : VmState} {m : Nat → GuestMem} :
    Next P (stepMacroFaultAt st k c v m) := by
  unfold stepMacroFaultAt; dsimp only
  repeat' split
  all_goals first | exact .halt | exact ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩

/-- Registers outside `m` are what they were in `vm`. -/
def Same (m : UInt8) (vm vm' : VmState) : Prop := ∀ k, k < 5 → hit m k = false → regsOf vm' k = regsOf vm k

theorem Same.of_regs {m : UInt8} {vm vm' : VmState} (h : vm'.regs = vm.regs) : Same m vm vm' := fun k _ _ => regsOf_congr h k

theorem Same.set {m : UInt8} {vm vm' : VmState} (h : Same m vm vm') {d : Reg} (hd : Sub (bitOf d) m) (v : UInt64) : Same m vm (vm'.setReg d v) := by
  intro k hk hm
  rw [← h k hk hm]
  have ne : ∀ r : Reg, hit (bitOf r) k = true → r ≠ d := fun r hr e => by subst e; rw [hd k hk hr] at hm; cases hm
  match k, hk with
  | 0, _ => exact vmState_getReg_setReg_ne _ d 6 v (ne 6 (by decide)).symm.symm
  | 1, _ => exact vmState_getReg_setReg_ne _ d 7 v (ne 7 (by decide)).symm.symm
  | 2, _ => exact vmState_getReg_setReg_ne _ d 8 v (ne 8 (by decide)).symm.symm
  | 3, _ => exact vmState_getReg_setReg_ne _ d 9 v (ne 9 (by decide)).symm.symm
  | 4, _ => exact vmState_getReg_setReg_ne _ d 10 v (ne 10 (by decide)).symm.symm

theorem Same.congr {m : UInt8} {vm vm' vm'' : VmState} (h : Same m vm vm') (e : vm''.regs = vm'.regs) : Same m vm vm'' :=
  fun k hk hm => (Same.of_regs (m := m) e k hk hm).trans (h k hk hm)

/-- **A slot writes what `touch` says.** -/
theorem macro_same (p : PackedIrProg) (st : PackedIrState) (kind : MacroKind) (sp ct ca r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) :
    Next (fun s => Same (touch (.macroOp kind sp ct ca r0 r1 r2 r3 a0 a1)) st.vm s.vm) (stepMacroOp p st kind sp ct ca r0 r1 r2 r3 a0 a1) := by
  have h0 : ∀ m c, Same m st.vm { st.vm with cu := c } := fun m c => .of_regs rfl
  have one : ∀ {c v n}, Same (bitOf r0) st.vm ({ st with vm := { st.vm with cu := c } }.setReg r0 v n).vm :=
    ((h0 _ _).set (.refl _) _).congr rfl
  cases kind with
  | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 =>
    simp only [stepMacroOp, stepMacroFixed]
    exact .macroCond one
  | u128Add | u128Sub =>
    simp only [stepMacroOp]
    exact .macroCond ((((h0 _ _).set (.left _ _) _).set (.right _ _) _).congr rfl)
  | constUdiv64 | constUdiv32 =>
    simp only [stepMacroOp, stepMacroFixed]
    repeat' split
    all_goals first | exact .halt | exact .macroCond one
  | pubkeyEqBranch =>
    simp only [stepMacroOp]; split
    · split
      · exact .macroCond (.of_regs rfl)
      · exact .halt
    · split
      · split
        · exact .macroCond (.of_regs rfl)
        all_goals exact .macroFault
      · exact .halt
  | winLoadPair64 =>
    simp only [stepMacroOp]
    split; · exact .halt
    split; · exact .halt
    split; · exact .macroFault
    exact .span ((((h0 _ _).set (.left _ _) _).set (.right _ _) _).congr rfl)
  | winStorePair64 =>
    have hcold : ∀ (ra rb : UInt8) (n : Nat), Next (fun s => Same 0 st.vm s.vm) (stepWinStorePairCold p st ra rb n) := by
      intro ra rb n; unfold stepWinStorePairCold
      split
      · dsimp only
        split; · exact .halt
        split; · exact .halt
        split; · exact .macroFault
        exact .span (.of_regs rfl)
      · exact .halt
    simp only [stepMacroOp]; split
    · split
      · split; · exact .halt
        exact .span (.of_regs rfl)
      · exact hcold _ _ _
    · exact hcold _ _ _

theorem stepOpView_same (p : PackedIrProg) (sys : SyscallHandler) (op : IrOpView) (st : PackedIrState)
    (hni : ∀ t, op ≠ .callImm t) (hns : ∀ h, op ≠ .callSyscall h) (hnr : ∀ r, op ≠ .callReg r) (hnx : op ≠ .exit) :
    Next (fun s => Same (touch op) st.vm s.vm) (stepOpView p sys op st false) := by
  have h0 : ∀ m c, Same m st.vm { st.vm with cu := c } := fun m c => .of_regs rfl
  cases op with
  | callImm t => exact absurd rfl (hni t)
  | callSyscall h => exact absurd rfl (hns h)
  | callReg r => exact absurd rfl (hnr r)
  | exit => exact absurd rfl hnx
  | empty => exact .halt
  | macroOp => exact macro_same ..
  | nop c => exact .macroCond (.of_regs rfl)
  | fusedCmpBranch =>
    simp only [stepOpView]
    split; · exact .halt
    split; · exact .halt
    refine .span ?_
    split
    · exact ((h0 _ _).set (.refl _) _).congr rfl
    · exact .of_regs rfl
  | checkedWindow ws =>
    simp only [stepOpView, PackedIrState.setWin]
    split <;> exact .cont (.of_regs rfl)
  | alu64Imm | alu64Reg | alu32Imm | alu32Reg | ldx | fastFrameLoad | fastWinLoad =>
    simp only [stepOpView]; split
    · exact .halt
    · exact .cont (((h0 _ _).set (.refl _) _).congr rfl)
  | endian | lddw => exact .cont (((h0 _ _).set (.refl _) _).congr rfl)
  | frameBump => exact .cont (((h0 _ _).set (d := 10) (show Sub (bitOf 10) 16 from (by decide : bitOf 10 = 16) ▸ .refl _) _).congr rfl)
  | stx | stImm | fastFrameStoreReg | fastFrameStoreImm | fastWinStoreReg | fastWinStoreImm =>
    simp only [stepOpView]; split
    · exact .halt
    · exact .cont (.of_regs rfl)
  | ja | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg => exact .cont (.of_regs rfl)

/-- An instruction of the text leaves the call records alone, unless it calls or returns. -/
theorem insn_frames (p : PackedIrProg) (sys : SyscallHandler) (i : Insn) (st : PackedIrState) (cold : Bool)
    (hni : ∀ t, IrOpView.ofInsn i ≠ .callImm t) (hns : ∀ h, IrOpView.ofInsn i ≠ .callSyscall h) (hnr : ∀ r, IrOpView.ofInsn i ≠ .callReg r)
    (hnx : IrOpView.ofInsn i ≠ .exit) : Next (fun s => s.vm.frames = st.vm.frames) (stepOpView p sys (.ofInsn i) st cold) := by
  cases i with
  | callImm t => exact absurd rfl (hni _)
  | callSyscall h => exact absurd rfl (hns h)
  | callReg r => exact absurd rfl (hnr r)
  | exit => exact absurd rfl hnx
  | _ =>
    simp only [IrOpView.ofInsn, stepOpView]
    first
      | exact .cont rfl
      | (split <;> first | exact .halt | exact .cont rfl)

theorem edge_mem {p : PackedIrProg} {pc i : Nat} (h : HasFlowEdge p pc i) : i ∈ Reach.successors pc (p.getSlot pc) := by
  unfold HasFlowEdge at h
  cases hop : p.getSlot pc <;> rw [hop] at h
  all_goals try solve
    | exact False.elim h
    | simpa only [Reach.successors, IrOpView.slotStride, IrOpView.slotSpan, List.mem_cons, List.not_mem_nil, or_false] using h
  rename_i k sp _ _ _ _ _ _ _ _
  have hz : (sp.toNat == 0) = (sp == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact @UInt8.toNat_inj sp 0
  cases k <;> simpa [Reach.successors, IrOpView.slotStride, IrOpView.slotSpan, hz] using h

/-! ## 2. Every step keeps the invariant -/

section Step
variable {p : PackedIrProg} {T : Table} {sys : SyscallHandler}

theorem reverse_push (fs : Array CallFrame) (f : CallFrame) : (fs.push f).toList.reverse = f :: fs.toList.reverse := by simp

theorem reverse_pop {fs : Array CallFrame} (h : fs.size > 0) : fs.toList.reverse = fs.back! :: fs.pop.toList.reverse := by
  have e : fs = fs.pop.push fs.back! := by
    apply Array.ext
    · simp; omega
    · intro i h1 h2
      by_cases hi : i < fs.pop.size
      · rw [Array.getElem_push_lt hi, Array.getElem_pop]
      · have : i = fs.size - 1 := by simp at hi; omega
        subst this
        rw [Array.getElem_push]; simp [Array.back!, h1]
  exact (congrArg (fun a : Array CallFrame => a.toList.reverse) e).trans (reverse_push _ _)

theorem saved_ge (t : Nat) : Sub (T.at t) (T.saved p t) := by
  unfold Table.saved; split
  · exact .refl _
  · exact .left _ _

/-- **A call pushes a record.** Its callee starts within what the call saved. -/
theorem Kept.push {fs : List CallFrame} {vm : VmState} {b b0 : UInt8} {q : Nat} {f : CallFrame} (h : Kept p T fs (regsOf vm) b)
    (hf : ∀ k, savedOf f k = regsOf vm k) (hq : f.returnPc = q + 1) (h0 : Sub b0 (siteMask p T (q + 1))) (h1 : Sub b0 b)
    (hback : q + 1 < p.numSlots → Sub (T.at (q + 1)) b) {g' : Nat → UInt64}
    (hg : ∀ k, k < 5 → hit (siteMask p T (q + 1)) k = false → g' k = regsOf vm k) : Kept p T (f :: fs) g' b0 :=
  ⟨by rw [hq]; exact h0, fun k hk hm => by rw [hq] at hm; rw [hf k]; exact (hg k hk hm).symm,
    b, h1, by rw [hq]; exact hback, h.regs fun k _ _ => hf k⟩

theorem sub_site {q : Nat} {b : UInt8} (h : ∀ t, p.getSlot (q - 1) = .callImm t → Sub b (T.at t.toNat)) : Sub b (siteMask p T q) := by
  unfold siteMask; split
  · rename_i t ht; exact (h t ht).trans (saved_ge _)
  · exact .full _

theorem frame_saved (vm : VmState) (q : Nat) (k : Nat) :
    savedOf { savedR6 := vm.getReg 6, savedR7 := vm.getReg 7, savedR8 := vm.getReg 8, savedR9 := vm.getReg 9, savedR10 := vm.getReg 10, returnPc := q } k =
      regsOf vm k := by
  match k with | 0 | 1 | 2 | 3 | _ + 4 => rfl

/-- The frame pointer moves with a call, unless the callee makes its own frame. -/
theorem called_regs {vm : VmState} (hw : RegsWf vm) (q : Nat) (k : Nat) (hk : k < 5) (hm : hit (siteMask p T q) k = false) :
    regsOf (vm.setReg 10 (vm.getReg 10 + callFrameBump p.version p.cfg)) k = regsOf vm k := by
  have ne : ∀ r : Reg, r ≠ 10 → (vm.setReg 10 (vm.getReg 10 + callFrameBump p.version p.cfg)).getReg r = vm.getReg r :=
    fun r h => vmState_getReg_setReg_ne _ 10 r _ h
  match k, hk with
  | 0, _ => exact ne 6 (by decide)
  | 1, _ => exact ne 7 (by decide)
  | 2, _ => exact ne 8 (by decide)
  | 3, _ => exact ne 9 (by decide)
  | 4, hk =>
    have h0 : callFrameBump p.version p.cfg = 0 := by
      cases hb : callFrameBump p.version p.cfg == 0 with
      | true => exact eq_of_beq hb
      | false =>
        exfalso; revert hm
        unfold siteMask Table.saved
        split
        · rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Sub.right (T.at _) 16 4 hk (by decide)]; exact Bool.noConfusion
        · rw [hit_full hk]; exact Bool.noConfusion
    show (vm.setReg 10 _).getReg 10 = vm.getReg 10
    rw [vmState_getReg_setReg_self _ _ _ (Nat.lt_of_lt_of_le (by decide) hw), h0, UInt64.add_zero]

/-- The registers after a return are the ones of the record. -/
theorem popped_regs {vm : VmState} (f : CallFrame) (hw : RegsWf vm) :
    RegsWf ((((vm.setReg 6 f.savedR6).setReg 7 f.savedR7).setReg 8 f.savedR8).setReg 9 f.savedR9 |>.setReg 10 f.savedR10) ∧
      ∀ k, k < 5 → regsOf ((((vm.setReg 6 f.savedR6).setReg 7 f.savedR7).setReg 8 f.savedR8).setReg 9 f.savedR9 |>.setReg 10 f.savedR10) k =
        savedOf f k := by
  have w6 := setReg_preserves_regsWf vm 6 f.savedR6 hw
  have w7 := setReg_preserves_regsWf _ 7 f.savedR7 w6
  have w8 := setReg_preserves_regsWf _ 8 f.savedR8 w7
  have w9 := setReg_preserves_regsWf _ 9 f.savedR9 w8
  have self : ∀ {vm : VmState}, RegsWf vm → ∀ (r : Reg) (v : UInt64), r.toNat < 11 → (vm.setReg r v).getReg r = v :=
    fun h r v hr => vmState_getReg_setReg_self _ _ _ (Nat.lt_of_lt_of_le hr h)
  have ne : ∀ (vm : VmState) (d r : Reg) (v : UInt64), r ≠ d → (vm.setReg d v).getReg r = vm.getReg r := fun vm d r v h => vmState_getReg_setReg_ne vm d r v h
  refine ⟨setReg_preserves_regsWf _ 10 _ w9, fun k hk => ?_⟩
  match k, hk with
  | 0, _ => exact (ne _ 10 6 _ (by decide)).trans ((ne _ 9 6 _ (by decide)).trans ((ne _ 8 6 _ (by decide)).trans ((ne _ 7 6 _ (by decide)).trans (self hw 6 _ (by decide)))))
  | 1, _ => exact (ne _ 10 7 _ (by decide)).trans ((ne _ 9 7 _ (by decide)).trans ((ne _ 8 7 _ (by decide)).trans (self w6 7 _ (by decide))))
  | 2, _ => exact (ne _ 10 8 _ (by decide)).trans ((ne _ 9 8 _ (by decide)).trans (self w7 8 _ (by decide)))
  | 3, _ => exact (ne _ 10 9 _ (by decide)).trans (self w8 9 _ (by decide))
  | 4, _ => exact self w9 10 _ (by decide)

/-- What the bound `b` of an activation has to take in for the operation `op` it runs at slot `pc`. -/
structure Takes (p : PackedIrProg) (T : Table) (b : UInt8) (pc : Nat) (op : IrOpView) (cold : Bool) : Prop where
  next    : op ≠ .exit → pc + 1 < p.numSlots → Sub (T.at (pc + 1)) b
  call    : ∀ u, op = .callImm u → u.toNat < p.numSlots → ∃ b0, Sub (T.at u.toNat) b0 ∧ Sub b0 b ∧ Sub b0 (siteMask p T (pc + 1)) ∧
    (cold = true → p.isLeader u.toNat = true ∨ Sub full b0)
  callReg : ∀ r, op = .callReg r → Sub full b ∧ Sub full (siteMask p T (pc + 1))
  syscall : ∀ h, op = .callSyscall h → Sub 0x0F b

/-- Calls, syscalls and `exit` keep the invariant, whether the guest runs the slots or the text. -/
theorem transfer_inv (hpc : SyscallPcWf sys) (hfp : ∀ {h st st'}, sys h st = .cont st' → st'.getReg 10 = st.getReg 10)
    {st : PackedIrState} (hw : RegsWf st.vm) {b : UInt8} {cold : Bool} (hcold : cold = true → Sub full b)
    (hK : Kept p T st.vm.frames.toList.reverse (regsOf st.vm) b) {op : IrOpView} (E : Takes p T b st.vm.pc op cold)
    (hop : (∃ t, op = .callImm t) ∨ (∃ h, op = .callSyscall h) ∨ (∃ r, op = .callReg r) ∨ op = .exit) :
    Next (Inv p T) (stepOpView p sys op st cold) := by
  have fin : ∀ {q}, (cold && !p.isLeader q) = true → Sub full b := fun h => hcold (Bool.and_eq_true_iff.mp h).1
  rcases hop with ⟨t, rfl⟩ | ⟨h, rfl⟩ | ⟨r, rfl⟩ | rfl
  · simp only [stepOpView]
    split; · exact .halt
    split; · exact .halt
    rename_i ht _
    have hlt : t.toNat < p.numSlots := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ge_iff_le, Nat.not_le] at ht; exact ht.1
    obtain ⟨b0, e1, e2, e3, e4⟩ := E.call t rfl hlt
    refine .cont ⟨setReg_preserves_regsWf _ _ _ hw, b0, fun _ => e1, fun hc => ?_, ?_⟩
    · have hc : (cold && !p.isLeader t.toNat) = true := hc
      obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp hc
      exact (e4 c1).elim (fun hl => by rw [hl] at c2; cases c2) id
    · show Kept p T (Array.toList (Array.push _ _)).reverse _ _
      rw [reverse_push]
      exact hK.push (vm := st.vm) (q := st.vm.pc) (frame_saved _ _) rfl e3 e2 (E.next (fun h => nomatch h)) fun k hk hm => called_regs hw _ k hk hm
  · simp only [stepOpView, IrOpView.slotSpan]
    cases hs : sys h { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
    | halt _ _ => exact .halt
    | cont vm' =>
      obtain ⟨g1, g2, g3⟩ := hpc h _ vm' (show RegsWf { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } from hw) hs
      refine .cont ⟨g1, b, fun hn => ?_, fin, ?_⟩
      · have e : vm'.pc = st.vm.pc + 1 := g2
        have hn : vm'.pc < p.numSlots := hn
        show Sub (T.at vm'.pc) b
        rw [e] at hn ⊢; exact E.next (fun h => nomatch h) hn
      · show Kept p T vm'.frames.toList.reverse (regsOf vm') b
        rw [g3]
        refine hK.regs fun k hk hm => ?_
        have hsub := E.syscall h rfl
        match k, hk with
        | 0, hk => rw [hsub 0 hk (by decide)] at hm; cases hm
        | 1, hk => rw [hsub 1 hk (by decide)] at hm; cases hm
        | 2, hk => rw [hsub 2 hk (by decide)] at hm; cases hm
        | 3, hk => rw [hsub 3 hk (by decide)] at hm; cases hm
        | 4, _ => exact hfp (st := { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 }) hs
  · simp only [stepOpView]
    split; · exact .halt
    split; · exact .halt
    split; · exact .halt
    obtain ⟨e1, e2⟩ := E.callReg r rfl
    refine .cont ⟨setReg_preserves_regsWf _ _ _ hw, full, fun _ => .full _, fun _ => .refl _, ?_⟩
    show Kept p T (Array.toList (Array.push _ _)).reverse _ _
    rw [reverse_push]
    exact hK.push (vm := st.vm) (q := st.vm.pc) (frame_saved _ _) rfl e2 e1 (E.next (fun h => nomatch h)) fun k hk hm => called_regs hw _ k hk hm
  · simp only [stepOpView]
    split
    · rename_i hp
      have hp : st.vm.frames.size > 0 := hp
      rw [reverse_pop hp] at hK
      obtain ⟨-, -, b', h1, h2, h3⟩ := hK
      have key : ∀ v : VmState, (RegsWf v ∧ ∀ k, k < 5 → regsOf v k = savedOf st.vm.frames.back! k) →
          Next (Inv p T) (.cont (PackedIrState.clearWins { v with frames := st.vm.frames.pop, pc := st.vm.frames.back!.returnPc }
            (cold && !p.isLeader st.vm.frames.back!.returnPc))) := fun v ⟨g1, g2⟩ =>
        .cont ⟨g1, b', h2, fun hc => (fin hc).trans h1, h3.regs fun k hk _ => (regsOf_congr (vm := v) rfl k).trans (g2 k hk)⟩
      exact key _ (popped_regs (vm := { st.vm with cu := st.vm.cu - 1 }) st.vm.frames.back! hw)
    · exact .halt

theorem step_inv (C : Closed p T.at) (hpc : SyscallPcWf sys) (hfp : ∀ {h st st'}, sys h st = .cont st' → st'.getReg 10 = st.getReg 10)
    {st : PackedIrState} (I : Inv p T st) : Next (Inv p T) (stepPackedIr p sys st) := by
  obtain ⟨hw, b, h1, h2, h3⟩ := I
  unfold stepPackedIr
  split; · exact .halt
  split; · exact .halt
  rename_i hge
  have hlt : st.vm.pc < p.numSlots := by omega
  have hb := h1 hlt
  split
  · -- the text
    rename_i hc
    have hall : ∀ m, Sub m b := fun m => (Sub.full m).trans (h2 (Bool.and_eq_true_iff.mp hc).1)
    split; · exact .halt
    split
    · rename_i i hi
      by_cases hop : (∃ t, IrOpView.ofInsn i = .callImm t) ∨ (∃ h, IrOpView.ofInsn i = .callSyscall h) ∨ (∃ r, IrOpView.ofInsn i = .callReg r) ∨
          IrOpView.ofInsn i = .exit
      · refine transfer_inv hpc hfp hw (fun _ => hall _) h3 ⟨fun _ _ => hall _, fun u hu hn => ?_, fun r hr => ⟨hall _, sub_site fun t ht => ?_⟩, fun _ _ => hall _⟩ hop
        · refine ⟨siteMask p T (st.vm.pc + 1), sub_site fun t ht => ((C.raw _ hlt t ht i hi).1 u hu).1 hn, hall _, .refl _, fun _ => ?_⟩
          cases hl : p.isLeader u.toNat with
          | true => exact .inl rfl
          | false => exact .inr (sub_site fun t ht => ((C.raw _ hlt t ht i hi).1 u hu).2 hl)
        · exact (C.raw _ hlt t ht i hi).2 r hr
      · simp only [not_or, not_exists] at hop
        obtain ⟨o1, o2, o3, o4⟩ := hop
        have hf := insn_frames p sys i st true o1 o2 o3 o4
        have hr := fun s => stepOpView_preserves_regsWf p sys hpc (.ofInsn i) (st := st) (st' := s) true hw
        exact (hf.and ⟨fun s e => (hr s).1 e, fun n s sv e => (hr s).2 n sv e⟩).mono fun s ⟨f1, f2⟩ =>
          ⟨f2, b, fun _ => hall _, fun _ => hall _, by rw [f1]; exact h3.regs fun k hk hm => by rw [hall full k hk (hit_full hk)] at hm; cases hm⟩
    · exact .halt
  · by_cases hop : (∃ t, p.getSlot st.vm.pc = .callImm t) ∨ (∃ h, p.getSlot st.vm.pc = .callSyscall h) ∨ (∃ r, p.getSlot st.vm.pc = .callReg r) ∨
        p.getSlot st.vm.pc = .exit
    · have own := (C.own _ hlt).trans hb
      have flow : ∀ i ∈ Reach.successors st.vm.pc (p.getSlot st.vm.pc), i < p.numSlots → Sub (T.at i) b := fun i hi hn => (C.flow _ hlt i hi hn).trans hb
      refine transfer_inv (cold := false) (st := { st with coldMidBlock := false }) (b := b) hpc hfp hw (fun h => nomatch h) h3 ?_ hop
      refine ⟨fun hx hn => ?_, fun u hu hn => ?_, fun r hr => ⟨?_, ?_⟩, fun h hh => ?_⟩
      · rcases hop with ⟨t, e⟩ | ⟨h, e⟩ | ⟨r, e⟩ | e
        · exact flow _ (by rw [e]; simp [Reach.successors]) hn
        · exact flow _ (by rw [e]; simp [Reach.successors, IrOpView.slotStride]) hn
        · rw [e] at own; exact (Sub.full _).trans own
        · exact absurd e hx
      · refine ⟨T.at u.toNat, .refl _, flow _ (by rw [hu]; simp [Reach.successors]) hn, ?_, fun h => nomatch h⟩
        unfold siteMask; rw [Nat.add_sub_cancel, hu]; exact saved_ge _
      · rw [hr] at own; exact own
      · unfold siteMask; rw [Nat.add_sub_cancel, hr]; exact .refl _
      · rw [hh] at own; exact own
    · simp only [not_or, not_exists] at hop
      obtain ⟨o1, o2, o3, o4⟩ := hop
      have hf := fun s => stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot st.vm.pc) (st' := s) (st := { st with coldMidBlock := false }) rfl o1 o2 o3 o4
      have he := fun s => stepOpView_hasFlowEdge p sys { st with coldMidBlock := false } s st.vm.pc rfl o1 o2 o3 o4
      have hr := fun s => stepOpView_preserves_regsWf p sys hpc (p.getSlot st.vm.pc) (st := { st with coldMidBlock := false }) (st' := s) false hw
      have hs := stepOpView_same p sys (p.getSlot st.vm.pc) { st with coldMidBlock := false } o1 o2 o3 o4
      refine Next.mono (((Next.and (P := fun s => s.coldMidBlock = false ∧ s.vm.frames = st.vm.frames) ⟨fun s e => (hf s).1 e, fun n s sv e => (hf s).2 n sv e⟩
        (Q := fun s => HasFlowEdge p st.vm.pc s.vm.pc) ⟨fun s e => (he s).1 e, fun n s sv e => (he s).2 n sv e⟩).and
        (Q := fun s => RegsWf s.vm) ⟨fun s e => (hr s).1 e, fun n s sv e => (hr s).2 n sv e⟩).and hs) ?_
      rintro s ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩
      refine ⟨f4, b, fun hn => (C.flow _ hlt _ (edge_mem f3) hn).trans hb, fun hc => (by rw [f1] at hc; cases hc), ?_⟩
      rw [f2]
      exact h3.regs fun k hk hm => f5 k hk (by
        cases ht : hit (touch (p.getSlot st.vm.pc)) k with
        | false => rfl
        | true => rw [((C.own _ hlt).trans hb) k hk ht] at hm; cases hm)

end Step

/-! ## 3. A return -/

/-- **What a direct callee did not have to save is still there when it returns.** `t` is the slot the innermost call record's
    call site calls, and `k` counts from `r6`. -/
theorem kept_of_runs {p : PackedIrProg} (hn : p.numSlots < 2 ^ 32) {sys : SyscallHandler} (hsys : TargetSyscallWf sys) {st : PackedIrState}
    (h : Reach.Runs p sys st) (hf : st.vm.frames.size > 0) {t : UInt32} (ht : p.getSlot (st.vm.frames.back!.returnPc - 1) = .callImm t)
    {k : Nat} (hk : k < 5) (hm : hit ((calleeSaves p).saved p t.toNat) k = false) : savedOf st.vm.frames.back! k = regsOf st.vm k := by
  have I : Inv p (calleeSaves p) st := by
    clear hf ht
    induction h with
    | entry he => exact ⟨he.regsWf, full, fun _ => .full _, fun _ => .refl _, by rw [he.frames]; trivial⟩
    | next _ hs ih => exact (step_inv (closed p hn) hsys.pcWf hsys.fp ih).1 _ hs
    | span _ hs ih => exact (step_inv (closed p hn) hsys.pcWf hsys.fp ih).2 _ _ _ hs
  obtain ⟨-, b, -, -, hK⟩ := I
  rw [reverse_pop hf] at hK
  refine hK.2.1 k hk ?_
  unfold siteMask; rw [ht]; exact hm

#trjitt_verify_axioms kept_of_runs

end Trjitt.Backend.CalleeSaves
