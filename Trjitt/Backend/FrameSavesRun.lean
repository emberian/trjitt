/- SPDX-License-Identifier: Apache-2.0 -/
import Trjitt.Backend.FrameSaves
import Trjitt.Backend.ReachProofs
import Trjitt.Ir.TargetIrWf
import Trjitt.AxiomGate

/-!
# A run keeps to the codes of `FrameSaves`

`kept_of_nearly`: in every reachable state the innermost frame holds as many registers as an `exit` at the guest's slot takes from
it, the others still have the value the caller had in them, and the call stack is empty only where the code allows for it.
Each call record is related to the activation above it only (`Kept`), so a return leaves the relation one record further down.
-/

set_option autoImplicit false

namespace Trjitt.Backend.FrameSaves

open Trjitt.Sbpf Trjitt.Ir

/-! ## 1. The check -/

theorem count_le (c : UInt8) : count c ≤ 5 := Nat.min_le_right _ _

/-- **What right codes are.** `R` holds of a program with a `callx`. -/
structure Closed (p : PackedIrProg) (M : Nat → UInt8) : Prop where
  entry : outer (M p.entryPc) = true
  own   : ∀ pc, pc < p.numSlots → touch (p.getSlot pc) ≤ count (M pc)
  flow  : ∀ pc, pc < p.numSlots → ∀ i ∈ next pc (p.getSlot pc), i < p.numSlots → M i = M pc
  text  : (∃ pc r, pc < p.numSlots ∧ p.getSlot pc = .callReg r) → ∀ pc, pc < p.numSlots → p.isLeader pc = false → (p.getSlot pc == .empty) = false →
    ∀ i, decodeAtWithMode p.version p.rawText pc p.version.staticSyscalls = .ok i →
      touch (.ofInsn i) ≤ count (M pc) ∧ (∀ j ∈ next pc (.ofInsn i), j < p.numSlots → M j = M pc) ∧
      (∀ u, IrOpView.ofInsn i = .callImm u →
        (p.isLeader u.toNat = true → count (M u.toNat) ≤ site p M (pc + 1)) ∧ (p.isLeader u.toNat = false → site p M (pc + 1) = 5)) ∧
      (∀ r, IrOpView.ofInsn i = .callReg r → site p M (pc + 1) = 5)

theorem fits_spec {p : PackedIrProg} {M : Nat → UInt8} {pc : Nat} {op : IrOpView} (h : fits p M pc op = true) :
    touch op ≤ count (M pc) ∧ ∀ i ∈ next pc op, i < p.numSlots → M i = M pc := by
  unfold fits at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨h.1, fun i hi hn => (h.2 i hi).resolve_left (by omega)⟩

theorem checkFrom_spec {p : PackedIrProg} {M : Nat → UInt8} {text : Bool} : ∀ {n : Nat}, checkFrom p M text n = true →
    ∀ pc, pc < n → fits p M pc (p.getSlot pc) = true ∧ (text = true → textFits p M pc = true)
  | 0, _, _, h => by omega
  | n + 1, h, pc, hpc => by
    unfold checkFrom at h
    dsimp only at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
      by_cases e : pc = n
      · subst e; exact ⟨hc.1, fun ht => hc.2.resolve_left (by rw [ht]; decide)⟩
      · exact checkFrom_spec h pc (by omega)
    · exact absurd h (by decide)

theorem hasCallx_spec {p : PackedIrProg} : ∀ {n : Nat}, hasCallx p n = false → ∀ pc, pc < n → ∀ r, p.getSlot pc ≠ .callReg r
  | 0, _, _, h, _ => by omega
  | n + 1, h, pc, hpc, r => by
    unfold hasCallx at h
    simp only [Bool.or_eq_false_iff] at h
    by_cases e : pc = n
    · subst e; intro hr; rw [hr] at h; exact absurd h.1 (by simp)
    · exact hasCallx_spec h.2 pc (by omega) r

theorem closed_of_check {p : PackedIrProg} {M : Nat → UInt8} {text : Bool} (h : check p M text = true)
    (ht : text = true ∨ hasCallx p p.numSlots = false) : Closed p M := by
  unfold check at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have H := checkFrom_spec h2
  refine ⟨h1, fun pc hpc => (fits_spec (H pc hpc).1).1, fun pc hpc => (fits_spec (H pc hpc).1).2, fun ⟨q, r, hq, hr⟩ pc hpc hl he i hi => ?_⟩
  have ht : text = true := ht.resolve_right fun hn => hasCallx_spec hn q hq r hr
  have T := (H pc hpc).2 ht
  unfold textFits at T
  rw [hl, he, hi] at T
  simp only [Bool.false_or, Bool.and_eq_true] at T
  obtain ⟨t1, t2⟩ := fits_spec T.1
  refine ⟨t1, t2, fun u hu => ?_, fun r hr => ?_⟩
  · have T2 := T.2
    rw [hu] at T2
    dsimp only at T2
    refine ⟨fun hl => ?_, fun hl => ?_⟩ <;> rw [hl] at T2 <;> simpa using T2
  · have T2 := T.2
    rw [hr] at T2
    simpa using T2

theorem closed_all (p : PackedIrProg) : Closed p fun _ => all := by
  have c5 : count all = 5 := by decide
  have rk : ∀ r : Reg, rank r ≤ 5 := fun r => by
    unfold rank; split; · omega
    split
    · rename_i h; have : r.toNat < 11 := h; omega
    · omega
  have tk : ∀ op : IrOpView, touch op ≤ 5 := fun op => by
    unfold touch
    repeat' split
    all_goals first | exact rk _ | exact Nat.max_le.mpr ⟨rk _, rk _⟩ | omega
  have s5 : ∀ q, site p (fun _ => all) q = 5 := fun q => by unfold site; split <;> first | exact c5 | rfl
  exact ⟨by decide, fun _ _ => by rw [c5]; exact tk _, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ =>
    ⟨by rw [c5]; exact tk _, fun _ _ _ => rfl, fun _ _ => ⟨fun _ => by rw [s5, c5]; exact Nat.le_refl _, fun _ => s5 _⟩, fun _ _ => s5 _⟩⟩

/-- **The codes of a program are right.** -/
theorem closed (p : PackedIrProg) : Closed p (codeAt (frameSaves p)) := by
  unfold frameSaves
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    exact closed_of_check h.1 h.2
  · exact closed_all p

/-! ## 2. The call records of a run -/

/-- The registers of the innermost activation, `r6` first, the frame pointer as it was before the call moved it by `bump`. -/
def valOf (bump : UInt64) (vm : VmState) : Nat → UInt64
  | 0 => vm.getReg 6
  | 1 => vm.getReg 7
  | 2 => vm.getReg 8
  | 3 => vm.getReg 9
  | _ => vm.getReg 10 - bump

theorem valOf_congr {b : UInt64} {vm vm' : VmState} (h : vm'.regs = vm.regs) (k : Nat) : valOf b vm' k = valOf b vm k := by
  unfold valOf VmState.getReg; rw [h]

/-- What a call record holds of the caller, `r6` first. -/
def savedOf (f : CallFrame) : Nat → UInt64
  | 0 => f.savedR6
  | 1 => f.savedR7
  | 2 => f.savedR8
  | 3 => f.savedR9
  | _ => f.savedR10

/-- The caller's registers at the call, in the form of `valOf`. -/
def callerVal (bump : UInt64) (f : CallFrame) : Nat → UInt64
  | 0 => f.savedR6
  | 1 => f.savedR7
  | 2 => f.savedR8
  | 3 => f.savedR9
  | _ => f.savedR10 - bump

section
variable (p : PackedIrProg) (M : Nat → UInt8)

/-- There is a `callx`. -/
def HasCallx : Prop := ∃ pc r, pc < p.numSlots ∧ p.getSlot pc = .callReg r

/-- **The records of the active calls**, innermost first, below an activation with registers `g` that runs code of code `m`. -/
def Kept : List CallFrame → (Nat → UInt64) → UInt8 → Prop
  | [], _, m => outer m = true
  | f :: fs, g, m => count m ≤ site p M f.returnPc ∧ (∀ k, k < 5 → count m ≤ k → savedOf f k = g k) ∧
      (HasCallx p → f.returnPc < p.numSlots → p.isLeader f.returnPc = true) ∧
      ∃ m', (f.returnPc < p.numSlots → m' = M f.returnPc) ∧ Kept fs (callerVal (callFrameBump p.version p.cfg) f) m'

/-- A frame that a `callx` into the middle of a block made holds everything. -/
def Whole : List CallFrame → Prop
  | [] => True
  | f :: _ => site p M f.returnPc = 5

/-- **The guest invariant.** -/
structure Inv (st : PackedIrState) : Prop where
  regs : RegsWf st.vm
  cold : st.coldMidBlock = true → st.vm.pc < p.numSlots → HasCallx p ∧ Whole p M st.vm.frames.toList.reverse
  kept : ∃ m, (st.vm.pc < p.numSlots → m = M st.vm.pc) ∧ Kept p M st.vm.frames.toList.reverse (valOf (callFrameBump p.version p.cfg) st.vm) m
end

variable {p : PackedIrProg} {M : Nat → UInt8}

theorem Kept.regs {fs : List CallFrame} {g g' : Nat → UInt64} {m : UInt8} (h : Kept p M fs g m)
    (e : ∀ k, k < 5 → count m ≤ k → g' k = g k) : Kept p M fs g' m := by
  cases fs with
  | nil => exact h
  | cons f fs => exact ⟨h.1, fun k hk hm => (h.2.1 k hk hm).trans (e k hk hm).symm, h.2.2⟩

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

/-! ## 3. A slot writes what `touch` says -/

/-- Registers from rank `m` on are what they were in `vm`. -/
def Same (m : Nat) (vm vm' : VmState) : Prop := ∀ (b : UInt64) (k : Nat), k < 5 → m ≤ k → valOf b vm' k = valOf b vm k

theorem Same.of_regs {m : Nat} {vm vm' : VmState} (h : vm'.regs = vm.regs) : Same m vm vm' := fun _ k _ _ => valOf_congr h k

theorem Same.set {m : Nat} {vm vm' : VmState} (h : Same m vm vm') {d : Reg} (hd : rank d ≤ m) (v : UInt64) : Same m vm (vm'.setReg d v) := by
  intro b k hk hm
  rw [← h b k hk hm]
  have ne : ∀ r : Reg, k < rank r → r ≠ d := fun r hr e => by subst e; omega
  match k, hk with
  | 0, _ => exact vmState_getReg_setReg_ne _ d 6 v (ne 6 (by decide))
  | 1, _ => exact vmState_getReg_setReg_ne _ d 7 v (ne 7 (by decide))
  | 2, _ => exact vmState_getReg_setReg_ne _ d 8 v (ne 8 (by decide))
  | 3, _ => exact vmState_getReg_setReg_ne _ d 9 v (ne 9 (by decide))
  | 4, _ => exact congrArg (· - b) (vmState_getReg_setReg_ne _ d 10 v (ne 10 (by decide)))

theorem Same.congr {m : Nat} {vm vm' vm'' : VmState} (h : Same m vm vm') (e : vm''.regs = vm'.regs) : Same m vm vm'' :=
  fun b k hk hm => (Same.of_regs (m := m) e b k hk hm).trans (h b k hk hm)

theorem macro_same (p : PackedIrProg) (st : PackedIrState) (kind : MacroKind) (sp ct ca r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) :
    Next (fun s => Same (touch (.macroOp kind sp ct ca r0 r1 r2 r3 a0 a1)) st.vm s.vm) (stepMacroOp p st kind sp ct ca r0 r1 r2 r3 a0 a1) := by
  have h0 : ∀ m c, Same m st.vm { st.vm with cu := c } := fun m c => .of_regs rfl
  have one : ∀ {c v n}, Same (rank r0) st.vm ({ st with vm := { st.vm with cu := c } }.setReg r0 v n).vm :=
    ((h0 _ _).set (Nat.le_refl _) _).congr rfl
  cases kind with
  | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 =>
    simp only [stepMacroOp, stepMacroFixed]
    exact .macroCond one
  | u128Add | u128Sub =>
    simp only [stepMacroOp]
    exact .macroCond ((((h0 _ _).set (Nat.le_max_left _ _) _).set (Nat.le_max_right _ _) _).congr rfl)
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
    exact .span ((((h0 _ _).set (Nat.le_max_left _ _) _).set (Nat.le_max_right _ _) _).congr rfl)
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

theorem stepOpView_same (p : PackedIrProg) (sys : SyscallHandler) (op : IrOpView) (st : PackedIrState) (cold : Bool)
    (hni : ∀ t, op ≠ .callImm t) (hns : ∀ h, op ≠ .callSyscall h) (hnr : ∀ r, op ≠ .callReg r) (hnx : op ≠ .exit) :
    Next (fun s => Same (touch op) st.vm s.vm) (stepOpView p sys op st cold) := by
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
    · exact ((h0 _ _).set (Nat.le_refl _) _).congr rfl
    · exact .of_regs rfl
  | checkedWindow ws =>
    simp only [stepOpView, PackedIrState.setWin]
    split <;> exact .cont (.of_regs rfl)
  | alu64Imm | alu64Reg | alu32Imm | alu32Reg | ldx | fastFrameLoad | fastWinLoad =>
    simp only [stepOpView]; split
    · exact .halt
    · exact .cont (((h0 _ _).set (Nat.le_refl _) _).congr rfl)
  | endian | lddw => exact .cont (((h0 _ _).set (Nat.le_refl _) _).congr rfl)
  | frameBump => exact .cont (((h0 _ _).set (d := 10) (show rank 10 ≤ 5 by decide) _).congr rfl)
  | stx | stImm | fastFrameStoreReg | fastFrameStoreImm | fastWinStoreReg | fastWinStoreImm =>
    simp only [stepOpView]; split
    · exact .halt
    · exact .cont (.of_regs rfl)
  | ja | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg => exact .cont (.of_regs rfl)

/-- An instruction of the text stays in its activation and goes where `next` says, unless it calls or returns. -/
theorem insn_local (p : PackedIrProg) (sys : SyscallHandler) (i : Insn) (st : PackedIrState)
    (hni : ∀ t, IrOpView.ofInsn i ≠ .callImm t) (hns : ∀ h, IrOpView.ofInsn i ≠ .callSyscall h) (hnr : ∀ r, IrOpView.ofInsn i ≠ .callReg r)
    (hnx : IrOpView.ofInsn i ≠ .exit) :
    Next (fun s => s.vm.frames = st.vm.frames ∧ s.vm.pc ∈ next st.vm.pc (.ofInsn i)) (stepOpView p sys (.ofInsn i) st true) := by
  cases i with
  | callImm t => exact absurd rfl (hni _)
  | callSyscall h => exact absurd rfl (hns h)
  | callReg r => exact absurd rfl (hnr r)
  | exit => exact absurd rfl hnx
  | ja | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg =>
    simp only [IrOpView.ofInsn, stepOpView, next, Reach.successors]
    refine .cont ⟨rfl, ?_⟩
    first
      | exact List.mem_singleton.mpr rfl
      | (show (if _ then _ else _) ∈ _
         split
         · exact List.mem_cons_self
         · exact List.mem_cons_of_mem _ List.mem_cons_self)
  | _ =>
    simp only [IrOpView.ofInsn, stepOpView, next, Reach.successors]
    first
      | exact .cont ⟨rfl, List.mem_singleton.mpr rfl⟩
      | (split <;> first | exact .halt | exact .cont ⟨rfl, List.mem_singleton.mpr rfl⟩)

theorem edge_mem {pc i : Nat} (h : HasFlowEdge p pc i) : i ∈ next pc (p.getSlot pc) := by
  unfold HasFlowEdge at h
  cases hop : p.getSlot pc <;> rw [hop] at h
  all_goals try solve
    | exact False.elim h
    | simpa only [next, Reach.successors, IrOpView.slotStride, IrOpView.slotSpan, List.mem_cons, List.not_mem_nil, or_false] using h
  rename_i k sp _ _ _ _ _ _ _ _
  have hz : (sp.toNat == 0) = (sp == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact @UInt8.toNat_inj sp 0
  cases k <;> simpa [next, Reach.successors, IrOpView.slotStride, IrOpView.slotSpan, hz] using h

/-! ## 4. Every step keeps the invariant -/

section Step
variable {sys : SyscallHandler}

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

/-- The record a call makes. -/
def record (vm : VmState) (q : Nat) : CallFrame :=
  { savedR6 := vm.getReg 6, savedR7 := vm.getReg 7, savedR8 := vm.getReg 8, savedR9 := vm.getReg 9, savedR10 := vm.getReg 10, returnPc := q }

/-- **A call pushes a record.** -/
theorem Kept.push {fs : List CallFrame} {vm : VmState} (hw : RegsWf vm) {m m0 : UInt8} {q : Nat}
    (h : Kept p M fs (valOf (callFrameBump p.version p.cfg) vm) m) (h0 : count m0 ≤ site p M (q + 1))
    (hback : q + 1 < p.numSlots → m = M (q + 1)) (hl : HasCallx p → q + 1 < p.numSlots → p.isLeader (q + 1) = true) :
    Kept p M (record vm (q + 1) :: fs)
      (valOf (callFrameBump p.version p.cfg) (vm.setReg 10 (vm.getReg 10 + callFrameBump p.version p.cfg))) m0 := by
  refine ⟨h0, fun k hk _ => ?_, hl, m, hback, h.regs fun k _ _ => ?_⟩
  · have ne : ∀ r : Reg, r ≠ 10 → vm.getReg r = (vm.setReg 10 (vm.getReg 10 + callFrameBump p.version p.cfg)).getReg r :=
      fun r h => (vmState_getReg_setReg_ne _ 10 r _ h).symm
    match k, hk with
    | 0, _ => exact ne 6 (by decide)
    | 1, _ => exact ne 7 (by decide)
    | 2, _ => exact ne 8 (by decide)
    | 3, _ => exact ne 9 (by decide)
    | 4, _ =>
      show vm.getReg 10 = (vm.setReg 10 _).getReg 10 - _
      rw [vmState_getReg_setReg_self _ _ _ (Nat.lt_of_lt_of_le (by decide) hw), UInt64.add_sub_cancel]
  · match k with | 0 | 1 | 2 | 3 | _ + 4 => rfl

/-- The registers after a return are the ones of the record. -/
theorem popped_regs {vm : VmState} (b : UInt64) (f : CallFrame) (hw : RegsWf vm) :
    RegsWf ((((vm.setReg 6 f.savedR6).setReg 7 f.savedR7).setReg 8 f.savedR8).setReg 9 f.savedR9 |>.setReg 10 f.savedR10) ∧
      ∀ k, k < 5 → valOf b ((((vm.setReg 6 f.savedR6).setReg 7 f.savedR7).setReg 8 f.savedR8).setReg 9 f.savedR9 |>.setReg 10 f.savedR10) k =
        callerVal b f k := by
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
  | 4, _ => exact congrArg (· - b) (self w9 10 _ (by decide))

/-- What the code `m` of an activation has to allow for the operation `op` it runs at slot `pc`. -/
structure Takes (p : PackedIrProg) (M : Nat → UInt8) (m : UInt8) (pc : Nat) (op : IrOpView) (cold : Bool) : Prop where
  back    : op ≠ .exit → pc + 1 < p.numSlots → m = M (pc + 1)
  lead    : op ≠ .exit → HasCallx p → pc + 1 < p.numSlots → p.isLeader (pc + 1) = true
  call    : ∀ u, op = .callImm u → (cold = false ∨ p.isLeader u.toNat = true → count (M u.toNat) ≤ site p M (pc + 1)) ∧
    (cold = true → p.isLeader u.toNat = false → site p M (pc + 1) = 5)
  callReg : ∀ r, op = .callReg r → HasCallx p ∧ site p M (pc + 1) = 5
  syscall : ∀ h, op = .callSyscall h → 4 ≤ count m

/-- Calls, syscalls and `exit` keep the invariant, whether the guest runs the slots or the text. -/
theorem transfer_inv (hpc : SyscallPcWf sys) (hfp : ∀ {h st st'}, sys h st = .cont st' → st'.getReg 10 = st.getReg 10)
    {st : PackedIrState} (hw : RegsWf st.vm) {m : UInt8} {cold : Bool} (hcold : cold = true → HasCallx p ∧ Whole p M st.vm.frames.toList.reverse)
    (hK : Kept p M st.vm.frames.toList.reverse (valOf (callFrameBump p.version p.cfg) st.vm) m) {op : IrOpView} (E : Takes p M m st.vm.pc op cold)
    (hop : (∃ t, op = .callImm t) ∨ (∃ h, op = .callSyscall h) ∨ (∃ r, op = .callReg r) ∨ op = .exit) :
    Next (Inv p M) (stepOpView p sys op st cold) := by
  rcases hop with ⟨t, rfl⟩ | ⟨h, rfl⟩ | ⟨r, rfl⟩ | rfl
  · simp only [stepOpView]
    split; · exact .halt
    split; · exact .halt
    obtain ⟨e1, e2⟩ := E.call t rfl
    have hsite : count (M t.toNat) ≤ site p M (st.vm.pc + 1) := by
      by_cases hc : cold = false ∨ p.isLeader t.toNat = true
      · exact e1 hc
      · simp only [not_or, Bool.not_eq_false, Bool.not_eq_true] at hc
        rw [e2 hc.1 hc.2]; exact count_le _
    refine .cont ⟨setReg_preserves_regsWf _ _ _ hw, fun hc _ => ?_, M t.toNat, fun _ => rfl, ?_⟩
    · have hc : (cold && !p.isLeader t.toNat) = true := hc
      obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp hc
      refine ⟨(hcold c1).1, ?_⟩
      show Whole p M (Array.toList (Array.push _ _)).reverse
      rw [reverse_push]
      exact e2 c1 (by simpa using c2)
    · show Kept p M (Array.toList (Array.push _ _)).reverse _ _
      rw [reverse_push]
      exact hK.push (vm := st.vm) hw hsite (E.back (fun h => nomatch h)) (E.lead (fun h => nomatch h))
  · simp only [stepOpView, IrOpView.slotSpan]
    cases hs : sys h { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
    | halt _ _ => exact .halt
    | cont vm' =>
      obtain ⟨g1, g2, g3⟩ := hpc h _ vm' (show RegsWf { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } from hw) hs
      have g2 : vm'.pc = st.vm.pc + 1 := g2
      refine .cont ⟨g1, fun hc _ => ?_, m, fun hn => ?_, ?_⟩
      · have hc : (cold && !p.isLeader vm'.pc) = true := hc
        show _ ∧ Whole p M vm'.frames.toList.reverse
        rw [g3]; exact hcold (Bool.and_eq_true_iff.mp hc).1
      · have hn : vm'.pc < p.numSlots := hn
        show m = M vm'.pc
        rw [g2] at hn ⊢; exact E.back (fun h => nomatch h) hn
      · show Kept p M vm'.frames.toList.reverse (valOf _ vm') m
        rw [g3]
        refine hK.regs fun k hk hm => ?_
        have := E.syscall h rfl
        obtain rfl : k = 4 := by omega
        exact congrArg (· - callFrameBump p.version p.cfg) (hfp (st := { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 }) hs)
  · simp only [stepOpView]
    split; · exact .halt
    split; · exact .halt
    split; · exact .halt
    obtain ⟨e1, e2⟩ := E.callReg r rfl
    refine .cont ⟨setReg_preserves_regsWf _ _ _ hw, fun _ _ => ⟨e1, ?_⟩, M _, fun _ => rfl, ?_⟩
    · show Whole p M (Array.toList (Array.push _ _)).reverse
      rw [reverse_push]; exact e2
    · show Kept p M (Array.toList (Array.push _ _)).reverse _ _
      rw [reverse_push]
      exact hK.push (vm := st.vm) hw (by rw [e2]; exact count_le _) (E.back (fun h => nomatch h)) (E.lead (fun h => nomatch h))
  · simp only [stepOpView]
    split
    · rename_i hp
      have hp : st.vm.frames.size > 0 := hp
      rw [reverse_pop hp] at hK
      obtain ⟨-, -, hl, m', h2, h3⟩ := hK
      have key : ∀ v : VmState, (RegsWf v ∧ ∀ k, k < 5 → valOf (callFrameBump p.version p.cfg) v k =
            callerVal (callFrameBump p.version p.cfg) st.vm.frames.back! k) →
          Next (Inv p M) (.cont (PackedIrState.clearWins { v with frames := st.vm.frames.pop, pc := st.vm.frames.back!.returnPc }
            (cold && !p.isLeader st.vm.frames.back!.returnPc))) := fun v ⟨g1, g2⟩ => by
        refine .cont ⟨g1, fun hc hn => ?_, m', h2, h3.regs fun k hk _ => (valOf_congr (vm := v) rfl k).trans (g2 k hk)⟩
        have hc : (cold && !p.isLeader st.vm.frames.back!.returnPc) = true := hc
        obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp hc
        rw [hl (hcold c1).1 hn] at c2; exact absurd c2 (by decide)
      exact key _ (popped_regs (vm := { st.vm with cu := st.vm.cu - 1 }) _ st.vm.frames.back! hw)
    · exact .halt

theorem after_lead {q : Nat} (h : afterB p (q + 1) = true) (hn : q + 1 < p.numSlots) : p.isLeader (q + 1) = true := by
  simp only [afterB, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.resolve_left (by omega)

theorem step_inv (C : Closed p M) (hT : HasCallx p → TextWf p) (hpc : SyscallPcWf sys)
    (hfp : ∀ {h st st'}, sys h st = .cont st' → st'.getReg 10 = st.getReg 10) {st : PackedIrState} (I : Inv p M st) :
    Next (Inv p M) (stepPackedIr p sys st) := by
  obtain ⟨hw, h2, m, h1, h3⟩ := I
  unfold stepPackedIr
  split; · exact .halt
  split; · exact .halt
  rename_i hge
  have hlt : st.vm.pc < p.numSlots := by omega
  have hm := h1 hlt
  split
  · -- the text
    rename_i hc
    obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp hc
    have hcold := h2 c1 hlt
    have hlead : p.isLeader st.vm.pc = false := by simpa using c2
    split; · exact .halt
    rename_i he
    have he : (p.getSlot st.vm.pc == .empty) = false := by simpa using he
    split
    · rename_i i hi
      obtain ⟨t1, t2, t3, t4⟩ := C.text hcold.1 _ hlt hlead he i hi
      have hflow := (hT hcold.1).words _ hlt he i hi
      by_cases hop : (∃ t, IrOpView.ofInsn i = .callImm t) ∨ (∃ h, IrOpView.ofInsn i = .callSyscall h) ∨ (∃ r, IrOpView.ofInsn i = .callReg r) ∨
          IrOpView.ofInsn i = .exit
      · refine transfer_inv hpc hfp hw (fun _ => hcold) h3 ⟨fun hx hn => ?_, fun hx _ hn => ?_, fun u hu => ⟨fun hl => ?_, fun _ hl => ?_⟩,
          fun r hr => ⟨hcold.1, t4 r hr⟩, fun h hh => ?_⟩ hop
        · refine hm.trans (t2 _ ?_ hn).symm
          rcases hop with ⟨t, e⟩ | ⟨h, e⟩ | ⟨r, e⟩ | e
          · rw [e]; simp [next]
          · rw [e]; simp [next, Reach.successors, IrOpView.slotStride]
          · rw [e]; simp [next]
          · exact absurd e hx
        · refine after_lead ?_ hn
          cases i with
          | callImm t => simp only [flowB, Bool.and_eq_true] at hflow; exact hflow.2
          | callReg r => exact hflow
          | callSyscall h => exact hflow
          | exit => exact absurd rfl hx
          | _ => simp [IrOpView.ofInsn] at hop
        · exact (t3 u hu).1 (hl.resolve_left (by decide))
        · exact (t3 u hu).2 hl
        · rw [hh] at t1; rw [hm]; exact t1
      · simp only [not_or, not_exists] at hop
        obtain ⟨o1, o2, o3, o4⟩ := hop
        have hf := insn_local p sys i st o1 o2 o3 o4
        have hs := stepOpView_same p sys (.ofInsn i) st true o1 o2 o3 o4
        have hr := fun s => stepOpView_preserves_regsWf p sys hpc (.ofInsn i) (st := st) (st' := s) true hw
        refine ((hf.and hs).and (Q := fun s => RegsWf s.vm) ⟨fun s e => (hr s).1 e, fun n s sv e => (hr s).2 n sv e⟩).mono ?_
        rintro s ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩
        refine ⟨f4, fun _ _ => by rw [f1]; exact hcold, m, fun hn => hm.trans (t2 _ f2 hn).symm, ?_⟩
        rw [f1]
        exact h3.regs fun k hk hk' => f3 _ k hk (by rw [hm] at hk'; omega)
    · exact .halt
  · by_cases hop : (∃ t, p.getSlot st.vm.pc = .callImm t) ∨ (∃ h, p.getSlot st.vm.pc = .callSyscall h) ∨ (∃ r, p.getSlot st.vm.pc = .callReg r) ∨
        p.getSlot st.vm.pc = .exit
    · have own := C.own _ hlt
      refine transfer_inv (cold := false) (st := { st with coldMidBlock := false }) (m := m) hpc hfp hw (fun h => nomatch h) h3
        ⟨fun hx hn => ?_, fun hx hR hn => ?_, fun u hu => ⟨fun _ => ?_, fun h => nomatch h⟩, fun r hr => ⟨⟨_, r, hlt, hr⟩, ?_⟩, fun h hh => ?_⟩ hop
      · refine hm.trans (C.flow _ hlt _ ?_ hn).symm
        rcases hop with ⟨t, e⟩ | ⟨h, e⟩ | ⟨r, e⟩ | e
        · rw [e]; simp [next]
        · rw [e]; simp [next, Reach.successors, IrOpView.slotStride]
        · rw [e]; simp [next]
        · exact absurd e hx
      · refine after_lead ((hT hR).calls _ hlt ?_) hn
        rcases hop with ⟨t, e⟩ | ⟨h, e⟩ | ⟨r, e⟩ | e
        · rw [e]; rfl
        · rw [e]; rfl
        · rw [e]; rfl
        · exact absurd e hx
      · unfold site; rw [Nat.add_sub_cancel, hu]; exact Nat.le_refl _
      · unfold site; rw [Nat.add_sub_cancel, hr]
      · rw [hh] at own; rw [hm]; exact own
    · simp only [not_or, not_exists] at hop
      obtain ⟨o1, o2, o3, o4⟩ := hop
      have hf := fun s => stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot st.vm.pc) (st' := s) (st := { st with coldMidBlock := false }) rfl o1 o2 o3 o4
      have he := fun s => stepOpView_hasFlowEdge p sys { st with coldMidBlock := false } s st.vm.pc rfl o1 o2 o3 o4
      have hr := fun s => stepOpView_preserves_regsWf p sys hpc (p.getSlot st.vm.pc) (st := { st with coldMidBlock := false }) (st' := s) false hw
      have hs := stepOpView_same p sys (p.getSlot st.vm.pc) { st with coldMidBlock := false } false o1 o2 o3 o4
      refine Next.mono (((Next.and (P := fun s => s.coldMidBlock = false ∧ s.vm.frames = st.vm.frames) ⟨fun s e => (hf s).1 e, fun n s sv e => (hf s).2 n sv e⟩
        (Q := fun s => HasFlowEdge p st.vm.pc s.vm.pc) ⟨fun s e => (he s).1 e, fun n s sv e => (he s).2 n sv e⟩).and
        (Q := fun s => RegsWf s.vm) ⟨fun s e => (hr s).1 e, fun n s sv e => (hr s).2 n sv e⟩).and hs) ?_
      rintro s ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩
      refine ⟨f4, fun hc => (by rw [f1] at hc; cases hc), m, fun hn => hm.trans (C.flow _ hlt _ (edge_mem f3) hn).symm, ?_⟩
      rw [f2]
      exact h3.regs fun k hk hk' => f5 _ k hk (by have := C.own _ hlt; rw [hm] at hk'; omega)

end Step

/-! ## 5. What an `exit` finds -/

/-- **What the innermost frame is good for** at a slot of code `M pc`. -/
structure AtExit (p : PackedIrProg) (M : Nat → UInt8) (st : PackedIrState) : Prop where
  /-- The program ends only where the code says that it may. -/
  last  : st.vm.frames.size = 0 → outer (M st.vm.pc) = true
  holds : st.vm.frames.size > 0 → count (M st.vm.pc) ≤ site p M st.vm.frames.back!.returnPc
  /-- What the frame need not hold has not changed. -/
  kept  : st.vm.frames.size > 0 → ∀ k, k < 5 → count (M st.vm.pc) ≤ k →
    savedOf st.vm.frames.back! k = valOf (callFrameBump p.version p.cfg) st.vm k
  /-- An `exit` out of the middle of a block takes everything. -/
  whole : st.coldMidBlock = true → st.vm.frames.size > 0 → site p M st.vm.frames.back!.returnPc = 5

theorem Inv.atCu {st : PackedIrState} (c : Int64) (I : Inv p M st) :
    Inv p M { st with vm := { st.vm with cu := c } } := ⟨I.regs, I.cold, I.kept⟩

theorem atExit_of_inv {st : PackedIrState} (I : Inv p M st) (hlt : st.vm.pc < p.numSlots) :
    AtExit p M st := by
  obtain ⟨-, hc, m, hm, hK⟩ := I
  cases hm hlt
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_, fun hcold h0 => ?_⟩
  · rw [Array.eq_empty_of_size_eq_zero h0] at hK; exact hK
  · rw [reverse_pop h0] at hK; exact hK.1
  · rw [reverse_pop h0] at hK; exact hK.2.1
  · have := (hc hcold hlt).2
    rw [reverse_pop h0] at this; exact this

theorem kept_of_nearly {sys : SyscallHandler} (wf : TargetIrWf p) (hsys : TargetSyscallWf sys) {st : PackedIrState}
    (h : Reach.Nearly p sys st) (hlt : st.vm.pc < p.numSlots) : AtExit p (codeAt (frameSaves p)) st := by
  refine atExit_of_inv ?_ hlt
  clear hlt
  induction h with
  | entry he => exact ⟨he.regsWf, fun h => (by cases h), _, fun _ => rfl, by rw [he.frames, he.pc]; exact (closed p).entry⟩
  | next _ hs ih => exact (step_inv (closed p) wf.text hsys.pcWf hsys.fp ih).1 _ hs
  | span _ hs ih => exact (step_inv (closed p) wf.text hsys.pcWf hsys.fp ih).2 _ _ _ hs
  | units c _ ih => exact ih.atCu c

#trjitt_verify_axioms Inv.atCu
#trjitt_verify_axioms atExit_of_inv
#trjitt_verify_axioms kept_of_nearly

end Trjitt.Backend.FrameSaves
