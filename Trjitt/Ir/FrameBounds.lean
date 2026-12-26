import Trjitt.AxiomGate
import Trjitt.Ir.FrameOps
import Trjitt.Ir.OperandWf

/-!
# Unchecked frame accesses stay inside the guest stack (`Trjitt.Ir.FrameBounds`)

In a fixed-frame version `r10` is a function of the call depth: `top + depth * bump`, where
`top` is its value at entry. `FrameInv` states that together with the saved `r10` of every
caller, and `stepPackedIr_frameInv` proves that every step preserves it. The depth is below
`maxCallDepth`, so `StackCovers` (checked by the host entry points before native code runs)
bounds every `.fastFrame*` address: `frameAccess_in_stack`.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf

/-! ## 1. The invariant -/

/-- Deepest frame index a program can reach: `callImm`/`callReg` halt at `maxCallDepth`. -/
def maxFrameIdx (cfg : AgaveConfig) : Nat := cfg.maxCallDepth - 1

structure FrameInv (ver : Version) (cfg : AgaveConfig) (top : UInt64) (vm : VmState) : Prop where
  regs  : RegsWf vm
  r10   : vm.getReg 10 = top + UInt64.ofNat vm.frames.size * callFrameBump ver cfg
  saved : ∀ i, i < vm.frames.size →
    (vm.frames[i]!).savedR10 = top + UInt64.ofNat i * callFrameBump ver cfg
  depth : vm.frames.size ≤ maxFrameIdx cfg

/-- A syscall handler that leaves the frame pointer alone. -/
def SyscallKeepsR10 (sys : SyscallHandler) : Prop :=
  ∀ hash st st', sys hash st = .cont st' → st'.getReg 10 = st.getReg 10

variable {ver : Version} {cfg : AgaveConfig} {top : UInt64}

theorem FrameInv.congr {vm vm' : VmState} (h : FrameInv ver cfg top vm)
    (hr : vm'.regs = vm.regs) (hf : vm'.frames = vm.frames) : FrameInv ver cfg top vm' where
  regs := by unfold RegsWf; rw [hr]; exact h.regs
  r10 := by unfold VmState.getReg; rw [hr, hf]; exact h.r10
  saved := by rw [hf]; exact h.saved
  depth := by rw [hf]; exact h.depth

theorem FrameInv.setReg {vm : VmState} (h : FrameInv ver cfg top vm) {d : Reg} (v : UInt64)
    (hd : d.toNat < 10) : FrameInv ver cfg top (vm.setReg d v) where
  regs := setReg_preserves_regsWf _ _ _ h.regs
  r10 := by
    rw [vmState_getReg_setReg_ne vm d 10 v (fun he => by subst he; exact absurd hd (by decide))]
    exact h.r10
  saved := h.saved
  depth := h.depth

theorem FrameInv.push {vm : VmState} (h : FrameInv ver cfg top vm) (fr : CallFrame)
    (hs : fr.savedR10 = vm.getReg 10) (hd : ¬ vm.frames.size + 1 ≥ cfg.maxCallDepth) (pc : Nat) :
    FrameInv ver cfg top
      { vm.setReg 10 (vm.getReg 10 + callFrameBump ver cfg) with
        frames := vm.frames.push fr, pc := pc } where
  regs := setReg_preserves_regsWf vm 10 (vm.getReg 10 + callFrameBump ver cfg) h.regs
  r10 := by
    have hlt : (10 : Reg).toNat < vm.regs.size := Nat.lt_of_lt_of_le (by decide) h.regs
    change (vm.setReg 10 (vm.getReg 10 + callFrameBump ver cfg)).getReg 10 = _
    rw [vmState_getReg_setReg_self _ _ _ hlt, h.r10]
    simp only [Array.size_push, UInt64.ofNat_add, UInt64.add_mul, UInt64.add_assoc]
    congr 2
    exact (UInt64.one_mul _).symm
  saved := fun i hi => by
    simp only [Array.size_push] at hi
    by_cases he : i < vm.frames.size
    · have hg : (vm.frames.push fr)[i]! = vm.frames[i]! := by
        rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i he, Array.getElem_push_lt he]
      change ((vm.frames.push fr)[i]!).savedR10 = _
      rw [hg]; exact h.saved i he
    · have hi' : i = vm.frames.size := by omega
      subst hi'
      change ((vm.frames.push fr)[vm.frames.size]!).savedR10 = _
      rw [getElem!_pos _ _ (by simp), Array.getElem_push_eq, hs, h.r10]
  depth := by simp only [Array.size_push, maxFrameIdx]; omega

theorem FrameInv.pop {vm : VmState} (h : FrameInv ver cfg top vm) (hpos : vm.frames.size > 0)
    (v6 v7 v8 v9 : UInt64) (pc : Nat) :
    FrameInv ver cfg top
      { ((((vm.setReg 6 v6).setReg 7 v7).setReg 8 v8).setReg 9 v9).setReg 10
          (vm.frames.back!).savedR10 with frames := vm.frames.pop, pc := pc } where
  regs := setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _
    (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ h.regs))))
  r10 := by
    have hw : RegsWf ((((vm.setReg 6 v6).setReg 7 v7).setReg 8 v8).setReg 9 v9) :=
      setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _
        (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ h.regs)))
    change (VmState.setReg _ 10 (vm.frames.back!).savedR10).getReg 10 = _
    rw [vmState_getReg_setReg_self _ _ _ (Nat.lt_of_lt_of_le (by decide) hw)]
    have hb : vm.frames.back! = vm.frames[vm.frames.size - 1]! := by simp [Array.back!]
    rw [hb, h.saved _ (by omega)]
    simp only [Array.size_pop]
  saved := fun i hi => by
    simp only [Array.size_pop] at hi
    change ((vm.frames.pop)[i]!).savedR10 = _
    rw [getElem!_pos _ i (by simp; omega), Array.getElem_pop, ← getElem!_pos vm.frames i (by omega)]
    exact h.saved i (by omega)
  depth := by simp only [Array.size_pop]; have := h.depth; omega

/-! ## 2. Every step preserves it -/

/-- Every state a step continues in satisfies `P`. -/
private def Keeps (P : VmState → Prop) (out : PackedStepOutcome) : Prop :=
  (∀ st', out = .cont st' → P st'.vm) ∧ (∀ st' extra sv, out = .contSpan extra st' sv → P st'.vm)

private theorem Keeps.halt {P : VmState → Prop} {c : ExitCode} {vm : VmState} :
    Keeps P (.halt c vm) :=
  ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

private theorem Keeps.cont {P : VmState → Prop} {st : PackedIrState} (h : P st.vm) :
    Keeps P (.cont st) :=
  ⟨fun _ e => (by injection e with e; subst e; exact h), fun _ _ _ e => (by cases e)⟩

private theorem Keeps.contSpan {P : VmState → Prop} {st : PackedIrState} {n : Nat}
    {sv : Nat → VmState} (h : P st.vm) : Keeps P (.contSpan n st sv) :=
  ⟨fun _ e => (by cases e), fun _ _ _ e => (by injection e with _ e _; subst e; exact h)⟩

private theorem Keeps.macroCond {P : VmState → Prop} {st next : PackedIrState} {cost : Nat}
    {ooc : Nat → Nat} (h : P next.vm) : Keeps P (stepMacroCond st cost ooc next) := by
  dsimp only [stepMacroCond]
  split
  · split
    · exact Keeps.halt
    · exact ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  · split
    · exact Keeps.cont h
    · exact Keeps.contSpan h

private theorem Keeps.macroFault {P : VmState → Prop} {st : PackedIrState} {i : Nat}
    {c : ExitCode} {vm : VmState} {memAt : Nat → GuestMem} :
    Keeps P (stepMacroFaultAt st i c vm memAt) := by
  dsimp only [stepMacroFaultAt]
  split <;> split <;>
    first
      | exact Keeps.halt
      | exact ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

private theorem wreg_lt {r : UInt8} (h : wregOk r = true) : r.toNat < 10 := by
  simpa only [wregOk, decide_eq_true_eq] using h

private theorem stepOpView_keeps (prog : PackedIrProg) (sys : SyscallHandler)
    (hver : prog.version.manualStackFrameBump = false)
    (hsys : SyscallPcWf sys) (hsys10 : SyscallKeepsR10 sys) (op : IrOpView) {n pc : Nat}
    (hok : op.operandOk prog.version n pc = true) (hfr : FrameOpOk prog.version prog.cfg op)
    {st : PackedIrState} (cold : Bool)
    (h : FrameInv prog.version prog.cfg top st.vm) :
    Keeps (FrameInv prog.version prog.cfg top) (stepOpView prog sys op st cold) := by
  have h1 : FrameInv prog.version prog.cfg top { st.vm with cu := st.vm.cu - 1 } := h.congr rfl rfl
  cases op with
  | empty => exact Keeps.halt
  | alu64Imm aop dst imm =>
    simp only [IrOpView.operandOk, hver, Bool.and_false, Bool.or_false] at hok
    simp only [stepOpView]; split
    · exact Keeps.halt
    · exact Keeps.cont ((h1.setReg _ (wreg_lt hok)).congr rfl rfl)
  | alu64Reg _ dst _ | alu32Imm _ dst _ | alu32Reg _ dst _ =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok
    simp only [stepOpView]; split
    · exact Keeps.halt
    · exact Keeps.cont ((h1.setReg _ (wreg_lt (by first | exact hok.1.1 | exact hok.1))).congr rfl rfl)
  | endian _ dst =>
    simp only [IrOpView.operandOk] at hok
    exact Keeps.cont ((h1.setReg _ (wreg_lt hok)).congr rfl rfl)
  | lddw dst _ =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok
    exact Keeps.cont ((h1.setReg _ (wreg_lt hok.1)).congr rfl rfl)
  | frameBump _ => exact absurd (hver.symm.trans hfr) (by decide)
  | ldx _ dst _ _ =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok
    simp only [stepOpView]; split
    · exact Keeps.halt
    · exact Keeps.cont ((h1.setReg _ (wreg_lt hok.1)).congr rfl rfl)
  | fastFrameLoad _ dst _ =>
    simp only [IrOpView.operandOk] at hok
    simp only [stepOpView]; split
    · exact Keeps.halt
    · exact Keeps.cont ((h1.setReg _ (wreg_lt hok)).congr rfl rfl)
  | fastWinLoad _ _ dst _ _ _ =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok
    simp only [stepOpView]; split
    · exact Keeps.halt
    · exact Keeps.cont ((h1.setReg _ (wreg_lt hok.1.2)).congr rfl rfl)
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact Keeps.halt
    · exact Keeps.cont (h1.congr rfl rfl)
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    exact Keeps.cont (h1.congr rfl rfl)
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView]
    refine Keeps.cont ?_
    unfold PackedIrState.setWin; split <;> exact h1.congr rfl rfl
  | callImm _ =>
    simp only [stepOpView]
    split; · exact Keeps.halt
    split; · exact Keeps.halt
    rename_i hd
    exact Keeps.cont ((h1.push _ rfl hd _).congr rfl rfl)
  | callSyscall hash =>
    simp only [stepOpView, IrOpView.slotSpan]
    cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
    | halt _ _ => exact Keeps.halt
    | cont vm' =>
      obtain ⟨hw, -, hf⟩ := hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' h.regs hs
      have h10 := hsys10 hash _ vm' hs
      refine Keeps.cont ⟨hw, ?_, ?_, ?_⟩
      · change vm'.getReg 10 = top + UInt64.ofNat vm'.frames.size * _
        rw [h10, hf]; exact h.r10
      · change ∀ i, i < vm'.frames.size → (vm'.frames[i]!).savedR10 = _
        rw [hf]; exact h.saved
      · change vm'.frames.size ≤ _
        rw [hf]; exact h.depth
  | callReg _ =>
    simp only [stepOpView]
    split; · exact Keeps.halt
    rename_i hd
    split; · exact Keeps.halt
    split; · exact Keeps.halt
    exact Keeps.cont ((h1.push _ rfl hd _).congr rfl rfl)
  | exit =>
    simp only [stepOpView]; split
    · rename_i hp
      exact Keeps.cont ((h1.pop hp _ _ _ _ _).congr rfl rfl)
    · exact Keeps.halt
  | nop _ => exact Keeps.macroCond (h.congr rfl rfl)
  | fusedCmpBranch _ _ _ _ dst _ _ _ _ =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok
    have hd := wreg_lt hok.1.1.1.1.2
    simp only [stepOpView]
    split; · exact Keeps.halt
    split; · exact Keeps.halt
    refine Keeps.contSpan ?_
    split
    · exact (h1.setReg _ hd).congr rfl rfl
    · exact h1.congr rfl rfl
  | macroOp kind _ _ _ r0 r1 r2 r3 arg0 _ =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok
    have hm := hok.1.1
    simp only [stepOpView]
    cases kind with
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 =>
      have hr : r0.toNat < 10 := by
        simp only [macroOperandOk, Bool.and_eq_true, wregOk, decide_eq_true_eq] at hm
        omega
      simp only [stepMacroOp, stepMacroFixed]
      exact Keeps.macroCond ((FrameInv.setReg (vm := { st.vm with cu := _ }) (h.congr rfl rfl) _ hr).congr rfl rfl)
    | u128Add | u128Sub =>
      have hr : r0.toNat < 10 ∧ r1.toNat < 10 := by
        simp only [macroOperandOk, Bool.and_eq_true, wregOk, decide_eq_true_eq] at hm
        exact ⟨hm.1.1.1.1, hm.1.1.1.2⟩
      simp only [stepMacroOp]
      exact Keeps.macroCond (((FrameInv.setReg (vm := { st.vm with cu := _ }) (h.congr rfl rfl) _
        hr.1).setReg _ hr.2).congr rfl rfl)
    | constUdiv64 | constUdiv32 =>
      have hr : r0.toNat < 10 := by
        simp only [macroOperandOk, Bool.and_eq_true, wregOk, decide_eq_true_eq] at hm
        exact hm.1
      simp only [stepMacroOp, stepMacroFixed]
      repeat' split
      all_goals first
        | exact Keeps.halt
        | exact Keeps.macroCond ((FrameInv.setReg (vm := { st.vm with cu := _ }) (h.congr rfl rfl) _ hr).congr rfl rfl)
    | pubkeyEqBranch =>
      simp only [stepMacroOp]; split
      · split
        · exact Keeps.macroCond (h.congr rfl rfl)
        · exact Keeps.halt
      · split
        · split
          · exact Keeps.macroCond (h.congr rfl rfl)
          all_goals exact Keeps.macroFault
        · exact Keeps.halt
    | winLoadPair64 =>
      have hr : r1.toNat < 10 ∧ r2.toNat < 10 := by
        simp only [macroOperandOk, Bool.and_eq_true, wregOk, decide_eq_true_eq] at hm
        exact ⟨hm.1.1.2, hm.1.2⟩
      simp only [stepMacroOp]
      split; · exact Keeps.halt
      split; · exact Keeps.halt
      split; · exact Keeps.macroFault
      exact Keeps.contSpan (((FrameInv.setReg (vm := { st.vm with cu := _ }) (h.congr rfl rfl) _
        hr.1).setReg _ hr.2).congr rfl rfl)
    | winStorePair64 =>
      have hcold : ∀ (ra rb : UInt8) (npc : Nat),
          Keeps (FrameInv prog.version prog.cfg top) (stepWinStorePairCold prog st ra rb npc) := by
        intro ra rb npc; unfold stepWinStorePairCold
        split
        · dsimp only
          split; · exact Keeps.halt
          split; · exact Keeps.halt
          split; · exact Keeps.macroFault
          exact Keeps.contSpan (h.congr rfl rfl)
        · exact Keeps.halt
      simp only [stepMacroOp]; split
      · split
        · split; · exact Keeps.halt
          exact Keeps.contSpan (h.congr rfl rfl)
        · exact hcold _ _ _
      · exact hcold _ _ _

/-- What a program must satisfy for its unchecked frame accesses to stay in the stack. -/
structure FrameSafe (p : PackedIrProg) : Prop where
  fixed    : p.version.manualStackFrameBump = false
  operands : OperandWf p
  frameOps : ∀ q, q < p.numSlots → FrameOpOk p.version p.cfg (p.getSlot q)
  /-- The instructions a mid-block `callx` runs from `rawText`. -/
  raw      : (∃ pc r, pc < p.numSlots ∧ p.getSlot pc = .callReg r) → ∀ q insn, q < p.numSlots →
    decodeAtWithMode p.version p.rawText q p.version.staticSyscalls = .ok insn →
    (IrOpView.ofInsn insn).operandOk p.version p.numSlots q = true

/-- The program has an indirect call. Only then does a state run raw text. -/
abbrev MayRunRaw (p : PackedIrProg) (st : PackedIrState) : Prop :=
  st.coldMidBlock = true → ∃ pc r, pc < p.numSlots ∧ p.getSlot pc = .callReg r

/-- The outcome does not run raw text. -/
private def outHot : PackedStepOutcome → Prop
  | .cont st | .contSpan _ st _ => st.coldMidBlock = false
  | _ => True

private theorem macroCond_hot {st next : PackedIrState} {c : Nat} {f : Nat → Nat} (h : next.coldMidBlock = false) : outHot (stepMacroCond st c f next) := by
  unfold stepMacroCond; dsimp only
  repeat' split
  all_goals first | exact trivial | exact h

private theorem macroFault_hot {st : PackedIrState} {k : Nat} {c : ExitCode} {v : VmState} {m : Nat → GuestMem} : outHot (stepMacroFaultAt st k c v m) := by
  unfold stepMacroFaultAt; dsimp only
  repeat' split
  all_goals exact trivial

private theorem pairCold_hot {p : PackedIrProg} {st : PackedIrState} {r1 r2 : UInt8} {n : Nat} (h : st.coldMidBlock = false) :
    outHot (stepWinStorePairCold p st r1 r2 n) := by
  unfold stepWinStorePairCold
  split
  · dsimp only
    split
    · exact trivial
    · split
      · exact trivial
      · split
        · exact macroFault_hot
        · exact h
  · exact trivial

/-- Only an indirect call leads from the program's own slots to raw text. -/
private theorem stepOpView_hot (p : PackedIrProg) (sys : SyscallHandler) {op : IrOpView} (ho : ∀ r, op ≠ .callReg r) {st : PackedIrState}
    (h : st.coldMidBlock = false) : outHot (stepOpView p sys op st false) := by
  obtain ⟨vm, w0, w1, cold⟩ := st
  obtain rfl : cold = false := h
  cases op with
  | callReg r => exact absurd rfl (ho r)
  | macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 =>
    show outHot (stepMacroOp p _ kind sp ct ca r0 r1 r2 r3 a0 a1)
    cases kind <;> unfold stepMacroOp <;> dsimp only <;> (try unfold stepMacroFixed) <;> (repeat' split) <;>
      first
        | exact macroCond_hot rfl
        | exact macroFault_hot
        | exact trivial
        | exact rfl
        | exact pairCold_hot rfl
  | nop c => exact macroCond_hot rfl
  | checkedWindow ws =>
    simp only [stepOpView, PackedIrState.setWin]
    split <;> rfl
  | _ =>
    simp only [stepOpView]
    (repeat' split) <;> first
      | exact trivial
      | exact rfl

private theorem stepPackedIr_keeps {p : PackedIrProg} (hp : FrameSafe p) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (hsys10 : SyscallKeepsR10 sys) {st : PackedIrState} (hc : MayRunRaw p st)
    (h : FrameInv p.version p.cfg top st.vm) :
    Keeps (FrameInv p.version p.cfg top) (stepPackedIr p sys st) := by
  unfold stepPackedIr
  split; · exact Keeps.halt
  split; · exact Keeps.halt
  rename_i hpc
  have hpc' : st.vm.pc < p.numSlots := by omega
  split
  · rename_i hcold
    simp only [Bool.and_eq_true] at hcold
    split; · exact Keeps.halt
    split
    · rename_i insn hdec
      exact stepOpView_keeps p sys hp.fixed hsys hsys10 _ (hp.raw (hc hcold.1) _ insn hpc' hdec)
        (.of_not_frameOp (ofInsn_isFrameOp insn)) true h
    · exact Keeps.halt
  · exact stepOpView_keeps p sys hp.fixed hsys hsys10 _ (hp.operands _ hpc')
      (hp.frameOps _ hpc') (st := { st with coldMidBlock := false }) false h

/-- States a packed program can reach, when the units may be set to any value on the way. -/
inductive PackedReach (p : PackedIrProg) (sys : SyscallHandler) (st0 : PackedIrState) :
    PackedIrState → Prop
  | refl : PackedReach p sys st0 st0
  | cont {st st'} : PackedReach p sys st0 st → stepPackedIr p sys st = .cont st' →
      PackedReach p sys st0 st'
  | contSpan {st st' n sv} : PackedReach p sys st0 st → stepPackedIr p sys st = .contSpan n st' sv →
      PackedReach p sys st0 st'
  | units {st} (c : Int64) : PackedReach p sys st0 st → PackedReach p sys st0 { st with vm := { st.vm with cu := c } }

theorem stepPackedIr_raw {p : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} (hc : MayRunRaw p st) :
    (∀ st', stepPackedIr p sys st = .cont st' → MayRunRaw p st') ∧ ∀ n st' sv, stepPackedIr p sys st = .contSpan n st' sv → MayRunRaw p st' := by
  by_cases hx : ∃ pc r, pc < p.numSlots ∧ p.getSlot pc = .callReg r
  · exact ⟨fun _ _ _ => hx, fun _ _ _ _ _ => hx⟩
  have hf : st.coldMidBlock = false := by
    cases h : st.coldMidBlock with
    | false => rfl
    | true => exact absurd (hc h) hx
  unfold stepPackedIr
  rw [hf, Bool.false_and, ite_eq_right (c := false = true) (by decide)]
  split; · exact ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  split; · exact ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  rename_i hpc
  have hot := stepOpView_hot p sys (op := p.getSlot st.vm.pc) (fun r e => hx ⟨_, r, by omega, e⟩) (st := { st with coldMidBlock := false }) rfl
  refine ⟨fun st' h hh => ?_, fun n st' sv h hh => ?_⟩ <;>
    (rw [h] at hot; rw [show st'.coldMidBlock = false from hot] at hh; cases hh)

theorem PackedReach.frameInv {p : PackedIrProg} (hp : FrameSafe p) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (hsys10 : SyscallKeepsR10 sys) {st0 st : PackedIrState}
    (hr : PackedReach p sys st0 st) (h0 : FrameInv p.version p.cfg top st0.vm) (hc : st0.coldMidBlock = false) :
    FrameInv p.version p.cfg top st.vm := by
  have key : FrameInv p.version p.cfg top st.vm ∧ MayRunRaw p st := by
    induction hr with
    | refl => exact ⟨h0, fun h => (by rw [hc] at h; cases h)⟩
    | cont _ hs ih => exact ⟨(stepPackedIr_keeps hp hsys hsys10 ih.2 ih.1).1 _ hs, (stepPackedIr_raw ih.2).1 _ hs⟩
    | contSpan _ hs ih => exact ⟨(stepPackedIr_keeps hp hsys hsys10 ih.2 ih.1).2 _ _ _ hs, (stepPackedIr_raw ih.2).2 _ _ _ hs⟩
    | units _ _ ih => exact ⟨⟨ih.1.regs, ih.1.r10, ih.1.saved, ih.1.depth⟩, ih.2⟩
  exact key.1

/-! ## 3. The host contract and the bound -/

/-- What the host entry points check before running fixed-frame native code: the stack
    `[base, base + len)` holds every frame from the entry frame, whose top is `top`, up to the
    deepest one. `ffi/lean_svm_jit_cabi.c` (`cabi_stack_covers`) evaluates the same inequalities. -/
structure StackCovers (ver : Version) (cfg : AgaveConfig) (base len : Nat) (top : UInt64) : Prop where
  low  : base + cfg.stackFrameSize ≤ top.toNat
  high : top.toNat + maxFrameIdx cfg * (callFrameBump ver cfg).toNat ≤ base + len
  addr : base + len < 2 ^ 64

private theorem add_sextInt64_toNat (a : UInt64) (o : Int) (hlo : -(2 ^ 63 : Int) ≤ o)
    (h0 : 0 ≤ (a.toNat : Int) + o) (h1 : o ≤ 0) :
    ((a + sextInt64 o).toNat : Int) = (a.toNat : Int) + o := by
  have ha := a.toNat_lt
  have hs : ((sextInt64 o).toNat : Int) = o % (2 ^ 64 : Int) := by
    unfold sextInt64
    change (((Int64.ofInt o).toBitVec.toNat : Nat) : Int) = _
    change (((BitVec.ofInt 64 o).toNat : Nat) : Int) = _
    rw [BitVec.toNat_ofInt]
    have : (0 : Int) ≤ o % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
    simpa using Int.toNat_of_nonneg this
  rw [UInt64.toNat_add, Int.natCast_emod, Int.natCast_add, hs]
  omega

/-- **Unchecked frame accesses stay inside the guest stack.** At every reachable state of a
    fixed-frame program entered with a covered stack, an access native code performs as
    `[host frame pointer + off]` addresses bytes of `[base, base + len)`. -/
theorem frameAccess_in_stack {p : PackedIrProg} (hp : FrameSafe p) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (hsys10 : SyscallKeepsR10 sys) {st0 st : PackedIrState}
    (hregs : RegsWf st0.vm) (hcold : st0.coldMidBlock = false) (hentry : st0.vm.frames = #[]) {base len : Nat}
    (hcov : StackCovers p.version p.cfg base len (st0.vm.getReg 10))
    (hr : PackedReach p sys st0 st) {w : MemWidth} {off : Int16}
    (hlo : -(p.cfg.stackFrameSize : Int) ≤ off.toInt)
    (hhi : off.toInt + (w.bytes.toNat : Int) ≤ 0) :
    base ≤ (st.vm.getReg 10 + sextInt64 off.toInt).toNat ∧
    (st.vm.getReg 10 + sextInt64 off.toInt).toNat + w.bytes.toNat ≤ base + len := by
  have h0 : FrameInv p.version p.cfg (st0.vm.getReg 10) st0.vm :=
    ⟨hregs, by rw [hentry]; simp, fun i hi => by rw [hentry] at hi; simp at hi,
      by rw [hentry]; exact Nat.zero_le _⟩
  have hinv := hr.frameInv hp hsys hsys10 h0 hcold
  generalize st0.vm.getReg 10 = top at hcov hinv
  have hd : st.vm.frames.size * (callFrameBump p.version p.cfg).toNat ≤
      maxFrameIdx p.cfg * (callFrameBump p.version p.cfg).toNat :=
    Nat.mul_le_mul_right _ hinv.depth
  have ⟨hl, hh, ha⟩ := hcov
  have hmul : (UInt64.ofNat st.vm.frames.size * callFrameBump p.version p.cfg).toNat =
      st.vm.frames.size * (callFrameBump p.version p.cfg).toNat := by
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_mul_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have h10 : (st.vm.getReg 10).toNat =
      top.toNat + st.vm.frames.size * (callFrameBump p.version p.cfg).toNat := by
    rw [hinv.r10, UInt64.toNat_add, hmul]
    exact Nat.mod_eq_of_lt (by omega)
  have ho := off.le_toInt
  have hadd := add_sextInt64_toNat (st.vm.getReg 10) off.toInt (by omega) (by omega) (by omega)
  omega

/-- The same fact in terms of the memory model: without frame gaps the checked access the
    semantics performs finds the stack region, at the displacement native code uses. -/
theorem frameAccess_offsetOf {p : PackedIrProg} (hp : FrameSafe p) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (hsys10 : SyscallKeepsR10 sys) {st0 st : PackedIrState}
    (hregs : RegsWf st0.vm) (hcold : st0.coldMidBlock = false) (hentry : st0.vm.frames = #[])
    (hcov : StackCovers p.version p.cfg st.vm.mem.stack.vaddr.toNat st.vm.mem.stack.data.size
      (st0.vm.getReg 10))
    (hr : PackedReach p sys st0 st) {w : MemWidth} {off : Int16}
    (hlo : -(p.cfg.stackFrameSize : Int) ≤ off.toInt)
    (hhi : off.toInt + (w.bytes.toNat : Int) ≤ 0) :
    st.vm.mem.stack.offsetOf (st.vm.getReg 10 + sextInt64 off.toInt) w.bytes =
      some ((st.vm.getReg 10 + sextInt64 off.toInt).toNat - st.vm.mem.stack.vaddr.toNat) := by
  have ⟨hb, he⟩ := frameAccess_in_stack hp hsys hsys10 hregs hcold hentry hcov hr hlo hhi
  have hge : st.vm.getReg 10 + sextInt64 off.toInt ≥ st.vm.mem.stack.vaddr :=
    UInt64.le_iff_toNat_le.mpr hb
  unfold MemRegion.offsetOf
  simp only [hge, ↓reduceIte, UInt64.toNat_sub_of_le _ _ hge]
  rw [ite_eq_left (by omega)]

#trjitt_verify_axioms frameAccess_in_stack
#trjitt_verify_axioms frameAccess_offsetOf

end Trjitt.Ir
