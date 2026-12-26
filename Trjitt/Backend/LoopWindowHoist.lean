-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.WindowCap
import Trjitt.Backend.WindowEdges
import Trjitt.Backend.X64Xmm
import Trjitt.Ir.PackedSem

/-!
# Keeping a successful guard over a backedge

A saved native pointer is a witness separate from the two PackedIrState cache fields.
Branches reset both fields. They leave the witness valid. The fast route must be
entered only following success, must meter the header again, and must leave for the
ordinary public label on a miss, a host call or replay. The theorems below concern
the successful iterations. They do not change the emitter or assume a successful
guard on a cold, indirect or first entry.
-/

namespace Trjitt.Backend.LoopWindowHoist

open Trjitt.Ir Trjitt.Sbpf Trjitt.Emit.MemAndCallSim IndexedWinGuard

set_option autoImplicit false

/-- Permitted operations on the fast path. A checked store can update bytes, never
    the mapping of an already checked region. No helper or unchecked store here. -/
def preserves (r : Reg) : IrOpView → Bool
  | .alu64Imm _ d _ | .alu64Reg _ d _ | .alu32Imm _ d _ | .alu32Reg _ d _
  | .lddw d _ | .endian _ d | .fastFrameLoad _ d _ | .fastWinLoad _ _ d ..
  | .macroOp .leaImm64 _ _ _ d .. => d != r
  | .fusedCmpBranch _ _ a _ d .. => !fusedWritesDst a || d != r
  | .frameBump .. => r != 10
  | .nop .. | .ja .. | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg ..
  | .fastFrameStoreReg .. | .fastFrameStoreImm .. | .fastWinStoreReg .. | .fastWinStoreImm .. => true
  | _ => false

/-- Eligibility for keeping the pointer in its original scratch register.
    A second probe or cold replay is a separate routing boundary. -/
def carry (g : WindowGuardPlan) (op : IrOpView) : Bool :=
  preserves g.baseReg op && (if g.winSlot == 0 then !op.clobbersX64Rdx else !op.clobbersX64Rcx)

def guards : SliceKind → List WindowGuardPlan
  | .plain => []
  | .guarded1 a => [a]
  | .guarded2 a b => [a,b]

/-- Check the base and host scratch registers along a proposed path. The caller
    must separately check that the original plan covers all accesses, exclude
    unrelated probes or CoW transitions, and route only successful fast entries. -/
def keep? (ir : PackedIrProg) (k : SliceKind) (pcs : List Nat) : Bool :=
  k != .plain && (guards k).all fun g =>
    g.winSlot < 2 && !g.clobbersHostReg && pcs.all fun pc => carry g (ir.getSlot pc)

/-- The vector case has a separate saved pointer. Other guarded slices can
    use both scratch registers. Check for precisely one incoming XMM copy,
    a use of that copy for this guard and no subsequent assignment to it.
    This is a candidate for a private, metered self-edge into the same block.
    A replay or CoW path still has to invalidate or take the public entry. -/
def keepXmm? (ir : PackedIrProg) (plan : X64Xmm.Plan) (b : MachBlock)
    (pcs : List Nat) (w : WindowGuardPlan) (x : UInt8) : Bool :=
  7 ≤ x && x ≤ 12 &&
  (X64Xmm.hint plan b.startPc.toNat).incoming == (1 <<< x.toUInt16) &&
  (b.slices.any fun s =>
    let h := X64Xmm.hint plan s.startPc.toNat
    ((guards s.kind).zip [h.first,h.second]).any fun (a,u) => a == w && u.xmm == x) &&
  (b.slices.all fun s =>
    let h := X64Xmm.hint plan s.startPc.toNat
    h.save0 != x && h.save1 != x) &&
  pcs.all fun pc =>
    let op := ir.getSlot pc
    carries op && preserves w.baseReg op

def Next (out : PackedStepOutcome) (t : PackedIrState) : Prop :=
  out = .cont t ∨ ∃ n sh, out = .contSpan n t sh

variable {r : Reg} {p : PackedIrProg} {sys : SyscallHandler} {st t u : PackedIrState}
  {op : IrOpView} {g : WindowGuardPlan} {arena : NativeArena} {ptr : BitVec 64}

private theorem fixed_next {n : Nat} (h : Next (stepMacroFixed st n u) t) : t = u := by
  unfold Next stepMacroFixed stepMacroCond at h
  dsimp only at h
  repeat' split at h
  all_goals rcases h with h | ⟨_,_,h⟩ <;> cases h <;> rfl

private theorem store_layout {ws : UInt8} {w : MemWidth} {b : Reg} {off : Int16}
    {delta : UInt16} {v : UInt64} {m : GuestMem} {budget : Int64}
    (hv : PackedIrStateValid st)
    (hm : execFastWinStore {st.vm with cu := budget} (st.getWin ws) w b off delta v = some m) :
    MemLayoutEq st.vm.mem m := by
  have hw : ∀ lw, st.getWin ws = some lw → WinValid {st.vm with cu := budget} lw := by
    intro lw e
    have hg : WinValid st.vm lw := by
      unfold PackedIrState.getWin at e
      split at e
      · exact hv.1 lw e
      · exact hv.2 lw e
    exact winValid_of_memLayoutEq hg rfl (memLayoutEq_refl _)
  rw [execFastWinStore_eq_store _ _ hw] at hm
  exact memLayoutEq_guestMem_store hm

theorem stable_step (hp : preserves r op = true) (hv : PackedIrStateValid st)
    (h : Next (stepOpView p sys op st false) t) :
    t.vm.getReg r = st.vm.getReg r ∧ MemLayoutEq st.vm.mem t.vm.mem := by
  have write : ∀ {d : Reg} {v : UInt64} {budget : Int64}, d ≠ r →
      ({st.vm with cu := budget}.setReg d v).getReg r = st.vm.getReg r :=
    fun hn => vmState_getReg_setReg_ne _ _ _ _ (Ne.symm hn)
  cases op with
  | macroOp k =>
    cases k <;> simp only [preserves, Bool.false_eq_true, bne_iff_ne] at hp <;> try contradiction
    rw [stepOpView, stepMacroOp] at h
    rw [fixed_next h]
    exact ⟨write hp, memLayoutEq_refl _⟩
  | nop =>
    rw [stepOpView] at h
    rw [fixed_next h]
    exact ⟨rfl, memLayoutEq_refl _⟩
  | fusedCmpBranch =>
    simp only [stepOpView] at h
    split at h
    · rcases h with h | ⟨_,_,h⟩ <;> cases h
    split at h
    · rcases h with h | ⟨_,_,h⟩ <;> cases h
    rcases h with h | ⟨_,_,h⟩ <;> cases h
    split
    · rename_i hw
      simp [preserves, hw] at hp
      exact ⟨write hp, memLayoutEq_refl _⟩
    · exact ⟨rfl, memLayoutEq_refl _⟩
  | fastFrameStoreReg | fastFrameStoreImm =>
    simp only [stepOpView] at h
    split at h
    · rcases h with h | ⟨_,_,h⟩ <;> cases h
    · rename_i hm
      rcases h with h | ⟨_,_,h⟩ <;> cases h
      exact ⟨rfl, memLayoutEq_guestMem_storeWithCfg hm⟩
  | fastWinStoreReg | fastWinStoreImm =>
    simp only [stepOpView] at h
    by_cases hg : p.cfg.enableStackFrameGaps = true
    all_goals simp only [hg, ↓reduceIte] at h
    all_goals split at h
    all_goals try (rcases h with h | ⟨_,_,h⟩ <;> cases h; done)
    all_goals
      rename_i hm
      rcases h with h | ⟨_,_,h⟩ <;> cases h
      first | exact ⟨rfl, memLayoutEq_guestMem_storeWithCfg hm⟩ | exact ⟨rfl, store_layout hv hm⟩
  | _ =>
    all_goals simp only [preserves, bne_iff_ne, Bool.false_eq_true] at hp
    all_goals try contradiction
    all_goals simp only [stepOpView] at h
    all_goals try split at h
    all_goals rcases h with h | ⟨_,_,h⟩ <;> cases h
    all_goals first
      | exact ⟨rfl, memLayoutEq_refl _⟩
      | exact ⟨write hp, memLayoutEq_refl _⟩
      | exact ⟨write (Ne.symm hp), memLayoutEq_refl _⟩

theorem pointer_stable {v v' : VmState} (h : CheckedWinPtrValid arena v g ptr)
    (he : v'.getReg g.baseReg = v.getReg g.baseReg) (hm : MemLayoutEq v.mem v'.mem) :
    CheckedWinPtrValid arena v' g ptr := by
  obtain ⟨rid, off, addr, hv, bound⟩ := h
  refine ⟨rid, off, addr, ?_, ?_⟩
  · rw [he]
    exact winValid_of_memLayoutEq hv he hm
  · have hs : (getRegion v.mem rid).data.size = (getRegion v'.mem rid).data.size := by
      obtain ⟨_,s,_,_,i,_,_,h,_,_,r,_⟩ := hm
      cases rid <;> assumption
    rwa [← hs]

/-- A sequence of successful steps at certified PCs. Branches may return to
    any of them, including the header. Fuel and compute tests remain in force. -/
inductive Path (p : PackedIrProg) (sys : SyscallHandler) (pcs : List Nat) :
    PackedIrState → PackedIrState → Prop
  | refl (s) : Path p sys pcs s s
  | snoc {s t u} : Path p sys pcs s t → t.vm.pc ∈ pcs →
      t.coldMidBlock = false → ¬ t.vm.cu ≤ 0 → t.vm.pc < p.numSlots →
      Next (stepPackedIr p sys t) u → Path p sys pcs s u

theorem savedWindowKeep {pcs : List Nat}
    (hk : ∀ pc ∈ pcs, preserves g.baseReg (p.getSlot pc) = true)
    (hv : PackedIrStateValid st) (hw : CheckedWinPtrValid arena st.vm g ptr)
    (path : Path p sys pcs st t) :
    PackedIrStateValid t ∧ CheckedWinPtrValid arena t.vm g ptr := by
  induction path with
  | refl => exact ⟨hv,hw⟩
  | @snoc t u _ hpc hc hcu hn step ih =>
    have hs := hk t.vm.pc hpc
    have hv' := stepPackedIr_preserves_valid p sys (st' := u) ih.1
    have hu : PackedIrStateValid u := by
      rcases step with h | ⟨n,sh,h⟩
      · exact hv'.1 h
      · exact (hv'.2.1 n sh h).1
    have eq : stepPackedIr p sys t = stepOpView p sys (p.getSlot t.vm.pc) t false := by
      simp only [stepPackedIr, hcu, Nat.not_le.mpr hn, hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases t; simp_all only
    rw [eq] at step
    obtain ⟨e,m⟩ := stable_step hs ih.1 step
    exact ⟨hu,pointer_stable ih.2 e m⟩

theorem loopWindowKeep {pcs : List Nat} {k : SliceKind}
    (hk : keep? p k pcs = true) (hg : g ∈ guards k)
    (hv : PackedIrStateValid st) (hw : CheckedWinPtrValid arena st.vm g ptr)
    (path : Path p sys pcs st t) :
    PackedIrStateValid t ∧ CheckedWinPtrValid arena t.vm g ptr := by
  simp only [keep?, carry, Bool.and_eq_true, List.all_eq_true] at hk
  exact savedWindowKeep (fun pc h => ((hk.2 g hg).2 pc h).1) hv hw path

theorem loopXmmKeep {pcs : List Nat} {b : MachBlock} {plan : X64Xmm.Plan} {x : UInt8}
    (hk : keepXmm? p plan b pcs g x = true)
    (hv : PackedIrStateValid st) (hw : CheckedWinPtrValid arena st.vm g ptr)
    (path : Path p sys pcs st t) :
    PackedIrStateValid t ∧ CheckedWinPtrValid arena t.vm g ptr := by
  simp only [keepXmm?, Bool.and_eq_true, List.all_eq_true] at hk
  exact savedWindowKeep (fun pc h => (hk.2 pc h).2) hv hw path

#trjitt_verify_axioms stable_step
#trjitt_verify_axioms pointer_stable
#trjitt_verify_axioms savedWindowKeep
#trjitt_verify_axioms loopWindowKeep
#trjitt_verify_axioms loopXmmKeep

end Trjitt.Backend.LoopWindowHoist
