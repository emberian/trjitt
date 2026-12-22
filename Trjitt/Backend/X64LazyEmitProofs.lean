import Trjitt.AxiomGate
import Trjitt.Ir.PackedSem
import Trjitt.Backend.X64LazyLinked

/-!
# The lazy and compact x86-64 emitters: block-local analyses and per-slot lowering

`X64Lazy.emitRunLoop` emits one basic block. Along the way it tracks which guest registers hold
`r10 + δ` (`advanceAliases`) and rewrites a load or store through such a register into a direct
`[rbp + disp]` frame access. This file proves that analysis sound against `stepOpView`, and that
each rewritten op has exactly the semantics of the op it replaces.
-/

namespace Trjitt.Backend.X64Lazy

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64Emit

/-! ## Straight-line ops and the register each one writes -/

/-- The decoded ops that can sit strictly inside a block: everything but calls and `exit`. -/
def straight : IrOpView → Bool
  | .alu64Imm .. | .alu64Reg .. | .alu32Imm .. | .alu32Reg .. | .endian .. | .lddw ..
  | .ldx .. | .stx .. | .stImm .. | .ja .. | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm ..
  | .jcc32Reg .. => true
  | _ => false

/-- A straight op changes no register other than `written op`. -/
theorem stepOpView_straight_frame {prog : PackedIrProg} {sys : SyscallHandler} {op : IrOpView}
    {st st' : PackedIrState} {cold : Bool}
    (hs : straight op = true) (hstep : stepOpView prog sys op st cold = .cont st')
    (r : Reg) (hr : r ≠ written op) : st'.vm.getReg r = st.vm.getReg r := by
  cases op <;> simp only [straight, Bool.false_eq_true] at hs <;>
    simp only [stepOpView] at hstep
  case alu64Imm aop d k =>
    split at hstep
    · cases hstep
    · injection hstep with h; subst h
      exact vmState_getReg_setReg_ne _ d r _ hr
  case alu64Reg aop d s =>
    split at hstep
    · cases hstep
    · injection hstep with h; subst h
      exact vmState_getReg_setReg_ne _ d r _ hr
  case alu32Imm aop d k =>
    split at hstep
    · cases hstep
    · injection hstep with h; subst h
      exact vmState_getReg_setReg_ne _ d r _ hr
  case alu32Reg aop d s =>
    split at hstep
    · cases hstep
    · injection hstep with h; subst h
      exact vmState_getReg_setReg_ne _ d r _ hr
  case endian k d =>
    injection hstep with h; subst h
    exact vmState_getReg_setReg_ne _ d r _ hr
  case lddw d imm =>
    injection hstep with h; subst h
    exact vmState_getReg_setReg_ne _ d r _ hr
  case ldx w d s off =>
    split at hstep
    · cases hstep
    · injection hstep with h; subst h
      exact vmState_getReg_setReg_ne _ d r _ hr
  case stx w d s off =>
    split at hstep
    · cases hstep
    · injection hstep with h; subst h; rfl
  case stImm w d off imm =>
    split at hstep
    · cases hstep
    · injection hstep with h; subst h; rfl
  all_goals (injection hstep with h; subst h; rfl)

/-! ## Soundness of the `r10`-alias analysis -/

/-- What `emitRunLoop`'s alias array asserts about a guest state: an entry other than the
    unknown marker is the signed distance of that register from the frame pointer `r10`. -/
structure AliasInv (a : Array Int) (vm : VmState) : Prop where
  size : a.size = 11
  root : a[10]! = 0
  rel  : ∀ r : Reg, r.toNat < 10 → a[r.toNat]! ≠ unknownDelta →
    vm.getReg r = vm.getReg 10 + sextInt64 (a[r.toNat]!)

theorem frameRoot_unknown : ∀ i : Fin 10, frameRoot[i.val]! = unknownDelta := by decide

/-- The array every block starts from claims only `r10 = r10 + 0`. -/
theorem frameRoot_aliasInv (vm : VmState) : AliasInv frameRoot vm where
  size := by decide
  root := by decide
  rel  := fun r hr hne => absurd (frameRoot_unknown ⟨r.toNat, hr⟩) hne

theorem AliasInv.congr {a : Array Int} {vm vm' : VmState} (h : AliasInv a vm)
    (hreg : ∀ r : Reg, r.toNat ≤ 10 → vm'.getReg r = vm.getReg r) : AliasInv a vm' where
  size := h.size
  root := h.root
  rel  := fun r hr hne => by
    rw [hreg r (by omega), hreg 10 (by decide)]
    exact h.rel r hr hne

/-- Writing register `d < 10` with a value that is `r10 + next` whenever `next` is known keeps
    the invariant for the array `advanceAliases` produces. -/
theorem AliasInv.write {a : Array Int} {vm vm' : VmState} (h : AliasInv a vm) (d : Reg)
    (next : Int) (hd : d.toNat < 10)
    (hframe : ∀ r : Reg, r ≠ d → vm'.getReg r = vm.getReg r)
    (hval : next ≠ unknownDelta → vm'.getReg d = vm.getReg 10 + sextInt64 next) :
    AliasInv (if a[d.toNat]! == next then a
      else a.set! d.toNat (if -32768 ≤ next && next ≤ 32767 then next else unknownDelta)) vm' := by
  have h10 : vm'.getReg 10 = vm.getReg 10 :=
    hframe 10 (fun he => by rw [← he] at hd; exact absurd hd (by decide))
  by_cases hc : (a[d.toNat]! == next) = true
  · rw [ite_eq_left hc]
    have hcur : a[d.toNat]! = next := by simpa using hc
    refine ⟨h.size, h.root, fun r hr hne => ?_⟩
    by_cases hrd : r = d
    · subst hrd
      rw [h10, hcur]
      exact hval (hcur ▸ hne)
    · rw [hframe r hrd, h10]
      exact h.rel r hr hne
  · rw [ite_eq_right hc]
    refine ⟨by rw [array_set_bang_size]; exact h.size, ?_, fun r hr hne => ?_⟩
    · rw [getElem_bang_set_bang_ne _ _ _ _ (by omega)]
      exact h.root
    · by_cases hrd : r = d
      · subst hrd
        rw [getElem_bang_set_bang_self _ _ _ (by rw [h.size]; omega)] at hne ⊢
        by_cases hrange : (-32768 ≤ next && next ≤ 32767) = true
        · rw [ite_eq_left hrange] at hne ⊢
          rw [h10]
          exact hval hne
        · rw [ite_eq_right hrange] at hne
          exact absurd rfl hne
      · have hnat : d.toNat ≠ r.toNat := fun he =>
          hrd (UInt8.toNat_inj.mp he.symm)
        rw [getElem_bang_set_bang_ne _ _ _ _ hnat] at hne ⊢
        rw [hframe r hrd, h10]
        exact h.rel r hr hne

theorem sextInt64_zero : sextInt64 0 = 0 := by decide

theorem sextInt64_add (x y : Int) : sextInt64 (x + y) = sextInt64 x + sextInt64 y := by
  simp [sextInt64, Int64.ofInt_add, Int64.toUInt64_add]

theorem sextInt64_sub (x y : Int) : sextInt64 (x - y) = sextInt64 x - sextInt64 y := by
  simp [sextInt64, Int64.ofInt_sub, Int64.toUInt64_sub]

theorem u64_add_sub_assoc (x a b : UInt64) : x + (a - b) = x + a - b := by
  rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc]

/-- Fixed 4 KiB frames exist only in v0 and v3, where `sub dst, imm` is `dst - imm`. -/
theorem fixedFrame4K_not_swapSub {ver : Version} {cfg : AgaveConfig}
    (h : fixedFrame4K ver cfg = true) : ver.swapSubImm = false := by
  cases ver <;> simp [fixedFrame4K, Version.manualStackFrameBump, Version.swapSubImm] at h ⊢

/-- The register read by a `mov dst, src` is a real guest register. The verifier guarantees it;
    the alias array has exactly eleven entries. -/
def movSrcOk : IrOpView → Bool
  | .alu64Reg .mov _ src => src.toNat ≤ 10
  | _ => true

/-- **Soundness of `advanceAliases`.** Across any straight op that does not write `r10`, in a
    program with fixed 4 KiB frames, the alias array advanced by `advanceAliases` describes the
    guest state after the step. -/
theorem advanceAliases_sound (prog : PackedIrProg) (sys : SyscallHandler) (op : IrOpView)
    (st st' : PackedIrState) (cold : Bool) (a : Array Int)
    (hfix : fixedFrame4K prog.version prog.cfg = true)
    (hreg : 11 ≤ st.vm.regs.size)
    (hs : straight op = true) (hw : written op ≠ 10) (hsrc : movSrcOk op = true)
    (hstep : stepOpView prog sys op st cold = .cont st')
    (hinv : AliasInv a st.vm) :
    AliasInv (advanceAliases a op) st'.vm := by
  have hframe := stepOpView_straight_frame hs hstep
  have hswap := fixedFrame4K_not_swapSub hfix
  unfold advanceAliases
  dsimp only
  by_cases hd : (written op).toNat ≥ 10
  · rw [ite_eq_left hd]
    refine hinv.congr fun r hr => hframe r fun he => ?_
    have h10 : (written op).toNat ≠ 10 := fun h => hw (UInt8.toNat_inj.mp h)
    rw [← he] at hd h10
    omega
  · rw [ite_eq_right hd]
    refine hinv.write (written op) _ (by omega) hframe ?_
    cases op <;> simp only [straight, Bool.false_eq_true] at hs <;>
      try (intro hne; exact absurd rfl hne)
    case alu64Imm aop d k =>
      have hd' : d.toNat < 10 := by simpa [written] using hd
      cases aop <;> try (intro hne; exact absurd rfl hne)
      case add =>
        intro hne
        simp only [written] at hne ⊢
        have hcur : a[d.toNat]! ≠ unknownDelta := fun hu => hne (by simp [hu])
        have hbeq : (a[d.toNat]! == unknownDelta) = false := by simpa using hcur
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hne ⊢
        simp only [stepOpView, evalAlu64] at hstep
        injection hstep with h; subst h
        refine Eq.trans (vmState_getReg_setReg_self _ d _
          (by show d.toNat < st.vm.regs.size; omega)) ?_
        rw [sextInt64_add, ← UInt64.add_assoc, ← hinv.rel d hd' hcur]
        rfl
      case sub =>
        intro hne
        simp only [written] at hne ⊢
        have hcur : a[d.toNat]! ≠ unknownDelta := fun hu => hne (by simp [hu])
        have hbeq : (a[d.toNat]! == unknownDelta) = false := by simpa using hcur
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hne ⊢
        simp only [stepOpView, evalAlu64, hswap, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte] at hstep
        injection hstep with h; subst h
        refine Eq.trans (vmState_getReg_setReg_self _ d _
          (by show d.toNat < st.vm.regs.size; omega)) ?_
        rw [sextInt64_sub, u64_add_sub_assoc, ← hinv.rel d hd' hcur]
        rfl
    case alu64Reg aop d s =>
      have hd' : d.toNat < 10 := by simpa [written] using hd
      cases aop <;> try (intro hne; exact absurd rfl hne)
      case mov =>
        intro hne
        simp only [written] at hne ⊢
        have hs10 : s.toNat ≤ 10 := by simpa [movSrcOk] using hsrc
        simp only [stepOpView, evalAlu64] at hstep
        injection hstep with h; subst h
        refine Eq.trans (vmState_getReg_setReg_self _ d _
          (by show d.toNat < st.vm.regs.size; omega)) ?_
        show st.vm.getReg s = st.vm.getReg 10 + sextInt64 a[s.toNat]!
        by_cases hs' : s.toNat < 10
        · exact hinv.rel s hs' hne
        · have hten : (10 : UInt8).toNat = 10 := rfl
          have hs10' : s = 10 := UInt8.toNat_inj.mp (by omega : s.toNat = (10 : UInt8).toNat)
          subst hs10'
          have h0 : a[(10 : UInt8).toNat]! = 0 := hinv.root
          rw [h0, sextInt64_zero, UInt64.add_zero]

/-! ## The frame-lowered op has the semantics of the access it replaces -/

/-- The rewrite `emitRunLoop` applies to an access whose base register is a known alias of
    `r10`: the same access, addressed from the frame pointer. -/
def frameLower (op : IrOpView) (adj : Int16) : IrOpView :=
  match op with
  | .ldx w d .. => .fastFrameLoad w d adj
  | .stx w _ src _ => .fastFrameStoreReg w src adj
  | .stImm w _ _ k => .fastFrameStoreImm w adj k
  | _ => op

/-- An address formed from a known alias equals the same address formed from `r10`. -/
theorem AliasInv.addr {a : Array Int} {vm : VmState} (h : AliasInv a vm) (r : Reg)
    (hr : r.toNat ≤ 10) (hk : a[r.toNat]! ≠ unknownDelta) (off : Int) :
    vm.getReg 10 + sextInt64 (a[r.toNat]! + off) = vm.getReg r + sextInt64 off := by
  rw [sextInt64_add, ← UInt64.add_assoc]
  by_cases hr' : r.toNat < 10
  · rw [← h.rel r hr' hk]
  · have hten : (10 : UInt8).toNat = 10 := rfl
    have h10 : r = 10 := UInt8.toNat_inj.mp (by omega : r.toNat = (10 : UInt8).toNat)
    subst h10
    have h0 : a[(10 : UInt8).toNat]! = 0 := h.root
    rw [h0, sextInt64_zero, UInt64.add_zero]

/-- **Frame lowering preserves the step.** If the base register of a load or store is a known
    alias `r10 + δ` and the access lies in `[r10 - 4096, r10)`, the `fastFrame*` op that
    `emitRunLoop` emits in its place takes exactly the same `stepOpView` step: same value loaded
    or stored at the same guest address, same fault record otherwise. -/
theorem frameLower_step (prog : PackedIrProg) (sys : SyscallHandler) (op : IrOpView)
    (m : MemAccess) (st : PackedIrState) (cold : Bool) (a : Array Int)
    (hacc : access? op = some m) (hinv : AliasInv a st.vm) (hbase : m.base.toNat ≤ 10)
    (hknown : a[m.base.toNat]! ≠ unknownDelta)
    (hlo : -4096 ≤ a[m.base.toNat]! + m.off) (hhi : a[m.base.toNat]! + m.stop ≤ 0) :
    stepOpView prog sys (frameLower op (Int16.ofInt (a[m.base.toNat]! + m.off))) st cold =
      stepOpView prog sys op st cold := by
  cases op <;> simp only [access?, reduceCtorEq] at hacc
  case ldx w d r off =>
    injection hacc with hacc; subst hacc
    dsimp only at hbase hknown hlo hhi ⊢
    have hw : 0 ≤ (w.bytes.toNat : Int) := Int.natCast_nonneg _
    have hadj : (Int16.ofInt (a[r.toNat]! + off.toInt)).toInt = a[r.toNat]! + off.toInt :=
      Int16.toInt_ofInt_of_le (by omega) (by omega)
    have haddr : ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg 10 +
        sextInt64 (Int16.ofInt (a[r.toNat]! + off.toInt)).toInt =
        ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg r + sextInt64 off.toInt := by
      rw [hadj]; exact hinv.addr r hbase hknown off.toInt
    simp only [frameLower, stepOpView]
    rw [haddr]
    rfl
  case stx w r src off =>
    injection hacc with hacc; subst hacc
    dsimp only at hbase hknown hlo hhi ⊢
    have hw : 0 ≤ (w.bytes.toNat : Int) := Int.natCast_nonneg _
    have hadj : (Int16.ofInt (a[r.toNat]! + off.toInt)).toInt = a[r.toNat]! + off.toInt :=
      Int16.toInt_ofInt_of_le (by omega) (by omega)
    have haddr : ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg 10 +
        sextInt64 (Int16.ofInt (a[r.toNat]! + off.toInt)).toInt =
        ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg r + sextInt64 off.toInt := by
      rw [hadj]; exact hinv.addr r hbase hknown off.toInt
    simp only [frameLower, stepOpView]
    rw [haddr]
    rfl
  case stImm w r off imm =>
    injection hacc with hacc; subst hacc
    dsimp only at hbase hknown hlo hhi ⊢
    have hw : 0 ≤ (w.bytes.toNat : Int) := Int.natCast_nonneg _
    have hadj : (Int16.ofInt (a[r.toNat]! + off.toInt)).toInt = a[r.toNat]! + off.toInt :=
      Int16.toInt_ofInt_of_le (by omega) (by omega)
    have haddr : ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg 10 +
        sextInt64 (Int16.ofInt (a[r.toNat]! + off.toInt)).toInt =
        ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg r + sextInt64 off.toInt := by
      rw [hadj]; exact hinv.addr r hbase hknown off.toInt
    simp only [frameLower, stepOpView]
    rw [haddr]
    rfl

#trjitt_verify_axioms stepOpView_straight_frame
#trjitt_verify_axioms frameRoot_aliasInv
#trjitt_verify_axioms AliasInv.write
#trjitt_verify_axioms advanceAliases_sound
#trjitt_verify_axioms frameLower_step

end Trjitt.Backend.X64Lazy
