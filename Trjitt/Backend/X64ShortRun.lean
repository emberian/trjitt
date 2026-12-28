import Trjitt.Backend.X64BlockRun
import Trjitt.Backend.X64MeterCheck
import Trjitt.Backend.X64StepSide
import Trjitt.Backend.X64ColdMacro
import Trjitt.Ir.UnitShift

/-!
# A guest that runs short of units

The slot theorems speak of a guest that can pay. For one that perhaps cannot they are applied to the same guest with more units (`atCu`),
and the lemmas here say what the guest itself does meanwhile: the same, as long as its units last (`GPath.poorer`). No system call may lie on
the way, because a handler may read the units.

`Fated` says how a run ends. `short_fated`: a guest with fewer units than `Meter.At.sure` at the label of a block ends out of units.
-/

set_option autoImplicit false

namespace Trjitt.Backend.X64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64BlockRun
open Trjitt.Backend.X64HostOracle (HostSide)
open Trjitt.Backend.X64ColdMacro (HaltsAt)

variable {ir : PackedIrProg} {sys : SyscallHandler}

/-- The guest halts with `code` in `vm`, some steps from here. -/
inductive Fated (ir : PackedIrProg) (sys : SyscallHandler) (code : ExitCode) (vm : VmState) : PackedIrState → Prop
  | now {st : PackedIrState} (h : HaltsAt ir sys code vm st) : Fated ir sys code vm st
  | later {st st' : PackedIrState} {c : Nat} (h : Took ir sys c st st') (h' : Fated ir sys code vm st') :
      Fated ir sys code vm st

/-- Eventual out-of-compute halt with zero remaining units and the initial
    return data and program ID. Endpoint agreement allows intermediate calls,
    including a continuing syscall that preserves those fields. -/
def Spent (ir : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState) : Prop :=
  ∃ vm, Fated ir sys .outOfCompute vm st ∧ vm.cu = 0 ∧ HostSide.of vm = .of st.vm

theorem Spent.of_zero {st : PackedIrState} (h : st.vm.cu = 0) : Spent ir sys st :=
  ⟨st.vm, .now (.now (stepPackedIr_cu_le_zero ir sys st (by rw [h]; decide))), h, rfl⟩

/-- Prepend a continuing step that preserves the two host fields. The step
    itself need not be free of syscalls. -/
theorem Spent.later {st st' : PackedIrState} {c : Nat} (h : Took ir sys c st st') (hs : HostSide.of st'.vm = .of st.vm) (h' : Spent ir sys st') :
    Spent ir sys st := by
  obtain ⟨vm, h1, h2, h3⟩ := h'
  exact ⟨vm, .later h h1, h2, h3.trans hs⟩

theorem Spent.of_dry {st : PackedIrState} (h : Dry st.vm (stepPackedIr ir sys st)) : Spent ir sys st := by
  obtain ⟨vm, h1, h2, h3, h4⟩ := h
  refine ⟨vm, .now ?_, h2, by unfold HostSide.of; rw [h3, h4]⟩
  rcases h1 with h1 | ⟨d, sv, h1⟩
  · exact .now h1
  · exact .span d sv h1

/-- Operations that stay in their activation and call no host. -/
def Local (op : IrOpView) : Prop :=
  (∀ tgt, op ≠ .callImm tgt) ∧ (∀ h, op ≠ .callSyscall h) ∧ (∀ r, op ≠ .callReg r) ∧ op ≠ .exit

/-- The slot is run by the native code of a block, and is no system call. -/
structure Plain (ir : PackedIrProg) (st : PackedIrState) : Prop where
  lt   : st.vm.pc < ir.numSlots
  cold : st.coldMidBlock = false
  quiet : ∀ h, ir.getSlot st.vm.pc ≠ .callSyscall h

section
variable {st t : PackedIrState} {b : Int64} {c : Nat}

theorem ofInt_pred (a : Int64) : a - Int64.ofInt ((1 : Nat) : Int) = a - 1 := rfl

/-- **A step of the guest with more units, seen from the guest itself.** -/
theorem Took.poorer (P : Plain ir st) (hv : 0 < st.vm.cu.toInt) (hb : 256 ≤ b.toInt) (h : Took ir sys c (st.atCu b) t) :
    1 ≤ c ∧ t.vm.cu = b - Int64.ofInt (c : Int) ∧
      (((c : Int) ≤ st.vm.cu.toInt ∧ Took ir sys c st (t.atCu (st.vm.cu - Int64.ofInt (c : Int)))) ∨
        (st.vm.cu.toInt < c ∧ Dry st.vm (stepPackedIr ir sys st))) := by
  have key := step_poorer (sys := sys) (b := b) P.lt P.cold P.quiet hv hb
  rcases h with ⟨h, rfl⟩ | ⟨sv, h, h1⟩
  · rw [h] at key
    exact ⟨Nat.le_refl 1, key.1, .inl ⟨by omega, .inl ⟨key.2, rfl⟩⟩⟩
  · rw [h] at key
    obtain ⟨-, -, k3, k4, k5⟩ := key
    rw [Nat.sub_add_cancel (by omega)] at k3 k4 k5
    refine ⟨by omega, k3, ?_⟩
    by_cases hc : (c : Int) ≤ st.vm.cu.toInt
    · obtain ⟨sv', k⟩ := k4 hc
      exact .inl ⟨hc, .inr ⟨sv', k, h1⟩⟩
    · exact .inr ⟨by omega, k5 (by omega)⟩

/-- A halt of the guest with more units is one of the guest itself, if it has a unit. -/
theorem halt_poorer {code : ExitCode} {vm : VmState} (P : Plain ir st) (hv : 0 < st.vm.cu.toInt) (hb : 256 ≤ b.toInt)
    (h : stepPackedIr ir sys (st.atCu b) = .halt code vm) : stepPackedIr ir sys st = .halt code { vm with cu := st.vm.cu - 1 } := by
  have key := step_poorer (sys := sys) (b := b) P.lt P.cold P.quiet hv hb
  rw [h] at key
  exact key.2

/-- **Any halt of the guest with more units, seen from the guest itself**: the same with its own units, or it ran out before. -/
theorem HaltsAt.poorer {code : ExitCode} {vm : VmState} (P : Plain ir st) (hv : 0 < st.vm.cu.toInt) (hb : 256 ≤ b.toInt)
    (h : HaltsAt ir sys code vm (st.atCu b)) :
    (0 ≤ vm.cu.toInt - (b.toInt - st.vm.cu.toInt) ∧
      HaltsAt ir sys code { vm with cu := Int64.ofInt (vm.cu.toInt - (b.toInt - st.vm.cu.toInt)) } st) ∨
    (vm.cu.toInt - (b.toInt - st.vm.cu.toInt) < 0 ∧ Spent ir sys st) := by
  have key := step_poorer (sys := sys) (b := b) P.lt P.cold P.quiet hv hb
  have one := int64_sub_nat_toInt_exact b 1 (by omega)
  cases h with
  | now h =>
    rw [h] at key
    have e : vm.cu.toInt = b.toInt - 1 := by rw [key.1]; exact one
    refine .inl ⟨by omega, .now ?_⟩
    rw [key.2]
    congr 2
    apply Int64.toInt_inj.mp
    have h1 := int64_sub_nat_toInt_exact st.vm.cu 1 (by omega)
    have h2 := st.vm.cu.toInt_lt
    rw [e, Int64.toInt_ofInt_of_le (by omega) (by omega)]
    exact h1.trans (by omega)
  | span d sv h =>
    rw [h] at key
    obtain ⟨h1, h2, h3, h4⟩ := key
    have e : vm.cu.toInt = b.toInt - (d + 1 : Nat) := by rw [h2]; exact int64_sub_nat_toInt_exact b (d + 1) (by omega)
    by_cases hd : ((d + 1 : Nat) : Int) ≤ st.vm.cu.toInt
    · obtain ⟨sv', k⟩ := h3 hd
      refine .inl ⟨by omega, .span d sv' ?_⟩
      rw [k]
      congr 2
      apply Int64.toInt_inj.mp
      have h2 := st.vm.cu.toInt_lt
      rw [e, Int64.toInt_ofInt_of_le (by omega) (by omega)]
      exact (int64_sub_nat_toInt_exact st.vm.cu (d + 1) hd).trans (by omega)
    · exact .inr ⟨by omega, .of_dry (h4 (by omega))⟩

/-- What `Poorer` says of a halt: it costs a unit. -/
theorem halt_cost {vm v : VmState} {a b' : Int64} {oa ob : PackedStepOutcome} {code : ExitCode} (key : Poorer vm a b' oa ob) (ha : 0 < a.toInt)
    (h : oa = .halt code v ∨ ∃ d sv, oa = .haltSpan d code v sv) : v.cu.toInt ≤ a.toInt - 1 := by
  have dry : Dry vm oa → v.cu.toInt ≤ a.toInt - 1 := fun ⟨w, h1, h2, _⟩ => by
    have e : v = w := by
      rcases h with rfl | ⟨d, sv, rfl⟩ <;> rcases h1 with h1 | ⟨d', sv', h1⟩ <;> cases h1 <;> rfl
    have : (0 : Int64).toInt = 0 := by decide
    rw [e, h2]; omega
  have one : ∀ n : Nat, 1 ≤ n → (n : Int) ≤ a.toInt → (a - Int64.ofInt (n : Int)).toInt ≤ a.toInt - 1 := fun n h1 h2 => by
    rw [int64_sub_nat_toInt_exact a n h2]; omega
  cases ob with
  | cont t => obtain ⟨-, rfl⟩ := key; rcases h with h | ⟨_, _, h⟩ <;> cases h
  | contSpan d t sv =>
    obtain ⟨-, -, -, k1, k2⟩ := key
    by_cases hd : ((d + 1 : Nat) : Int) ≤ a.toInt
    · obtain ⟨_, rfl⟩ := k1 hd; rcases h with h | ⟨_, _, h⟩ <;> cases h
    · exact dry (k2 (by omega))
  | halt c t =>
    obtain ⟨-, rfl⟩ := key
    rcases h with h | ⟨_, _, h⟩ <;> cases h
    exact one 1 (Nat.le_refl 1) (by omega)
  | haltSpan d c t sv =>
    obtain ⟨-, -, k1, k2⟩ := key
    by_cases hd : ((d + 1 : Nat) : Int) ≤ a.toInt
    · obtain ⟨_, rfl⟩ := k1 hd
      rcases h with h | ⟨_, _, h⟩ <;> cases h
      exact one (d + 1) (by omega) hd
    · exact dry (k2 (by omega))

/-- A slot that halts costs a unit. -/
theorem HaltsAt.units {code : ExitCode} {vm : VmState} (P : Plain ir st) (hv : 0 < st.vm.cu.toInt) (h : HaltsAt ir sys code vm st) :
    vm.cu.toInt ≤ st.vm.cu.toInt - 1 :=
  halt_cost (step_poorer (sys := sys) (b := 1024) P.lt P.cold P.quiet hv (by decide)) hv (by
    cases h with
    | now h => exact .inl h
    | span d sv h => exact .inr ⟨d, sv, h⟩)

/-- What only a system call touches stays. -/
theorem Took.side (P : Plain ir st) (hv : ¬ st.vm.cu ≤ 0) (h : Took ir sys c st t) : HostSide.of t.vm = .of st.vm := by
  have k := X64ReturnSites.stepOpView_side ir sys (ir.getSlot st.vm.pc) (st := { st with coldMidBlock := false }) (st' := t) P.quiet
  unfold Took at h
  rw [Arm64SliceSim.stepPackedIr_hot hv P.lt P.cold rfl] at h
  rcases h with ⟨h, -⟩ | ⟨_, h, -⟩
  · exact k.1 h
  · exact k.2 _ _ h

end

/-- A path over slots of a block, without a call, a return or a system call. -/
inductive PPath (ir : PackedIrProg) (sys : SyscallHandler) : Nat → PackedIrState → PackedIrState → Prop
  | refl (st : PackedIrState) : PPath ir sys 0 st st
  | step {c n : Nat} {st st' st'' : PackedIrState} (P : Plain ir st) (l : Local (ir.getSlot st.vm.pc)) (t : Took ir sys c st st') (p : PPath ir sys n st' st'') :
      PPath ir sys (n + c) st st''

theorem PPath.path {n : Nat} {st st' : PackedIrState} (h : PPath ir sys n st st') : GPath ir sys n st st' := by
  induction h with
  | refl => exact .refl _
  | step _ _ t _ ih => exact .step t ih

theorem ofInt_add (a : Int64) (m n : Nat) : a - Int64.ofInt (m : Int) - Int64.ofInt (n : Int) = a - Int64.ofInt ((n + m : Nat) : Int) := by
  apply Int64.toBitVec_inj.mp
  show a.toBitVec - BitVec.ofInt 64 (m : Int) - BitVec.ofInt 64 (n : Int) = a.toBitVec - BitVec.ofInt 64 ((n + m : Nat) : Int)
  rw [Int.natCast_add, BitVec.ofInt_add, BitVec.sub_sub, BitVec.add_comm]

theorem ofInt_none (a : Int64) : a - Int64.ofInt ((0 : Nat) : Int) = a := by
  apply Int64.toBitVec_inj.mp
  show a.toBitVec - 0#64 = a.toBitVec
  exact BitVec.sub_zero _

/-- What a path costs. -/
theorem PPath.units {n : Nat} {s t : PackedIrState} (p : PPath ir sys n s t) : (n : Int) + 256 ≤ s.vm.cu.toInt → t.vm.cu = s.vm.cu - Int64.ofInt (n : Int) := by
  induction p with
  | refl s => exact fun _ => (ofInt_none _).symm
  | @step c n s s' s'' P l t _ ih =>
    intro h
    obtain ⟨-, k, -⟩ := Took.poorer (b := s.vm.cu) P (by omega) (by omega) t
    rw [ih (by rw [k, int64_sub_nat_toInt_exact _ c (by omega)]; omega), k, ofInt_add]

/-- **A path of the guest with more units, seen from the guest itself**: it takes it to the end, or its units end on the way. -/
theorem PPath.poorer {n : Nat} {s t : PackedIrState} (p : PPath ir sys n s t) : ∀ {st : PackedIrState} {b : Int64}, s = st.atCu b →
    0 ≤ st.vm.cu.toInt → (n : Int) + 256 ≤ b.toInt →
    ((n : Int) ≤ st.vm.cu.toInt ∧ PPath ir sys n st (t.atCu (st.vm.cu - Int64.ofInt (n : Int)))) ∨ (st.vm.cu.toInt < n ∧ Spent ir sys st) := by
  induction p with
  | refl s =>
    intro st b hs h0 hb
    subst hs
    refine .inl ⟨h0, ?_⟩
    rw [ofInt_none]; exact .refl _
  | @step c n s s' s'' P l t p ih =>
    intro st b hs h0 hb
    subst hs
    have P' : Plain ir st := ⟨P.lt, P.cold, P.quiet⟩
    have c1 : 1 ≤ c := by rcases t with ⟨-, h⟩ | ⟨_, -, h⟩ <;> omega
    by_cases hz : st.vm.cu.toInt = 0
    · exact .inr ⟨by omega, .of_zero (Int64.toInt_inj.mp (by rw [hz]; rfl))⟩
    obtain ⟨-, k2, ⟨k3, k4⟩ | ⟨k3, k4⟩⟩ := Took.poorer P' (by omega) (by omega) t
    · have hv := int64_sub_nat_toInt_exact st.vm.cu c k3
      have hs' : s' = (s'.atCu (st.vm.cu - Int64.ofInt (c : Int))).atCu (b - Int64.ofInt (c : Int)) := by rw [← k2]; rfl
      rcases ih hs' (by show 0 ≤ (st.vm.cu - _).toInt; omega) (by rw [int64_sub_nat_toInt_exact b c (by omega)]; omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1 : (n : Int) ≤ (st.vm.cu - Int64.ofInt (c : Int)).toInt := h1
        refine .inl ⟨by omega, .step P' l k4 ?_⟩
        rw [← ofInt_add]; exact h2
      · have h1 : (st.vm.cu - Int64.ofInt (c : Int)).toInt < (n : Int) := h1
        exact .inr ⟨by omega, .later k4 (Took.side P' (by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega) k4) h2⟩
    · exact .inr ⟨by omega, .of_dry k4⟩

/-- **The meter ends at this slot**: the guest has `β` units more than the meter, and those that the meter knows of do not cover the slot. -/
def Short (ir : PackedIrProg) (sys : SyscallHandler) (β : Int) (st : PackedIrState) : Prop :=
  st.vm.cu.toInt - 1 - β < 0 ∨ (∃ c t, Took ir sys c st t ∧ t.vm.cu.toInt - β < 0) ∨
    ∃ code vm, HaltsAt ir sys code vm st ∧ vm.cu.toInt - β < 0

/-- The guest itself runs out at such a slot. -/
theorem Short.spent {st : PackedIrState} {b : Int64} (P : Plain ir st) (h0 : 0 ≤ st.vm.cu.toInt) (hb : 256 ≤ b.toInt) (hle : st.vm.cu.toInt ≤ b.toInt)
    (h : Short ir sys (b.toInt - st.vm.cu.toInt) (st.atCu b)) : Spent ir sys st := by
  by_cases hz : st.vm.cu.toInt = 0
  · exact .of_zero (Int64.toInt_inj.mp (by rw [hz]; rfl))
  rcases h with h | ⟨c, t, h, ht⟩ | ⟨code, vm, h, ht⟩
  · have h : b.toInt - 1 - (b.toInt - st.vm.cu.toInt) < 0 := h
    omega
  · obtain ⟨-, k, ⟨k3, -⟩ | ⟨-, k4⟩⟩ := Took.poorer P (by omega) hb h
    · rw [k, int64_sub_nat_toInt_exact b c (by omega)] at ht; omega
    · exact .of_dry k4
  · rcases HaltsAt.poorer P (by omega) hb h with ⟨h1, -⟩ | ⟨-, h1⟩
    · omega
    · exact h1

/-- A path that ends below the end of the meter comes to such a slot. -/
theorem PPath.short {n : Nat} {β : Int} {s t : PackedIrState} (p : PPath ir sys n s t) : 0 < n → t.vm.cu.toInt - β < 0 →
    ∃ n' s', PPath ir sys n' s s' ∧ Plain ir s' ∧ Short ir sys β s' := by
  induction p with
  | refl => intro h; omega
  | @step c n s s' s'' P l t p ih =>
    intro _ hlt
    by_cases hc : s'.vm.cu.toInt - β < 0
    · exact ⟨0, s, .refl _, P, .inr (.inl ⟨c, s', t, hc⟩)⟩
    · cases p with
      | refl => omega
      | @step c2 n2 _ s2 _ P2 _ t2 p2 =>
        have c1 : 1 ≤ c2 := by rcases t2 with ⟨-, h⟩ | ⟨_, -, h⟩ <;> omega
        obtain ⟨n', s1, q1, q2, q3⟩ := ih (by omega) hlt
        exact ⟨_, s1, .step P l t q1, q2, q3⟩

/-! ## Fewer units than `sure` -/

open Trjitt.Backend.X64Emit.Meter Trjitt.Backend.X64MeterCheck

/-- What a slot of a block has to satisfy for `short_fated`: with units enough it goes on to the next slot unless it may fault, and takes no less
    than `scan` counts. -/
def Runs (ir : PackedIrProg) (sys : SyscallHandler) (P : PackedIrState → Prop) (endPc : Nat) : Prop :=
  ∀ (st : PackedIrState) (b : Int64), P st → st.vm.pc < endPc → mayFault (ir.getSlot st.vm.pc) = false → 256 ≤ b.toInt →
    st.vm.pc + (ir.getSlot st.vm.pc).slotSpan < endPc → Plain ir st ∧ (∃ c t, Took ir sys c (st.atCu b) t ∧ minCuOf (ir.getSlot st.vm.pc) ≤ c ∧
      t.vm.pc = st.vm.pc + (ir.getSlot st.vm.pc).slotSpan ∧ ∀ v, P (t.atCu v))

/-- Under `Runs` and the final-slot hypothesis, a shortfall against `scan` gives
    eventual exhaustion as in `Spent`. That conclusion gives no bound on the halt PC. -/
theorem scan_spent {P : PackedIrState → Prop} {endPc : Nat} (R : Runs ir sys P endPc)
    (last : ∀ st, P st → st.vm.pc < endPc → mayFault (ir.getSlot st.vm.pc) = false → ¬ st.vm.pc + (ir.getSlot st.vm.pc).slotSpan < endPc →
      0 < st.vm.cu.toInt → st.vm.cu.toInt < minCuOf (ir.getSlot st.vm.pc) → Spent ir sys st) :
    ∀ (fuel pc cu : Nat) (st : PackedIrState), P st → st.vm.pc = pc → pc < endPc → 0 ≤ st.vm.cu.toInt →
      st.vm.cu.toInt + (cu : Int) < ((scan ir endPc fuel pc cu none).2 : Int) → Spent ir sys st
  | 0, pc, cu, st, _, _, _, h0, h => by
    unfold scan at h
    dsimp only [Option.getD] at h
    omega
  | fuel + 1, pc, cu, st, hP, hpc, hlt, h0, h => by
    by_cases hz : st.vm.cu.toInt = 0
    · exact .of_zero (Int64.toInt_inj.mp (by rw [hz]; rfl))
    have stuck : ∀ (f pc cu v : Nat), (scan ir endPc f pc cu (some v)).2 = v := by
      intro f
      induction f with
      | zero => intros; rfl
      | succ f ih => intro pc cu v; unfold scan; dsimp only; split; · exact ih _ _ v
                     rfl
    subst hpc
    unfold scan at h
    dsimp only at h
    cases hf : mayFault (ir.getSlot st.vm.pc) with
    | true =>
      rw [hf] at h
      simp only [Option.isNone_none, Bool.and_self, ↓reduceIte] at h
      split at h
      · rw [stuck] at h; omega
      · dsimp only [Option.getD] at h; omega
    | false =>
      rw [hf] at h
      simp only [Option.isNone_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hn
        obtain ⟨P', c, t, g1, g2, g3, g4⟩ := R st 1024 hP hlt hf (by decide) hn
        obtain ⟨-, -, ⟨k3, k4⟩ | ⟨-, k4⟩⟩ := Took.poorer P' (by omega) (by decide) g1
        · have hv := int64_sub_nat_toInt_exact st.vm.cu c k3
          refine .later k4 (Took.side P' (by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega) k4) ?_
          exact scan_spent R last fuel _ (cu + minCuOf (ir.getSlot st.vm.pc)) _ (g4 _) g3 hn (by show 0 ≤ (st.vm.cu - _).toInt; omega)
            (by
              have e : (t.atCu (st.vm.cu - Int64.ofInt (c : Int))).vm.cu.toInt = st.vm.cu.toInt - c := hv
              rw [e, Int.natCast_add]; omega)
        · exact .of_dry k4
      · rename_i hn
        dsimp only [Option.getD] at h
        exact last st hP hlt hf hn (by omega) (by omega)

#trjitt_verify_axioms Spent.later
#trjitt_verify_axioms Took.poorer
#trjitt_verify_axioms PPath.poorer
#trjitt_verify_axioms scan_spent

end Trjitt.Backend.X64ProgramSim
