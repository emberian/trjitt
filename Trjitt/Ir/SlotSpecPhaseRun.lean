-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.SlotSpecPhase
import Trjitt.Ir.SlotSpecPoor

/-!
# Phases are sound (`Trjitt.Ir.SlotSpec`)

`glue_sound`: from a state the template covers, the original and the residual get to one and the same state, or both run out of compute units on the way.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Backend
open Trjitt.Decompile.FissionCert (byteOf word_ext)
set_option linter.deprecated false

/-! ## 1. States up to the names of slots -/

/-- The state with every slot renamed. -/
def relabel (f : Nat → Nat) (s : VmState) : VmState :=
  { s with pc := f s.pc, frames := s.frames.map fun fr => { fr with returnPc := f fr.returnPc } }

theorem Origin.map_eq (φ : Origin) (s : VmState) : φ.map s = relabel φ.at s := rfl

theorem relabel_back (f : Nat → Nat) (s : VmState) (h : 0 < s.frames.size) :
    (relabel f s).frames.back! = { s.frames.back! with returnPc := f s.frames.back!.returnPc } := by
  show (s.frames.map _).back! = _
  rw [back!_eq, back!_eq, Array.size_map, getElem!_pos _ _ (by rw [Array.size_map]; omega), getElem!_pos _ _ (by omega), Array.getElem_map]

theorem relabel_frame (f : Nat → Nat) (s : VmState) (k : Nat) (h : k < s.frames.size) :
    (relabel f s).frames[k]! = { s.frames[k]! with returnPc := f s.frames[k]!.returnPc } := by
  show (s.frames.map fun fr => { fr with returnPc := f fr.returnPc })[k]! = _
  rw [getElem!_pos (s.frames.map _) k (by rw [Array.size_map]; exact h), getElem!_pos s.frames k h, Array.getElem_map]

theorem PrefixRel.relabel {T : Marks} {s t : VmState} (h : PrefixRel T s t) (f : Nat → Nat) : PrefixRel T (relabel f s) (relabel f t) := by
  refine ⟨congrArg f h.pc, ⟨?_, ?_, fun i hi => ?_⟩, h.regs, h.mem⟩
  · show (Array.map _ _).size = (Array.map _ _).size; rw [Array.size_map, Array.size_map, h.frames.size]
  · show _ = (Array.map _ _).size; rw [Array.size_map, h.frames.msize]
  · have hi : i < t.frames.size := by
      have : i < (Array.map _ t.frames).size := hi
      rwa [Array.size_map] at this
    rw [relabel_frame f t i hi, relabel_frame f s i (by rw [h.frames.size]; exact hi)]
    have r := h.frames.rel i hi
    exact ⟨congrArg f r.ret, r.r10, r.r6, r.r7, r.r8, r.r9⟩

theorem Copy.relabel {S : Prov} {I : ByteArray} {s : VmState} (h : Copy S I s) (f : Nat → Nat) : Copy S I (relabel f s) := by
  refine ⟨h.regs, h.stack, h.heap, h.input, ?_, fun k hk => ?_, h.ext⟩
  · show _ = (Array.map _ _).size; rw [Array.size_map]; exact h.frSize
  · have hk : k < s.frames.size := by
      have : k < (Array.map _ s.frames).size := hk
      rwa [Array.size_map] at this
    rw [relabel_frame f s k hk]; exact h.fr k hk

/-! ## 2. Where a run gets, whatever its fuel -/

/-- From `s` the program gets to `s'`, and whoever stops it before by its fuel sees it run out. -/
def Leads (P : PackedIrProg) (sys : SyscallHandler) (s s' : PackedIrState) : Prop :=
  ∃ J, 0 < J ∧ (∀ m, packedSemantics.runState P sys (J + m) s = packedSemantics.runState P sys m s') ∧
    ∀ f, f < J → ∃ v, packedSemantics.runState P sys f s = .halt .outOfCompute v

/-- A checked price for the registers and memory actually passed to the
handler. Slot renaming can only change the PC and saved return addresses.
The instruction itself has already consumed one unit. -/
def Unpaid (c : SyscallCfg) (allow : UInt32 → Bool) (op : IrOpView) (regs : Array UInt64)
    (mem : GuestMem) (cu : Int64) : Prop :=
  ∃ hash k t T S S' u, op = .callSyscall hash ∧ allow hash = true ∧
    PrefixRel T u t ∧ u.regs = regs ∧ u.mem = mem ∧ u.cu = cu - 1 ∧
    sysSkip c hash t T S = some (k, S') ∧
    0 < cu.toInt ∧ 0 ≤ u.cu.toInt ∧ u.cu.toInt < k.toNat

/-- The terminal result at sufficient fuel. The syscall alternative uses
the state just before dispatch, even if the handler overwrites its inputs. -/
def Broke (c : SyscallCfg) (allow : UInt32 → Bool) (P : PackedIrProg) (u : VmState)
    (e : ExitCode) (v : VmState) : Prop :=
  (e = .outOfCompute ∧ v.cu ≤ 0) ∨
  (e = .syscallAbort ∧ v.cu.toInt ≤ 0 ∧ v.pc = u.pc ∧ u.pc < P.numSlots ∧
    Unpaid c allow (P.getSlot u.pc) u.regs u.mem u.cu)

/-- At fuel n the interpreter still reports its cutoff. With one more
step and arbitrarily much additional fuel the same budget failure persists. -/
def BudgetAt (c : SyscallCfg) (allow : UInt32 → Bool) (P : PackedIrProg)
    (sys : SyscallHandler) (s : PackedIrState) (n : Nat) : Prop :=
  (∀ f, f ≤ n → ∃ v, packedSemantics.runState P sys f s = .halt .outOfCompute v) ∧
  ∃ u e v, packedSemantics.runState P sys n s = .halt .outOfCompute u ∧
    (∀ m, packedSemantics.runState P sys (n + 1 + m) s = .halt e v) ∧ Broke c allow P u e v

def Dies (c : SyscallCfg) (allow : UInt32 → Bool) (P : PackedIrProg)
    (sys : SyscallHandler) (s : PackedIrState) : Prop := ∃ n, BudgetAt c allow P sys s n

variable {P : PackedIrProg} {sys : SyscallHandler} {s s' s'' : PackedIrState}
variable {c : SyscallCfg} {allow : UInt32 → Bool}

theorem Leads.trans (h : Leads P sys s s') (h' : Leads P sys s' s'') : Leads P sys s s'' := by
  obtain ⟨J, j0, j1, j2⟩ := h
  obtain ⟨K, k0, k1, k2⟩ := h'
  refine ⟨J + K, by omega, fun m => by rw [Nat.add_assoc, j1, k1], fun f hf => ?_⟩
  by_cases g : f < J
  · exact j2 f g
  · obtain ⟨v, hv⟩ := k2 (f - J) (by omega)
    exact ⟨v, by rw [← hv, ← j1]; congr 1; omega⟩

theorem Leads.dies (h : Leads P sys s s') (h' : Dies c allow P sys s') : Dies c allow P sys s := by
  obtain ⟨J, _, run, short⟩ := h
  obtain ⟨n, early, u, e, v, pre, post, why⟩ := h'
  refine ⟨J + n, fun f hf => ?_, u, e, v, (run n).trans pre, fun m => ?_, why⟩
  · by_cases g : f < J
    · exact short f g
    rw [show f = J + (f - J) by omega, run]
    exact early _ (by omega)
  · rw [show J + n + 1 + m = J + (n + 1 + m) by omega, run, post]

theorem runState_zero (P : PackedIrProg) (sys : SyscallHandler) (s : PackedIrState) : packedSemantics.runState P sys 0 s = .halt .outOfCompute s.vm := by
  simp only [PackedSemantics.runState]

theorem leads_cont (h : stepPackedIr P sys s = .cont s') : Leads P sys s s' :=
  ⟨1, by omega, fun m => by rw [Nat.add_comm]; exact runState_succ_cont P sys m s s' h, fun f hf => by
    rw [show f = 0 by omega]; exact ⟨_, runState_zero P sys s⟩⟩

/-- `Leads`, for two handlers at once. -/
def Twin (P : PackedIrProg) (sys sys' : SyscallHandler) (s s' : PackedIrState) : Prop :=
  ∃ J, 0 < J ∧ (∀ m, packedSemantics.runState P sys (J + m) s = packedSemantics.runState P sys m s') ∧
    (∀ m, packedSemantics.runState P sys' (J + m) s = packedSemantics.runState P sys' m s') ∧ ∀ f, f < J → ∃ v, packedSemantics.runState P sys f s = .halt .outOfCompute v

theorem Twin.leads {sys' : SyscallHandler} (h : Twin P sys sys' s s') : Leads P sys s s' := by
  obtain ⟨J, h0, h1, -, h2⟩ := h
  exact ⟨J, h0, h1, h2⟩

/-- One step, which may stand for several of the original's. -/
def Steps (P : PackedIrProg) (sys : SyscallHandler) (s s' : PackedIrState) : Prop :=
  stepPackedIr P sys s = .cont s' ∨ ∃ e sv, stepPackedIr P sys s = .contSpan e s' sv

theorem steps_leads {sys' : SyscallHandler} (h : Steps P sys s s') (he : stepPackedIr P sys' s = stepPackedIr P sys s) : Twin P sys sys' s s' := by
  rcases h with h | ⟨e, sv, h⟩
  · refine ⟨1, by omega, fun m => by rw [Nat.add_comm]; exact runState_succ_cont P sys m s s' h, fun m => by rw [Nat.add_comm]; exact runState_succ_cont P sys' m s s' (he.trans h),
      fun f hf => ?_⟩
    rw [show f = 0 by omega]; exact ⟨_, runState_zero P sys s⟩
  · have h' := he.trans h
    refine ⟨e + 1, by omega, fun m => ?_, fun m => ?_, fun f hf => ?_⟩
    · rw [show e + 1 + m = (e + m) + 1 by omega]
      simp only [PackedSemantics.runState, packedSemantics, h]
      rw [if_pos (by omega), show e + m - e = m by omega]
    · rw [show e + 1 + m = (e + m) + 1 by omega]
      simp only [PackedSemantics.runState, packedSemantics, h']
      rw [if_pos (by omega), show e + m - e = m by omega]
    · cases f with
      | zero => exact ⟨_, runState_zero P sys s⟩
      | succ f =>
        simp only [PackedSemantics.runState, packedSemantics, h]
        rw [if_neg (by omega)]
        exact ⟨_, rfl⟩

theorem Steps.leads (h : Steps P sys s s') : Leads P sys s s' := (steps_leads h rfl).leads

theorem dies_halt {e : ExitCode} {v : VmState} (h : stepPackedIr P sys s = .halt e v)
    (hb : Broke c allow P s.vm e v) : Dies c allow P sys s := by
  refine ⟨0, fun f hf => ?_, _, _, _, runState_zero P sys s, fun m => ?_, hb⟩
  · rw [show f = 0 by omega]; exact ⟨_, runState_zero P sys s⟩
  · rw [Nat.add_comm 1 m]
    simp only [PackedSemantics.runState, packedSemantics, h]

/-- Without units a program stops at its next instruction. -/
theorem stops_cu (h : s.vm.cu ≤ 0) (f : Nat) : ∃ v, packedSemantics.runState P sys f s = .halt .outOfCompute v := by
  cases f with
  | zero => exact ⟨_, runState_zero P sys s⟩
  | succ f => exact ⟨s.vm, by simp only [PackedSemantics.runState, packedSemantics, stepPackedIr, h, ↓reduceIte]⟩

theorem dies_cu (h : s.vm.cu ≤ 0) : Dies c allow P sys s :=
  dies_halt (e := .outOfCompute) (v := s.vm) (by simp only [stepPackedIr, h, ↓reduceIte]) (.inl ⟨rfl, h⟩)

/-- Peel a funded prefix. If the cutoff precedes its end, the only
possible stable result there is an OOC with no units left. -/
theorem Leads.peel (h : Leads P sys s s') {n : Nat} (d : BudgetAt c allow P sys s n) :
    s'.vm.cu ≤ 0 ∨ ∃ k, k < n ∧ BudgetAt c allow P sys s' k := by
  obtain ⟨J, pos, run, _⟩ := h
  obtain ⟨early, u, e, v, pre, post, why⟩ := d
  by_cases g : n < J
  · have hh := post (J - (n + 1))
    rw [show n + 1 + (J - (n + 1)) = J + 0 by omega, run, runState_zero] at hh
    cases hh
    exact .inl (why.resolve_right (fun h => by cases h.1)).2
  refine .inr ⟨n - J, by omega, fun f hf => ?_, u, e, v, ?_, fun m => ?_, why⟩
  · rw [← run]; exact early _ (by omega)
  · rw [← run, show J + (n - J) = n by omega]; exact pre
  · rw [← run, show J + (n - J + 1 + m) = n + 1 + m by omega, post]

/-- What a host asserts of the calls a phase may skip, with fewer units than their price: they end the program and leave no units. -/
def ExactPoor (c : SyscallCfg) (allow : UInt32 → Bool) (sys : SyscallHandler) : Prop :=
  ∀ h s k, allow h = true → (∃ t T S S', PrefixRel T s t ∧ sysSkip c h t T S = some (k, S')) → 0 ≤ s.cu.toInt → s.cu.toInt < k.toNat →
    ∃ v, sys h s = .halt .syscallAbort v ∧ v.cu.toInt ≤ 0

/-- Giving up is no call a phase skips. -/
theorem sysSkip_not_bail {c : SyscallCfg} {h : UInt32} {t : VmState} {T : Marks} {S S' : Prov} {k : UInt64} (hk : sysSkip c h t T S = some (k, S')) : h ≠ SYS_BAIL := by
  rintro rfl
  unfold sysSkip at hk
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)] at hk
  cases hk

theorem Dies.outcome (d : Dies c allow P sys s) (f : Nat) :
    ∃ e v, packedSemantics.runState P sys f s = .halt e v ∧
      (e = .outOfCompute ∨ (e = .syscallAbort ∧ v.cu.toInt ≤ 0 ∧ P.getSlot v.pc ≠ .callSyscall SYS_BAIL)) := by
  obtain ⟨n, early, u, e, v, _, post, why⟩ := d
  by_cases g : f ≤ n
  · obtain ⟨w, hw⟩ := early f g
    exact ⟨_, _, hw, .inl rfl⟩
  refine ⟨e, v, by rw [show f = n + 1 + (f - (n + 1)) by omega, post], ?_⟩
  rcases why with h | ⟨he, hz, ep, _, _, _, _, _, _, _, _, op, _, _, _, _, _, price, _⟩
  · exact .inl h.1
  refine .inr ⟨he, hz, ?_⟩
  rw [ep, op]
  exact fun eq => sysSkip_not_bail price (by injection eq)

section
variable {M : SysModel} {st : VmState} {I : ByteArray}

theorem int64_le_zero {x : Int64} : x ≤ 0 ↔ x.toInt ≤ 0 := by rw [Int64.le_iff_toInt_le]; exact Iff.rfl

/-- A no-op of `n` units. -/
theorem nop_run {s : PackedIrState} {a : Trail} (h : On I st s a) (hle : (a.k : Int) ≤ st.cu.toInt) (n : UInt8) (hop : P.getSlot a.t.pc = .nop n) (hlt : a.t.pc < P.numSlots) :
    let b : Trail := { a with t := { a.t with pc := a.t.pc + 1 }, k := a.k + Nat.max 1 n.toNat }
    ((b.k : Int) ≤ st.cu.toInt → ∃ s', On I st s' b ∧ Steps P sys s s') ∧ (st.cu.toInt < b.k → Dies c allow P sys s) := by
  intro b
  have hpc : s.vm.pc = a.t.pc := h.rel.pc
  have hcu := h.cu
  have hC : 1 ≤ Nat.max 1 n.toNat := Nat.le_max_left _ _
  have hn : n.toNat < 256 := n.toNat_lt
  have hC2 : Nat.max 1 n.toNat < 256 := Nat.max_lt.mpr ⟨by omega, hn⟩
  generalize hCe : Nat.max 1 n.toNat = C at *
  have hbk : b.k = a.k + C := by show a.k + Nat.max 1 n.toNat = _; rw [hCe]
  have hstep : 0 < s.vm.cu.toInt → stepPackedIr P sys s = stepMacroFixed { s with coldMidBlock := false } C
      { ({ s with coldMidBlock := false } : PackedIrState) with vm := { s.vm with cu := s.vm.cu - Int64.ofInt C, pc := s.vm.pc + 1 }, coldMidBlock := false } := fun hp => by
    have hop : P.getSlot s.vm.pc = .nop n := by rw [hpc]; exact hop
    rw [step_warm P sys s (by rw [int64_le_zero]; omega) (by rw [hpc]; exact hlt) h.warm, hop]
    simp only [stepOpView, hCe]
    rfl
  constructor
  · intro hb
    have hp : 0 < s.vm.cu.toInt := by omega
    have hsub : (s.vm.cu - Int64.ofInt C).toInt = s.vm.cu.toInt - C := by
      have h1 : (Int64.ofInt (C : Int)).toInt = C := Int64.toInt_ofInt_of_le (by omega) (by omega)
      have := Int64.toInt_lt s.vm.cu
      rw [Int64.toInt_sub, h1, Int.bmod_eq_of_le (by omega) (by omega)]
    refine ⟨{ vm := { s.vm with cu := s.vm.cu - Int64.ofInt C, pc := s.vm.pc + 1 }, coldMidBlock := false, win0 := s.win0, win1 := s.win1 }, ?_, ?_⟩
    · exact ⟨h.rel.jump (s.vm.cu - Int64.ofInt C) _ _ (congrArg (· + 1) hpc), h.copy.congr rfl rfl rfl, rfl, h.win0, h.win1,
        by show (s.vm.cu - Int64.ofInt C).toInt = _; rw [hsub, hcu, hbk]; push_cast; omega, h.fv, h.fl, h.fk, h.rd, h.rp, h.ro, h.ext⟩
    · have hs := hstep hp
      unfold stepMacroFixed stepMacroCond at hs
      have hm : Nat.max 1 C = C := Nat.max_eq_right hC
      have hge : ¬ s.vm.cu.toInt < (C : Int) := by omega
      simp only [hm, hge, ↓reduceIte] at hs
      by_cases hc1 : C ≤ 1
      · rw [if_pos hc1] at hs; exact .inl hs
      · rw [if_neg hc1] at hs; exact .inr ⟨_, _, hs⟩
  · intro hb
    by_cases hp : 0 < s.vm.cu.toInt
    · have hs := hstep hp
      unfold stepMacroFixed stepMacroCond at hs
      have hm : Nat.max 1 C = C := Nat.max_eq_right hC
      have hge : s.vm.cu.toInt < (C : Int) := by omega
      simp only [hm, hge, ↓reduceIte] at hs
      split at hs
      · exact dies_halt hs (.inl ⟨rfl, by show (0 : Int64) ≤ 0; decide⟩)
      · let j := s.vm.cu.toInt.toNat - 1
        have cut : ∀ f, ∃ v, packedSemantics.runState P sys f s = .halt .outOfCompute v := by
          intro f
          cases f with
          | zero => exact ⟨_, runState_zero P sys s⟩
          | succ f =>
            simp only [PackedSemantics.runState, packedSemantics, hs]
            split <;> exact ⟨_, rfl⟩
        obtain ⟨u, hu⟩ := cut j
        refine ⟨j, fun f _ => cut f, u, .outOfCompute, { s.vm with cu := 0, pc := s.vm.pc + s.vm.cu.toInt.toNat },
          hu, fun m => ?_, .inl ⟨rfl, by show (0 : Int64) ≤ 0; decide⟩⟩
        rw [show j + 1 + m = (j + m) + 1 by omega]
        simp only [PackedSemantics.runState, packedSemantics, hs]
        rw [if_pos (by unfold j; omega)]
    · exact dies_cu (by rw [int64_le_zero]; omega)

theorem phaseStep_k {a b : Trail} (hk : phaseStep c allow M P a = some b) : a.k ≤ b.k := by
  unfold phaseStep at hk
  split at hk
  · split at hk
    · cases hk; exact Nat.le_add_right _ _
    · cases hk
  · exact skipStep_k hk

/-- One step of a phase: the state it leads to, or the budget is too small and the program dies. -/
theorem phaseStep_run (hM : M.Sound sys) (hX : Exact c allow sys) (hY : ExactPoor c allow sys) {s : PackedIrState} {a b : Trail} (h : On I st s a) (hle : (a.k : Int) ≤ st.cu.toInt)
    (hk : phaseStep c allow M P a = some b) :
    ((b.k : Int) ≤ st.cu.toInt → ∃ s', On I st s' b ∧ Steps P sys s s') ∧ (st.cu.toInt < b.k → Dies c allow P sys s) := by
  unfold phaseStep at hk
  split at hk
  · rename_i n hop
    split at hk
    · rename_i hlt; cases hk; exact nop_run h hle n hop hlt
    · cases hk
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · obtain ⟨s', h1, h2⟩ := skipStep_run hM hX h hk hb
    exact ⟨s', h2, .inl h1⟩
  · have hcu := h.cu
    by_cases hp : 0 < s.vm.cu.toInt
    rotate_left
    · exact dies_cu (by rw [int64_le_zero]; omega)
    obtain ⟨t, T, S, k⟩ := a
    unfold skipStep at hk
    dsimp only at hk hcu hle
    split at hk
    rotate_left
    · cases hk
    rename_i hlt
    have hpc : s.vm.pc = t.pc := h.rel.pc
    split at hk
    · rename_i hash hop
      split at hk
      rotate_left
      · cases hk
      rename_i hal
      split at hk
      · cases hk
      rename_i n S' hs
      rw [Option.map_eq_some_iff] at hk
      obtain ⟨⟨t', T'⟩, hm, rfl⟩ := hk
      dsimp only at hb
      have hrel1 : PrefixRel T { s.vm with cu := s.vm.cu - 1, pc := s.vm.pc + 1 } { t with pc := t.pc + 1 } := PrefixRel.jump (T := T) (t := t) h.rel (s.vm.cu - 1) _ _ (congrArg (· + 1) hpc)
      have h1 := sub_one_toInt hp
      obtain ⟨v', hv', hc'⟩ := hY _ _ _ hal ⟨_, _, _, _, hrel1, hs⟩ (by show 0 ≤ (s.vm.cu - 1).toInt; omega) (by show (s.vm.cu - 1).toInt < _; push_cast at hb; omega)
      refine dies_halt (e := .syscallAbort) (v := { v' with pc := s.vm.pc }) ?_
        (.inr ⟨rfl, hc', rfl, by rw [hpc]; exact hlt, hash, n, _, _, _, _, _,
          by rw [hpc]; exact hop, hal, hrel1, rfl, rfl, rfl, hs, hp,
          by show 0 ≤ (s.vm.cu - 1).toInt; omega,
          by show (s.vm.cu - 1).toInt < _; push_cast at hb; omega⟩)
      rw [step_warm P sys s (by rw [int64_le_zero]; omega) (by rw [hpc]; exact hlt) h.warm, hpc, hop]
      simp only [stepOpView, IrOpView.slotSpan]
      rw [← hpc]
      have : sys hash { s.vm with cu := s.vm.cu - 1, pc := s.vm.pc + 1 } = .halt .syscallAbort v' := hv'
      rw [this]
    · split at hk
      · cases hk
      rw [Option.map_eq_some_iff] at hk
      obtain ⟨⟨t', T'⟩, hm, rfl⟩ := hk
      dsimp only at hb
      push_cast at hb
      omega

theorem phaseRun_k : ∀ (n : Nat) (a b : Trail), phaseRun c allow M P n a = some b → a.k ≤ b.k
  | 0, a, b, h => by cases h; exact Nat.le_refl _
  | n + 1, a, b, h => by
    obtain ⟨a', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact Nat.le_trans (phaseStep_k h1) (phaseRun_k n a' b h2)

/-- **A phase, for every budget.** -/
theorem phaseRun_run (hM : M.Sound sys) (hX : Exact c allow sys) (hY : ExactPoor c allow sys) : ∀ (n : Nat) (a b : Trail) (s : PackedIrState), 0 < n → phaseRun c allow M P n a = some b →
    On I st s a → (a.k : Int) ≤ st.cu.toInt →
    ((b.k : Int) ≤ st.cu.toInt → ∃ s', On I st s' b ∧ Leads P sys s s') ∧ (st.cu.toInt < b.k → Dies c allow P sys s)
  | 0, _, _, _, h0, _, _, _ => absurd h0 (Nat.lt_irrefl 0)
  | n + 1, a, b, s, _, h, hs, hle => by
    obtain ⟨a', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have r := phaseStep_run hM hX hY hs hle h1
    have hk := phaseRun_k n a' b h2
    by_cases hc : (a'.k : Int) ≤ st.cu.toInt
    rotate_left
    · exact ⟨fun hb => by omega, fun _ => r.2 (by omega)⟩
    obtain ⟨s1, o1, l1⟩ := r.1 hc
    have l1 := l1.leads
    cases n with
    | zero => cases h2; exact ⟨fun _ => ⟨s1, o1, l1⟩, fun hb => by omega⟩
    | succ n =>
      have q := phaseRun_run hM hX hY (n + 1) a' b s1 (Nat.succ_pos n) h2 o1 hc
      refine ⟨fun hb => ?_, fun hb => l1.dies (q.2 hb)⟩
      obtain ⟨s2, o2, l2⟩ := q.1 hb
      exact ⟨s2, o2, l1.trans l2⟩

/-- The system calls a phase makes are no invocations. -/
theorem sysSkip_quiet {h : UInt32} {t : VmState} {T : Marks} {S S' : Prov} {k : UInt64} (hk : sysSkip c h t T S = some (k, S')) : isCpiHash h = false := by
  unfold sysSkip at hk
  split at hk
  · rename_i hh; rcases hh with rfl | rfl <;> decide
  split at hk
  · rename_i hh; subst hh; decide
  split at hk
  · rename_i hh; subst hh; decide
  split at hk
  · rename_i hh; subst hh; decide
  split at hk
  · rename_i hh
    simp only [isTypedGetter, Bool.or_eq_true, beq_iff_eq] at hh
    rcases hh with ((rfl | rfl) | rfl) | rfl <;> decide
  split at hk
  · rename_i hh; subst hh; decide
  split at hk
  · rename_i hh; subst hh; decide
  · cases hk

/-- Handlers that differ in invocations only. -/
def SameOutside (sys sys' : SyscallHandler) : Prop := ∀ h s, isCpiHash h = false → sys' h s = sys h s

theorem step_same {sys' : SyscallHandler} (hq : SameOutside sys sys') {s : PackedIrState} (hw : s.coldMidBlock = false) (hn : s.vm.pc < P.numSlots → invokes (P.getSlot s.vm.pc) = false) :
    stepPackedIr P sys' s = stepPackedIr P sys s := by
  by_cases hcu : s.vm.cu ≤ 0
  · simp only [stepPackedIr, hcu, ↓reduceIte]
  by_cases hlt : s.vm.pc < P.numSlots
  · rw [step_warm P sys' s hcu hlt hw, step_warm P sys s hcu hlt hw]
    refine stepOpView_handler P sys sys' _ _ fun hash e => hq _ _ ?_
    have := hn hlt
    rw [e] at this
    exact this
  · simp only [stepPackedIr, hcu, Nat.le_of_not_gt hlt, ↓reduceIte]

/-- A phase goes the same way whatever invocations do. -/
theorem phaseRun_same {sys' : SyscallHandler} (hq : SameOutside sys sys') (hM : M.Sound sys) (hX : Exact c allow sys) (hY : ExactPoor c allow sys) :
    ∀ (n : Nat) (a b : Trail) (s : PackedIrState), 0 < n → phaseRun c allow M P n a = some b → On I st s a → (a.k : Int) ≤ st.cu.toInt → (b.k : Int) ≤ st.cu.toInt →
    ∃ s', On I st s' b ∧ Twin P sys sys' s s'
  | 0, _, _, _, h0, _, _, _, _ => absurd h0 (Nat.lt_irrefl 0)
  | n + 1, a, b, s, _, h, hs, hle, hb => by
    obtain ⟨a', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have hk := phaseRun_k n a' b h2
    obtain ⟨s1, o1, l1⟩ := (phaseStep_run hM hX hY hs hle h1).1 (by omega)
    have same : stepPackedIr P sys' s = stepPackedIr P sys s := by
      refine step_same hq hs.warm fun _ => ?_
      rw [show s.vm.pc = a.t.pc from hs.rel.pc]
      cases hop : P.getSlot a.t.pc with
      | callSyscall q =>
        unfold phaseStep skipStep at h1
        rw [hop] at h1
        dsimp only at h1
        rw [hop] at h1
        dsimp only at h1
        split at h1
        rotate_left
        · cases h1
        split at h1
        rotate_left
        · cases h1
        split at h1
        · cases h1
        rename_i hsk
        exact sysSkip_quiet hsk
      | _ => rfl
    obtain ⟨J, j0, j1, j1', j2⟩ := steps_leads l1 same
    cases n with
    | zero => cases h2; exact ⟨s1, o1, J, j0, j1, j1', j2⟩
    | succ n =>
      obtain ⟨s2, o2, K, k0, k1, k1', k2⟩ := phaseRun_same hq hM hX hY (n + 1) a' b s1 (Nat.succ_pos n) h2 o1 (by omega) hb
      refine ⟨s2, o2, J + K, by omega, fun m => by rw [Nat.add_assoc, j1, k1], fun m => by rw [Nat.add_assoc, j1', k1'], fun f hf => ?_⟩
      by_cases g : f < J
      · exact j2 f g
      · obtain ⟨v, hv⟩ := k2 (f - J) (by omega)
        exact ⟨v, by rw [← hv, ← j1]; congr 1; omega⟩

end

/-! ## 3. Agreement up to the names of slots -/

theorem On.relabel {I : ByteArray} {st : VmState} {s : PackedIrState} {a : Trail} (h : On I st s a) (f : Nat → Nat) :
    On I st { s with vm := relabel f s.vm } { a with t := relabel f a.t } :=
  ⟨h.rel.relabel f, h.copy.relabel f, h.warm, h.win0, h.win1, h.cu, h.fv, h.fl, h.fk, h.rd, h.rp, h.ro, h.ext⟩

theorem agreeBy_agree {φ : Origin} {a b : Trail} (h : agreeBy φ a b = true) : agree a { b with t := φ.map b.t } = true := by
  unfold agreeBy at h
  obtain ⟨h1, hb0⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hrest, ha0⟩ := Bool.and_eq_true_iff.mp h1
  replace ha0 : a.t.mem.extRegions.size = 0 := of_decide_eq_true ha0
  replace hb0 : b.t.mem.extRegions.size = 0 := of_decide_eq_true hb0
  unfold agree
  have e : (φ.map b.t).frames.size = b.t.frames.size := Array.size_map
  have em : (φ.map b.t).mem = b.t.mem := rfl
  have er : (φ.map b.t).regs = b.t.regs := rfl
  have ep : (φ.map b.t).pc = φ.at b.t.pc := rfl
  have hall0 : ∀ f, allBelow f 0 = true := fun _ => rfl
  simp only [e, em, er, ep, ha0, hb0, decide_true, hall0, Bool.and_true]
  exact hrest

/-! ## 4. The state a phase begins in names its own bytes -/

/-- Eight bytes of a register file or a call stack. -/
def savedAt (f : CallFrame) (j : Nat) : UInt64 := if j < 8 then f.savedR6 else if j < 16 then f.savedR7 else if j < 24 then f.savedR8 else f.savedR9

/-- The byte at a position of `layoutOf`. -/
def imageAt (s : VmState) (l : Layout) (p : Nat) : UInt8 :=
  if p < l.heap then s.mem.stack.data.get! p
  else if p < l.input then s.mem.heap.data.get! (p - l.heap)
  else if p < l.regs then s.mem.input.data.get! (p - l.input)
  else if p < l.fr then byteOf s.regs[(p - l.regs) / 8]! ((p - l.regs) % 8)
  else byteOf (savedAt s.frames[(p - l.fr) / 32]! ((p - l.fr) % 32)) ((p - l.fr) % 32 % 8)

def imageOf (s : VmState) : ByteArray :=
  let l := layoutOf s
  ⟨(Array.range (l.fr + 32 * s.frames.size)).map (imageAt s l)⟩

theorem imageOf_get (s : VmState) (p : Nat) (h : p < (layoutOf s).fr + 32 * s.frames.size) : (imageOf s).get! p = imageAt s (layoutOf s) p := by
  show ((Array.range _).map _)[p]! = _
  rw [getElem!_pos _ _ (by rw [Array.size_map, Array.size_range]; exact h), Array.getElem_map, Array.getElem_range]

theorem layoutOf_eq {T : Marks} {s t : VmState} (h : PrefixRel T s t) : layoutOf s = layoutOf t := by
  unfold layoutOf
  rw [h.mem.stack.size, h.mem.heap.size, h.mem.input.size]

theorem srcOk_at {s : VmState} {p : Nat} {b : UInt8} (hp : p < (layoutOf s).fr + 32 * s.frames.size) (h : b = imageAt s (layoutOf s) p) : SrcOk (imageOf s) (257 + p) b :=
  .inr (.inr ⟨by omega, by rw [Nat.add_sub_cancel_left, imageOf_get s p hp]; exact h⟩)

theorem getD_map_range (n i : Nat) (f : Nat → Nat) : ((Array.range n).map f).getD i 0 = if i < n then f i else 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]
  split <;> rfl

/-- **At the start every marked byte is its own source.** -/
theorem Copy.here {T : Marks} {s t : VmState} (h : PrefixRel T s t) : Copy (.here t T) (imageOf s) s := by
  have hl := layoutOf_eq h
  have l1 : (layoutOf s).heap = s.mem.stack.data.size := rfl
  have l2 : (layoutOf s).input = s.mem.stack.data.size + s.mem.heap.data.size := rfl
  have l3 : (layoutOf s).regs = s.mem.stack.data.size + s.mem.heap.data.size + s.mem.input.data.size := rfl
  have l4 : (layoutOf s).fr = s.mem.stack.data.size + s.mem.heap.data.size + s.mem.input.data.size + 88 := rfl
  have word : ∀ (o : Nat) (m : Bool) (v : UInt64), (∀ i, i < 8 → o + i < (layoutOf s).fr + 32 * s.frames.size ∧ byteOf v i = imageAt s (layoutOf s) (o + i)) →
      RegOk (imageOf s) (if m then (Array.range 8).map fun i => 257 + o + i else #[]) v := by
    intro o m v hv i hi
    cases m with
    | false => exact SrcOk.none
    | true =>
      show SrcOk _ (((Array.range 8).map _).getD i 0) _
      rw [getD_map_range, if_pos hi, Nat.add_assoc]
      exact srcOk_at (hv i hi).1 (hv i hi).2
  have own : ∀ (o n : Nat) (mk d : ByteArray), n = d.size → (∀ i, i < n → o + i < (layoutOf s).fr + 32 * s.frames.size ∧ d.get! i = imageAt s (layoutOf s) (o + i)) →
      MemOk (imageOf s) ((Array.range n).map fun i => if mk.get! i = 0 then 0 else 257 + o + i) d := by
    intro o n mk d hn hd i hi
    rw [getD_map_range, if_pos (by omega)]
    split
    · exact SrcOk.none
    · rw [Nat.add_assoc]; exact srcOk_at (hd i (by omega)).1 (hd i (by omega)).2
  refine ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, fun k hk => ?_, fun _ _ _ _ => SrcOk.none⟩
  · show RegOk _ (((Array.range 11).map _).getD r #[]) _
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos hr]
    rw [← hl]
    refine word _ _ _ fun i hi => ⟨by omega, ?_⟩
    unfold imageAt
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [show ((layoutOf s).regs + 8 * r + i - (layoutOf s).regs) / 8 = r by omega, show ((layoutOf s).regs + 8 * r + i - (layoutOf s).regs) % 8 = i by omega]
  · refine own 0 _ _ _ h.mem.stack.size.symm fun i hi => ⟨by have := h.mem.stack.size; omega, ?_⟩
    unfold imageAt
    rw [if_pos (by have := h.mem.stack.size; omega), Nat.zero_add]
  · show MemOk _ ((Array.range t.mem.heap.data.size).map fun i => if T.heap.get! i = 0 then 0 else 257 + (layoutOf t).heap + i) _
    rw [← hl]
    refine own _ _ _ _ h.mem.heap.size.symm fun i hi => ⟨by have := h.mem.heap.size; omega, ?_⟩
    have := h.mem.heap.size
    unfold imageAt
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · show MemOk _ ((Array.range t.mem.input.data.size).map fun i => if T.input.get! i = 0 then 0 else 257 + (layoutOf t).input + i) _
    rw [← hl]
    refine own _ _ _ _ h.mem.input.size.symm fun i hi => ⟨by have := h.mem.input.size; omega, ?_⟩
    have := h.mem.input.size
    unfold imageAt
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · show ((Array.range _).map _).size = _
    rw [Array.size_map, Array.size_range, h.frames.size]
  · have hk' : k < t.frames.size := by rw [← h.frames.size]; exact hk
    have e : (Prov.here t T).fr[k]! = (let m := T.fm[k]!; let o := (layoutOf t).fr + 32 * k
        ((if m.m6 then (Array.range 8).map fun i => 257 + o + i else #[] : Srcs), (if m.m7 then (Array.range 8).map fun i => 257 + (o + 8) + i else #[] : Srcs),
          (if m.m8 then (Array.range 8).map fun i => 257 + (o + 16) + i else #[] : Srcs), (if m.m9 then (Array.range 8).map fun i => 257 + (o + 24) + i else #[] : Srcs))) := by
      show ((Array.range _).map _)[k]! = _
      rw [getElem!_pos _ _ (by rw [Array.size_map, Array.size_range]; exact hk'), Array.getElem_map, Array.getElem_range]
    rw [e, ← hl]
    have fr : ∀ (d : Nat) (v : UInt64), d < 4 → (∀ i, i < 8 → savedAt s.frames[k]! (8 * d + i) = v) → ∀ i, i < 8 →
        (layoutOf s).fr + 32 * k + 8 * d + i < (layoutOf s).fr + 32 * s.frames.size ∧ byteOf v i = imageAt s (layoutOf s) ((layoutOf s).fr + 32 * k + 8 * d + i) := by
      intro d v hd hv i hi
      refine ⟨by omega, ?_⟩
      unfold imageAt
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [show ((layoutOf s).fr + 32 * k + 8 * d + i - (layoutOf s).fr) / 32 = k by omega, show ((layoutOf s).fr + 32 * k + 8 * d + i - (layoutOf s).fr) % 32 = 8 * d + i by omega,
        hv i hi, show (8 * d + i) % 8 = i by omega]
    refine ⟨word _ _ _ (fr 0 _ (by omega) fun i hi => ?_), word _ _ _ (fr 1 _ (by omega) fun i hi => ?_), word _ _ _ (fr 2 _ (by omega) fun i hi => ?_), word _ _ _ (fr 3 _ (by omega) fun i hi => ?_)⟩ <;>
      unfold savedAt
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- A state with its caches empty. -/
structure NoCache (s : PackedIrState) : Prop where
  warm : s.coldMidBlock = false
  win0 : s.win0 = none
  win1 : s.win1 = none

/-- **A phase of the residual stands for its stretch of the original.** From states that are equal up to `φ`, either both programs get to states that are equal up to `φ` and that `z`
covers, or both run out of compute units. -/
theorem glue_sound {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {φ : Origin} {B R : PackedIrProg} {sys sys' : SyscallHandler} (hq : SameOutside sys sys') (hM : M.Sound sys)
    (hX : Exact c allow sys) (hY : ExactPoor c allow sys) {n m : Nat} {x z : PrefixState} (h : glue c allow M φ B R n m x = some z) (hn : 0 < n) (hm : 0 < m) {s : PackedIrState} (hs : NoCache s)
    (hr : PrefixRel x.T s.vm x.t) :
    (∃ s', NoCache s' ∧ PrefixRel z.T s'.vm z.t ∧ Twin R sys sys' s s' ∧ Leads B sys { s with vm := φ.map s.vm } { s' with vm := φ.map s'.vm }) ∨
      (Dies c allow R sys s ∧ Dies c allow B sys { s with vm := φ.map s.vm }) := by
  unfold glue at h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  rename_i a b ha hb
  split at h
  rotate_left
  · cases h
  rename_i hg
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨g1, g2⟩ := hg
  have c0 := Copy.here hr
  by_cases h0 : s.vm.cu ≤ 0
  · exact .inr ⟨dies_cu h0, dies_cu h0⟩
  have h0 : 0 < s.vm.cu.toInt := by rw [int64_le_zero] at h0; omega
  have oR : On (imageOf s.vm) s.vm s ⟨x.t, x.T, .here x.t x.T, 0⟩ :=
    ⟨hr, c0, hs.warm, hs.win0, hs.win1, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have oB : On (imageOf s.vm) (φ.map s.vm) { s with vm := φ.map s.vm } ⟨φ.map x.t, x.T, .here x.t x.T, 0⟩ :=
    ⟨hr.relabel φ.at, c0.relabel φ.at, hs.warm, hs.win0, hs.win1, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have rR := phaseRun_run hM hX hY m _ b s hm hb oR (by show ((0 : Nat) : Int) ≤ _; omega)
  have rB := phaseRun_run hM hX hY n _ a _ hn ha oB (by show ((0 : Nat) : Int) ≤ s.vm.cu.toInt; omega)
  by_cases hc : (b.k : Int) ≤ s.vm.cu.toInt
  · obtain ⟨sR, o1, l1⟩ := phaseRun_same hq hM hX hY m _ b s hm hb oR (by show ((0 : Nat) : Int) ≤ _; omega) hc
    obtain ⟨sB, o2, l2⟩ := rB.1 (by rw [g2]; exact hc)
    refine .inl ⟨sR, ⟨o1.warm, o1.win0, o1.win1⟩, o1.rel, l1, ?_⟩
    have e := agree_sound (agreeBy_agree g1) o2 (o1.relabel φ.at) rfl (by rw [g2]; rfl) rfl rfl rfl rfl rfl
    rw [← e] at l2
    exact l2
  · exact .inr ⟨rR.2 (by omega), rB.2 (by rw [g2]; show s.vm.cu.toInt < _; omega)⟩

#trjitt_verify_axioms phaseRun_run
#trjitt_verify_axioms glue_sound

end Trjitt.Ir.SlotSpec
