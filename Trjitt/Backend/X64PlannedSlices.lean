import Trjitt.Backend.X64PlannerCover
import Trjitt.Backend.MachPlanKinds
import Trjitt.Backend.X64ReplaySound

/-!
# The slices of a planned block

Their order and ranges (`chain_ranges`, `chain_order`, `chain_mem`, `planned_slices`), the window checks a block hands to the next one (`edges_spec`), what the shared
stepper replays (`replays_whole`), and what the emitter's scan of a slice sees (`scan_sees`).
-/

namespace Trjitt.Backend.X64PlannedSlices

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.Reach
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64Emit Trjitt.Backend.X64PlannerCover Trjitt.Backend.ColdOp
open Trjitt.Backend.MachPlanWindowProofs (branches)

/-! ## 1. Order and ranges -/

/-- The slices of a block, in the ranges the walk goes over. -/
theorem chain_ranges {ir : PackedIrProg} {endPc : UInt32} : ∀ {cur : Nat} {cu : UInt32} {l : List MachSlice}, SliceChain ir endPc.toNat endPc cur cu l →
    Strides ir cur endPc.toNat → ∀ sl ∈ l, cur ≤ sl.startPc.toNat ∧ sl.startPc.toNat < sl.endPc.toNat ∧ sl.endPc.toNat ≤ endPc.toNat ∧
      Strides ir cur sl.startPc.toNat ∧ Strides ir sl.startPc.toNat sl.endPc.toNat := by
  intro cur cu l h
  induction h with
  | nil => intro _ sl h; cases h
  | @cons cur j n cu sl rest hcur hj hrun hs he hcb hn hk hrest ih =>
    intro hstr
    have hj' := hrun.end_le hstr
    have hend : sl.endPc.toNat = j := by
      rw [he]
      by_cases hlt : j < endPc.toNat
      · exact sliceEnd_toNat_lt hlt
      · rw [sliceEnd_ge (by omega)]; omega
    have hstart : sl.startPc.toNat = cur := by rw [hs]; exact toNat_toUInt32_of_lt hcur
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨by omega, by omega, by omega, by rw [hstart]; exact .refl _, by rw [hstart, hend]; exact hrun.strides⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by rw [hend]; exact hrun.strides.tail hstr hj') x hx
      exact ⟨by omega, h2, h3, hrun.strides.trans (hend ▸ h4), h5⟩

/-- They follow one another. -/
theorem chain_order {ir : PackedIrProg} {endPc : UInt32} : ∀ {cur : Nat} {cu : UInt32} {l : List MachSlice}, SliceChain ir endPc.toNat endPc cur cu l →
    Strides ir cur endPc.toNat → l.Pairwise fun a b => a.endPc.toNat ≤ b.startPc.toNat := by
  intro cur cu l h
  induction h with
  | nil => exact fun _ => .nil
  | @cons cur j n cu sl rest hcur hj hrun hs he hcb hn hk hrest ih =>
    intro hstr
    have hj' := hrun.end_le hstr
    have hend : sl.endPc.toNat = j := by
      rw [he]
      by_cases hlt : j < endPc.toNat
      · exact sliceEnd_toNat_lt hlt
      · rw [sliceEnd_ge (by omega)]; omega
    have ht : Strides ir sl.endPc.toNat endPc.toNat := by rw [hend]; exact hrun.strides.tail hstr hj'
    exact List.pairwise_cons.mpr ⟨fun x hx => (chain_ranges hrest ht x hx).1, ih ht⟩

section Planned
variable {ir : PackedIrProg} {cfg : CfgSummary}

theorem planned_slices {i : Nat} (hi : i < (buildMachPlan ir cfg).blocks.size) :
    (((drvInp (buildMachPlan ir cfg)).block i).slices.toList = [] ∧ ∀ sl ∈ (buildMachPlan ir cfg).blocks[i]!.slices.toList, sl.kind = .plain) ∨
      ((drvInp (buildMachPlan ir cfg)).block i).slices.toList = (buildMachPlan ir cfg).blocks[i]!.slices.toList.map X64Stream.localSlice := by
  rw [ofPlan_block (buildMachPlan ir cfg) i hi]
  generalize (buildMachPlan ir cfg).blocks[i]! = b
  rcases compactSlices_cases b.startPc b.endPc (b.slices.map X64Stream.localSlice) with h | ⟨h, h1, h2, -⟩
  · refine .inr ?_
    show (X64Stream.compactSlices _ _ _).toList = _
    rw [h, Array.toList_map]
  · refine .inl ⟨?_, fun sl hs => ?_⟩
    · show (X64Stream.compactSlices _ _ _).toList = _
      rw [h]
    · have h1 : b.slices.toList.length = 1 := by simpa using h1
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp h1
      have ey : b.slices = #[y] := Array.toList_inj.mp (by rw [hy])
      rw [ey] at hs h2
      obtain rfl : sl = y := by simpa using hs
      have h2 : (X64Stream.localSlice sl).kind = .plain := by simpa using h2
      revert h2
      unfold X64Stream.localSlice
      cases sl.kind <;> first | exact fun _ => rfl | exact fun h => by cases h

theorem strides_first {p : PackedIrProg} {a b : Nat} (h : Strides p a b) (hlt : a < b) : a + (p.getSlot a).slotStride ≤ b := by
  cases h with
  | refl => omega
  | step h => exact h.le

theorem operands_pubkey {p : PackedIrProg} (wf : OperandWf p) {pc : Nat} (lt : pc < p.numSlots) {sp ct ca wa wb r2 r3 : UInt8} {a0 a1 : UInt32}
    (hop : p.getSlot pc = .macroOp .pubkeyEqBranch sp ct ca wa wb r2 r3 a0 a1) : wa.toNat < 2 ∧ wb.toNat < 2 := by
  have h := wf pc lt
  rw [hop] at h
  simp only [IrOpView.operandOk, macroOperandOk, winSlotOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem base_ok {p : PackedIrProg} (hw : PackedIrWf p) (wf : OperandWf p) {q : Nat} {ws : UInt8} {t b : Reg} {o : Int16} {d : UInt16}
    (h : p.getSlot q = .fastWinLoad ws .b8 t b o d) : rregOk b = true := by
  have := wf q (X64ColdMacro.slot_ne_lt hw (by rw [h]; simp))
  rw [h] at this
  simp only [IrOpView.operandOk, Bool.and_eq_true] at this
  exact this.2

/-- Every operation of a chain of slices is in one of them. -/
theorem chain_mem {endPc : UInt32} : ∀ {cur : Nat} {cu : UInt32} {l : List MachSlice}, SliceChain ir endPc.toNat endPc cur cu l →
    (∀ sl, l.getLast? = some sl → sl.endPc = endPc) → l ≠ [] → Strides ir cur endPc.toNat → ∀ q, Strides ir cur q → q < endPc.toNat →
    ∃ sl ∈ l, Strides ir sl.startPc.toNat q ∧ q < sl.endPc.toNat := by
  intro cur cu l h
  induction h with
  | nil => exact fun _ h => absurd rfl h
  | @cons cur j n cu sl rest hcur hj hrun hs he hcb hn hk hrest ih =>
    intro hlast _ hstr q hq hlt
    have hj' := hrun.end_le hstr
    have hend : sl.endPc.toNat = j := by
      rw [he]
      by_cases hlt : j < endPc.toNat
      · exact sliceEnd_toNat_lt hlt
      · rw [sliceEnd_ge (by omega)]; omega
    have hstart : sl.startPc.toNat = cur := by rw [hs]; exact toNat_toUInt32_of_lt hcur
    by_cases hc : q < sl.endPc.toNat
    · exact ⟨sl, List.mem_cons_self, by rw [hstart]; exact hq, hc⟩
    by_cases hr : rest = []
    · subst hr
      have := congrArg UInt32.toNat (hlast sl rfl)
      omega
    obtain ⟨x, h1, h2⟩ := ih (fun x hx => hlast x (by
        rw [List.getLast?_cons]; cases hr : rest.getLast? with
        | none => rw [hr] at hx; cases hx
        | some y => rw [hr] at hx; exact hx)) hr (by rw [hend]; exact hrun.strides.tail hstr hj') q
      (by rw [hend]; exact hrun.strides.tail hq (by omega)) hlt
    exact ⟨x, List.mem_cons_of_mem _ h1, h2⟩

end Planned

/-! ## 2. Checks handed on -/

theorem range_forIn {β : Type} (b : Nat) (init : β) (f : Nat → β → Id (ForInStep β)) :
    (forIn [:b] init f : Id β) = forIn (List.range' 0 b 1) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]

theorem forIn_steps {β : Type} (f : Nat → β → Id (ForInStep β)) (P : Nat → β → Prop) (n : Nat) :
    ∀ (k a : Nat) (b : β), a + k = n → (∀ a b, a < n → P a b → ∃ b', f a b = pure (.yield b') ∧ P (a + 1) b') → P a b → P n (forIn (List.range' a k 1) b f : Id β)
  | 0, a, b, e, _, hb => by rw [← e]; exact hb
  | k + 1, a, b, e, h, hb => by
    obtain ⟨b', e', hb'⟩ := h a b (by omega) hb
    rw [List.range'_succ, List.forIn_cons, e']
    exact forIn_steps f P n k (a + 1) b' (by omega) h hb'

/-- What the entries of the planner's table of edges say. -/
theorem edges_all (ir : PackedIrProg) (inp : X64Stream.Input) (i : Nat) :
    ((drvEdges ir inp)[i]!.reuseNext = true → i + 1 < inp.headers.size ∧
      WindowEdges.edge? ir (inp.block i) (inp.block (i + 1)) (drvEdges ir inp)[i + 1]!.kind = some (drvEdges ir inp)[i]!.kind) ∧
    ((drvEdges ir inp)[i]!.reuseNext = false → (drvEdges ir inp)[i]!.kind = .plain ∨ (drvEdges ir inp)[i]!.kind = WindowEdges.firstKind (inp.block i)) := by
  let n := inp.headers.size
  let P : Nat → Array WindowEdges.Entry × Option MachBlock → Prop := fun a b => b.1.size = n ∧ (∀ c, b.2 = some c → 0 < a ∧ c = inp.block (n - a)) ∧
    ∀ i, (i < n - a → b.1[i]!.reuseNext = false) ∧ (b.1[i]!.reuseNext = true → i + 1 < n ∧ WindowEdges.edge? ir (inp.block i) (inp.block (i + 1)) b.1[i + 1]!.kind = some b.1[i]!.kind) ∧
      (b.1[i]!.reuseNext = false → b.1[i]!.kind = .plain ∨ b.1[i]!.kind = WindowEdges.firstKind (inp.block i))
  have none0 : ∀ i : Nat, (Array.replicate n (⟨.plain, false⟩ : WindowEdges.Entry))[i]!.reuseNext = false ∧ (Array.replicate n (⟨.plain, false⟩ : WindowEdges.Entry))[i]!.kind = .plain := fun i => by
    by_cases hi : i < n
    · rw [getElem!_pos _ i (by simpa using hi), Array.getElem_replicate]; exact ⟨rfl, rfl⟩
    · rw [getElem!_neg _ i (by simpa using hi)]; exact ⟨rfl, rfl⟩
  suffices ∃ b : Array WindowEdges.Entry × Option MachBlock, P n b ∧ drvEdges ir inp = b.1 by
    obtain ⟨b, ⟨-, -, h⟩, e⟩ := this
    rw [e]; exact (h i).2
  show ∃ b : Array WindowEdges.Entry × Option MachBlock, P n b ∧ streamEdges ir inp.headers inp.block = b.1
  unfold streamEdges
  dsimp only [Id.run, bind, pure]
  rw [range_forIn]
  refine ⟨_, forIn_steps _ P n n 0 _ (Nat.zero_add _) (fun a b ha hb => ?_) ⟨Array.size_replicate .., (fun _ h => by cases h), fun i => ⟨fun _ => (none0 i).1, (fun h => by rw [(none0 i).1] at h; cases h), fun _ => .inl (none0 i).2⟩⟩, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hb
  split
  · refine ⟨_, rfl, by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact h1, fun c hc => ⟨Nat.succ_pos _, ?_⟩, fun i => ?_⟩
    · cases hc
      show inp.block (inp.headers.size - 1 - a) = inp.block (inp.headers.size - (a + 1))
      rw [show inp.headers.size - 1 - a = inp.headers.size - (a + 1) by omega]
    · have hk : inp.headers.size - 1 - a < b.1.size := by rw [h1]; show inp.headers.size - 1 - a < inp.headers.size; have : a < inp.headers.size := ha; omega
      have ha' : a < inp.headers.size := ha
      dsimp only
      by_cases e : inp.headers.size - 1 - a = i
      · subst e
        refine ⟨fun h => absurd h (by show ¬ inp.headers.size - 1 - a < inp.headers.size - (a + 1); omega), ?_⟩
        rw [getElem_bang_set_bang_self _ _ _ hk, getElem_bang_set_bang_ne _ _ _ _ (by omega)]
        dsimp only
        refine ⟨fun h => ?_, fun h => .inr (by rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h; rw [h]; rfl)⟩
        cases hc : b.2 with
        | none => rw [hc] at h; cases h
        | some c =>
          rw [hc] at h
          obtain ⟨h4, h5⟩ := h2 c hc
          have e1 : inp.headers.size - 1 - a + 1 = n - a := by show _ = inp.headers.size - a; omega
          obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.mp h
          rw [show (some c).bind _ = some k from hk']
          refine ⟨by show _ < inp.headers.size; omega, ?_⟩
          rw [e1, ← h5, ← e1]; exact hk'
      · rw [getElem_bang_set_bang_ne _ _ _ _ e]
        refine ⟨fun h => (h3 i).1 (by change i < inp.headers.size - (a + 1) at h; show i < inp.headers.size - a; omega), fun h => ?_, (h3 i).2.2⟩
        have hge : ¬ i < n - a := fun h' => by rw [(h3 i).1 h'] at h; cases h
        have hge : ¬ i < inp.headers.size - a := hge
        rw [getElem_bang_set_bang_ne _ _ _ _ (by omega)]
        exact (h3 i).2.1 h
  · exact ⟨_, rfl, h1, (fun _ h => nomatch h), fun i => ⟨fun h => (h3 i).1 (by change i < inp.headers.size - (a + 1) at h; show i < inp.headers.size - a; omega), (h3 i).2⟩⟩

/-- **A block hands its checks on only over an edge the planner found.** -/
theorem edges_spec (ir : PackedIrProg) (inp : X64Stream.Input) {i : Nat} (h : (drvEdges ir inp)[i]!.reuseNext = true) :
    i + 1 < inp.headers.size ∧ WindowEdges.Edge ir (inp.block i) (inp.block (i + 1)) (drvEdges ir inp)[i + 1]!.kind (drvEdges ir inp)[i]!.kind :=
  ((edges_all ir inp i).1 h).imp_right WindowEdges.edge_spec

/-! ## 3. Replays -/

/-- An operation the shared stepper takes, if it is no branch and no comparison: single instructions, or a macro at its first slot and single instructions behind. -/
theorem replaysAt_whole {p : PackedIrProg} (hw : PackedIrWf p) (wf : OperandWf p) {pc : Nat} (lt : pc < p.numSlots) (hb : branches (p.getSlot pc) = false)
    (op : X64ColdMacro.inTurn (p.getSlot pc) = true ∨ ∃ i t, X64ColdMacro.PairAt p pc i t) (h : X64ColdMacro.replaysAt p pc = true) :
    ∀ q, pc ≤ q → q < pc + (p.getSlot pc).slotStride → unitSlot (p.getSlot q) = true ∨ (q = pc ∧ ∃ toks, X64ColdMacro.MacroAt p pc toks) := by
  intro q h1 h2
  rcases op with op | ⟨i, t, j, hp, e1, e2⟩
  · unfold X64ColdMacro.replaysAt at h
    split at h
    · rename_i hs; rw [hs] at hb; cases hb
    · rename_i hs; rw [hs] at op; cases op
    · rename_i hs; rw [hs] at op; cases op
    · rename_i hs; rw [hs] at op; cases op
    · obtain ⟨toks, ht⟩ := Option.isSome_iff_exists.mp h
      by_cases hq : q = pc
      · exact .inr ⟨hq, toks, X64ColdMacro.macro_sound hw wf lt (Option.or_eq_some_iff.mpr (.inl ht))⟩
      · refine .inl (X64ColdMacro.insns_tail ?_ (by omega) h2)
        cases he : (X64ColdMacro.macroInsns p pc).isEmpty with
        | false => rfl
        | true => unfold X64ColdMacro.fixedToks at ht; rw [he] at ht; cases ht
    · rename_i hs
      by_cases hq : q = pc
      · rw [hq, hs]; exact .inl rfl
      · rw [hs] at h2
        obtain rfl : q = pc + 1 := by simp only [IrOpView.slotStride] at h2; omega
        exact .inl h
    · rename_i n1 n2 n3 n4 n5 n6
      have hu : unitSlot (p.getSlot pc) = true ∧ (p.getSlot pc).slotStride = 1 := by
        cases hs : p.getSlot pc <;> first | exact ⟨rfl, rfl⟩ | (exfalso; grind)
      obtain rfl : q = pc := by omega
      exact .inl hu.1
  · obtain ⟨two, unit⟩ : (p.getSlot pc).slotStride = 2 ∧ unitSlot (p.getSlot (pc + 1)) = true := by
      rcases hp with hp | hp
      · unfold X64ColdMacro.pairInsns at hp
        split at hp
        case h_2 => cases hp
        rename_i a
        split at hp
        case h_2 => cases hp
        rename_i b
        exact ⟨by rw [a]; rfl, by rw [b]; rfl⟩
      · unfold X64ColdMacro.storePairInsns at hp
        split at hp
        case h_2 => cases hp
        rename_i a
        split at hp
        case h_2 => cases hp
        rename_i b
        exact ⟨by rw [a]; rfl, by rw [b]; rfl⟩
    by_cases hq : q = pc
    · have ht : (X64ColdMacro.macroToks p pc).isSome = true := by
        have : (X64ColdMacro.pairToks p pc).isSome = true ∨ (X64ColdMacro.storePairToks p pc).isSome = true := by
          rcases hp with hp | hp
          · left; unfold X64ColdMacro.pairToks; rw [hp]; simp [List.mapM_cons, e1, e2]
          · right; unfold X64ColdMacro.storePairToks; rw [hp]; simp [List.mapM_cons, e1, e2]
        unfold X64ColdMacro.macroToks
        rcases this with h | h <;> simp [h]
      obtain ⟨toks, ht⟩ := Option.isSome_iff_exists.mp ht
      exact .inr ⟨hq, toks, X64ColdMacro.macro_sound hw wf lt ht⟩
    · obtain rfl : q = pc + 1 := by omega
      exact .inl unit

theorem replaysFrom_whole {p : PackedIrProg} (hw : PackedIrWf p) (wf : OperandWf p) {e : Nat} (he : e ≤ p.numSlots) : ∀ (n pc : Nat), Strides p pc e →
    (∀ q, Strides p pc q → q < e → branches (p.getSlot q) = false ∧ (X64ColdMacro.inTurn (p.getSlot q) = true ∨ ∃ i t, X64ColdMacro.PairAt p q i t)) →
    X64ColdMacro.replaysFrom p e n pc = true → ∀ q, pc ≤ q → q < e → X64ColdMacro.MacroIn p e q
  | 0, _, _, _, h => by cases h
  | n + 1, pc, st, ops, h => fun q h1 h2 => by
    rw [X64ColdMacro.replaysFrom, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨ha, hb⟩
    · omega
    have hle := strides_first st (by omega)
    by_cases hq : q < pc + (p.getSlot pc).slotStride
    · obtain ⟨o1, o2⟩ := ops pc (.refl _) (by omega)
      rcases replaysAt_whole hw wf (by omega) o1 o2 ha q h1 hq with h | ⟨rfl, toks, h⟩
      · exact .inl h
      · exact .inr ⟨toks, h, by rw [← h.stride]; exact hle⟩
    · cases st with
      | refl => omega
      | step st => exact replaysFrom_whole hw wf he n _ st (fun q hs hl => ops q (.step hs) hl) hb q (by omega) h2

/-- **The slots of a slice the shared stepper replays** are single instructions, or macros that end in it. -/
theorem replays_whole {p : PackedIrProg} (hw : PackedIrWf p) (wf : OperandWf p) {s e : Nat} (he : e ≤ p.numSlots) (st : Strides p s e)
    (ops : ∀ q, Strides p s q → q < e → branches (p.getSlot q) = false ∧ (X64ColdMacro.inTurn (p.getSlot q) = true ∨ ∃ i t, X64ColdMacro.PairAt p q i t))
    (h : X64ColdMacro.replays p s e = true) : ∀ q, s ≤ q → q < e → X64ColdMacro.MacroIn p e q := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact fun q h1 h2 => .inl (X64ColdMacro.unitSlots_sound _ _ h q h1 (by omega))
  · exact replaysFrom_whole hw wf he _ _ st ops h

/-! ## 4. The emitter's scan -/

theorem scan_go (ir : PackedIrProg) (e : Nat) : ∀ (fuel pc : Nat) (c0 c1 : Bool), e - pc < fuel →
    (∀ q, Strides ir pc q → q < e → (ir.getSlot q).slotStride = (ir.getSlot q).slotSpan) →
    ((c0 = true → (sliceClobbersWinRegs.go ir e pc fuel c0 c1).1 = true) ∧ (c1 = true → (sliceClobbersWinRegs.go ir e pc fuel c0 c1).2 = true)) ∧
    (∀ q, Strides ir pc q → q < e → ((opClobbersWinRegs (ir.getSlot q)).1 = true → (sliceClobbersWinRegs.go ir e pc fuel c0 c1).1 = true) ∧
      ((opClobbersWinRegs (ir.getSlot q)).2 = true → (sliceClobbersWinRegs.go ir e pc fuel c0 c1).2 = true)) ∧
    (c0 = false → c1 = false → (∀ q, Strides ir pc q → q < e → opClobbersWinRegs (ir.getSlot q) = (false, false)) → sliceClobbersWinRegs.go ir e pc fuel c0 c1 = (false, false))
  | 0, _, _, _, h, _ => by omega
  | fuel + 1, pc, c0, c1, h, hs => by
    unfold sliceClobbersWinRegs.go
    by_cases hlt : e ≤ pc
    · rw [ite_eq_left hlt]
      exact ⟨⟨id, id⟩, fun q h1 h2 => by have := h1.le; omega, fun h1 h2 _ => by rw [h1, h2]⟩
    · rw [ite_eq_right hlt]
      have e1 : opSlotAdvance (ir.getSlot pc) = (ir.getSlot pc).slotStride := by
        rw [X64SliceSim.opSlotAdvance_eq_slotSpan, hs pc (.refl _) (by omega)]
      have hp := (ir.getSlot pc).slotStride_pos
      dsimp only
      rw [e1]
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := scan_go ir e fuel (pc + (ir.getSlot pc).slotStride) (c0 || (opClobbersWinRegs (ir.getSlot pc)).1) (c1 || (opClobbersWinRegs (ir.getSlot pc)).2) (by omega)
        (fun q h1 h2 => hs q (.step h1) h2)
      refine ⟨⟨fun h => a1 (by rw [h]; rfl), fun h => a2 (by rw [h]; rfl)⟩, fun q h1 h2 => ?_, fun h1 h2 h3 => ?_⟩
      · cases h1 with
        | refl => exact ⟨fun h => a1 (by rw [h, Bool.or_true]), fun h => a2 (by rw [h, Bool.or_true])⟩
        | step h1 => exact a3 q h1 h2
      · have h0 := h3 pc (.refl _) (by omega)
        exact a4 (by rw [h0, h1]; rfl) (by rw [h0, h2]; rfl) fun q h4 h5 => h3 q (.step h4) h5

/-- **The scan sees every operation that uses a window register as scratch.** -/
theorem scan_sees {ir : PackedIrProg} {s e : Nat} (hs : ∀ q, Strides ir s q → q < e → (ir.getSlot q).slotStride = (ir.getSlot q).slotSpan) {q : Nat} (h1 : Strides ir s q) (h2 : q < e) :
    ((opClobbersWinRegs (ir.getSlot q)).1 = true → (sliceClobbersWinRegs ir s e).1 = true) ∧ ((opClobbersWinRegs (ir.getSlot q)).2 = true → (sliceClobbersWinRegs ir s e).2 = true) :=
  (scan_go ir e _ s false false (Nat.lt_succ_self _) hs).2.1 q h1 h2

/-- It sees nothing else. -/
theorem scan_none {ir : PackedIrProg} {s e : Nat} (hs : ∀ q, Strides ir s q → q < e → (ir.getSlot q).slotStride = (ir.getSlot q).slotSpan)
    (h : ∀ q, Strides ir s q → q < e → opClobbersWinRegs (ir.getSlot q) = (false, false)) : sliceClobbersWinRegs ir s e = (false, false) :=
  (scan_go ir e _ s false false (Nat.lt_succ_self _) hs).2.2 rfl rfl h

#trjitt_verify_axioms edges_spec
#trjitt_verify_axioms replays_whole
#trjitt_verify_axioms scan_sees

end Trjitt.Backend.X64PlannedSlices
