import Trjitt.Backend.MachPlanWindowProofs

/-!
# Every window access of a plan lies inside a guard of its slice

`buildMachPlan_covered`: the slices of every block of a plan are `Covered`, and one that starts at a key
comparison is the slice made for it. `cover_load`,
`cover_storeReg` and `cover_storeImm` say what that means for one access operation, in the form the
machine-level slot theorems take: `minOff + delta = off`, `delta + width ≤ span`, a writable guard for a
store. `cover_loadPair` and `cover_storePair` are the paired accesses, `pubkey_guards` the comparison
slice.
-/

namespace Trjitt.Backend.MachPlanWindowProofs

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.MachPlanSliceProofs

/-! ## 1. The slices of a block -/

section Outer

variable {ir : PackedIrProg} {endPc : UInt32}

theorem start_inv {cur : Nat} (hcur : cur < endPc.toNat) (g : Access) (hx : ∀ x, winInfo ir cur = some x → x = g)
    (hd : hasReg (defMask (rawLoAt ir cur)) g.base = false) (z : Access) :
    Inv ir cur.toUInt32.toNat (cur + rawStrideOf (rawLoAt ir cur)) (guards g false z)
      (defMask (rawLoAt ir cur)) := by
  rw [toNat_toUInt32_of_lt hcur]
  have h0 : Inv ir cur cur [g] 0 :=
    ⟨.refl _, fun i x hi hlt _ => absurd hi.le (by omega), fun _ _ i hi hlt => absurd hi.le (by omega),
      fun _ i hi hlt => absurd hi.le (by omega)⟩
  have := h0.step (gs' := [g]) (fun g hg => ⟨g, hg, In.refl g⟩)
    (fun x h => ⟨g, List.mem_singleton_self _, by rw [hx x h]; exact In.refl _⟩)
    (fun g' hg' => .inl ⟨g', hg', rfl⟩)
    (fun g' hg' => by rw [List.mem_singleton.mp hg']; exact hd)
  rw [show (0 : UInt16) ||| defMask (rawLoAt ir cur) = defMask (rawLoAt ir cur) by
    apply UInt16.toBitVec_inj.mp; simp] at this
  exact this

theorem start_cov {cur : Nat} (hcur : cur < endPc.toNat) (g : Access) (hx : ∀ x, winInfo ir cur = some x → x = g)
    (z : Access) :
    Cover ir cur.toUInt32.toNat (cur + rawStrideOf (rawLoAt ir cur)) (guards g false z) := by
  rw [toNat_toUInt32_of_lt hcur]
  intro i x hi hlt hxi
  rcases boundary (.refl cur) hi hlt with h | rfl
  · exact absurd hi.le (by omega)
  · exact ⟨g, g0_mem .., by rw [hx x hxi]; exact In.refl _, fun k hk hlt => absurd hk.le (by omega)⟩

/-- What the planner promises of a slice: its accesses are covered, and if it starts at a key comparison
    it is the two-window slice made for it. -/
def SliceOk (ir : PackedIrProg) (s : MachSlice) : Prop :=
  Covered ir s ∧
  ((∀ id, pubkeySliceRaw? ir s.startPc.toNat id (rawLoAt ir s.startPc.toNat) = none) ∨
    ∃ id, pubkeySliceRaw? ir s.startPc.toNat id (rawLoAt ir s.startPc.toNat) = some s.kind)

/-- Every slice of `sls` is as promised. -/
def AllCov (ir : PackedIrProg) (sls : Array MachSlice) : Prop := ∀ s ∈ sls.toList, SliceOk ir s

/-- `out` is `sls` and one slice as promised. -/
def OutOk (ir : PackedIrProg) (sls out : Array MachSlice) : Prop := ∃ s, out = sls.push s ∧ SliceOk ir s

theorem pubkeyRaw_none {cur : Nat} {id : UInt32} {lo : UInt64} (h : pubkeySliceRaw? ir cur id lo = none)
    (id' : UInt32) : pubkeySliceRaw? ir cur id' lo = none := by
  unfold pubkeySliceRaw? at h ⊢
  split at h
  · rename_i hc
    rw [ite_eq_left hc]
    dsimp only at h ⊢
    split at h
    · cases h
    · rename_i hc'
      rw [ite_eq_right hc']
  · rename_i hc
    rw [ite_eq_right hc]

theorem outOk_guarded {cur jCur : Nat} {id cuB cuS : UInt32} {sls out : Array MachSlice}
    (hcur : cur < endPc.toNat) (hn : pubkeySliceRaw? ir cur id (rawLoAt ir cur) = none)
    (hc : OutCov ir sls out)
    (hg : GuardedOut ir endPc.toNat endPc cur.toUInt32 cuB sls jCur cuS out) : OutOk ir sls out := by
  obtain ⟨s, rfl, hs⟩ := hc
  obtain ⟨j, n, k, he, -⟩ := hg
  have hs' := (Array.push_eq_push.mp he).1
  refine ⟨s, rfl, hs, .inl fun id' => ?_⟩
  rw [hs', toNat_toUInt32_of_lt hcur]
  exact pubkeyRaw_none hn id'

theorem AllCov.push {sls out : Array MachSlice} (h : AllCov ir sls) (ho : OutOk ir sls out) :
    AllCov ir out := by
  obtain ⟨s, rfl, hs⟩ := ho
  intro x hx
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact h x hx
  · exact hs

theorem kind_pubkey {k : MacroKind} (h : (k == .pubkeyEqBranch) = true) : k = .pubkeyEqBranch := by
  cases k <;> first | rfl | (revert h; decide)

/-- The comparison slice holds one operation, which is no single or paired access. -/
theorem pubkey_cov {cur : Nat} {id stop cuB cuS : UInt32} {kind : SliceKind} {sls : Array MachSlice}
    (hcur : cur < endPc.toNat) (hs : stop.toNat ≤ cur + rawStrideOf (rawLoAt ir cur))
    (h : pubkeySliceRaw? ir cur id (rawLoAt ir cur) = some kind) :
    OutOk ir sls (sls.push ⟨cur.toUInt32, stop, cuB, cuS, kind⟩) := by
  have h0 := h
  have hnone : winInfo ir cur = none ∧ ∃ a b, kind = .guarded2 a b := by
    unfold pubkeySliceRaw? at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨ht, hk⟩ := hc
      refine ⟨?_, ?_⟩
      · obtain ⟨-, -, -, -, h1, h2, h3⟩ := tag_ge_29 ht
        unfold winInfo fastWinInfoRawCPS
        simp only [h1, h2, h3, ht, kind_pubkey hk, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      · dsimp only at h
        split at h
        · exact ⟨_, _, (Option.some.inj h).symm⟩
        · cases h
    · cases h
  obtain ⟨hw, a, b, rfl⟩ := hnone
  refine ⟨_, rfl, ?_, .inr ⟨id, by rw [toNat_toUInt32_of_lt hcur]; exact h0⟩⟩
  show Cover ir cur.toUInt32.toNat stop.toNat _
  rw [toNat_toUInt32_of_lt hcur]
  intro i x hi hlt hxi
  rcases boundary (.refl cur) hi (Nat.lt_of_lt_of_le hlt hs) with h | rfl
  · exact absurd hi.le (by omega)
  · rw [hw] at hxi; cases hxi

theorem outer_cov (ir : PackedIrProg) (endPc : UInt32) :
    ∀ (rem cur : Nat) (cu : UInt32) (sls : Array MachSlice) (d : UInt32), AllCov ir sls →
      AllCov ir (buildSlicesOuterLoop ir endPc.toNat endPc rem cur cu sls d).1
  | 0, _, _, _, _, h => h
  | rem + 1, cur, cu, sls, d, h => by
    unfold buildSlicesOuterLoop
    split
    rotate_left
    · exact h
    rename_i hcur
    dsimp only
    split
    · rename_i kind hpk
      refine outer_cov ir endPc rem _ _ _ _ (h.push (pubkey_cov hcur ?_ hpk))
      split
      · next hlt => rw [toNat_toUInt32_of_lt hlt]; exact Nat.le_refl _
      · next hge => omega
    rename_i hpn
    split
    · rename_i htag
      obtain ⟨hnone, hzero⟩ := winInfo_24 htag
      refine outer_cov ir endPc rem _ _ _ _ (h.push (outOk_guarded hcur hpn ?_ (by
        split
        · exact guardedOut_finish ..
        · exact buildGuardedSliceLoop_spec ..)))
      split
      · exact finish_cov (g1 := ⟨0, false, 0, 0, 0⟩) (hasG1 := false) (start_cov hcur ⟨_, _, _, _, _⟩
          (fun x hx => by rw [hnone] at hx; cases hx) _)
      · rename_i hd
        exact loop_cov ir endPc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (start_inv hcur ⟨_, _, _, _, _⟩ (fun x hx => by rw [hnone] at hx; cases hx)
            (Bool.not_eq_true _ ▸ hd) _)
    · rw [cps_eq]
      cases hw : winInfo ir cur with
      | some x =>
        dsimp only
        have only : ∀ y, winInfo ir cur = some y → y = x :=
          fun y hy => by rw [hw] at hy; exact (Option.some.inj hy).symm
        refine outer_cov ir endPc rem _ _ _ _ (h.push (outOk_guarded hcur hpn ?_ (by
          split
          · exact guardedOut_finish ..
          · exact buildGuardedSliceLoop_spec ..)))
        split
        · exact finish_cov (g0 := x) (g1 := ⟨0, false, 0, 0, 0⟩) (hasG1 := false) (start_cov hcur x only _)
        · rename_i hd
          exact loop_cov ir endPc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (start_inv hcur x only (Bool.not_eq_true _ ▸ hd) _)
      | none =>
        dsimp only
        exact outer_cov ir endPc rem _ _ _ _ (h.push ⟨_, rfl, trivial, .inl fun id' => by
          rw [show (_ : MachSlice).startPc.toNat = cur from toNat_toUInt32_of_lt hcur]
          exact pubkeyRaw_none hpn id'⟩)

end Outer

/-- **Every slice of every block of a plan is as promised**, over the program the plan was made from. -/
theorem buildMachPlan_covered (ir : PackedIrProg) (cfg : CfgSummary) :
    ∀ b ∈ (buildMachPlan ir cfg).blocks.toList, ∀ s ∈ b.slices.toList,
      SliceOk (Reach.directView ir) s := by
  rw [buildMachPlan_blocks]
  refine buildMachBlocksLoop_forall _ _ _ (fun b => ∀ s ∈ b.slices.toList, SliceOk _ s) ?_ _ _ _ _ _ _
    (fun b hb => by simp at hb)
  intro i bid s e oocs faults d _
  exact outer_cov _ e _ _ _ _ _ (fun s hs => by simp at hs)

/-! ## 2. What it says of one operation -/

section Ops

variable {ir : PackedIrProg} {j sl e : Nat} {gs : List Access}

/-- The planner's register mask is the operation's own, but for a fused compare, which ends a slice. -/
theorem defMask_slot (h : (IrOpView.byte0 (rawLoAt ir j) == 28) = false) :
    defMask (rawLoAt ir j) = (ir.getSlot j).defRegMask := by
  show (planner_const% rawDefMaskOf) _ = (IrOpView.decodeSlot (ir.getSlotRaw j).1 _).defRegMask
  rw [← rawLoAt_eq]
  generalize rawLoAt ir j = lo at h ⊢
  generalize (ir.getSlotRaw j).2 = hi
  delta_planner rawDefMaskOf
  rcases tag_cases (IrOpView.byte0 lo) with
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    rw [decodeSlot_macro _ _ h']
    have hle := UInt8.le_iff_toNat_le.mp h'
    have h7 : decide (IrOpView.byte0 lo ≤ 7) = false := decide_eq_false fun h => by
      have := UInt8.le_iff_toNat_le.mp h
      have e1 : (29 : UInt8).toNat = 29 := rfl
      have e2 : (7 : UInt8).toNat = 7 := rfl
      omega
    have h17 : decide (IrOpView.byte0 lo ≤ 17) = false := decide_eq_false fun h => by
      have := UInt8.le_iff_toNat_le.mp h
      have e1 : (29 : UInt8).toNat = 29 := rfl
      have e2 : (17 : UInt8).toNat = 17 := rfl
      omega
    have hn : ∀ t : UInt8, t.toNat < 29 → (IrOpView.byte0 lo == t) = false := fun t ht =>
      beq_eq_false_iff_ne.mpr fun h => by
        rw [h] at hle
        have e1 : (29 : UInt8).toNat = 29 := rfl
        omega
    simp only [h7, h17, hn 21 (by decide), hn 25 (by decide), hn 20 (by decide), h', Bool.and_false,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    generalize MacroKind.ofU8 (IrOpView.byte1 lo) = k
    cases k <;> rfl
  all_goals
    unfold IrOpView.decodeSlot
    simp only [h'] at h ⊢
    first | rfl | (cases h)

theorem winInfo_load {ws : UInt8} {w : MemWidth} {dst base : Reg} {off : Int16} {d : UInt16}
    (h : ir.getSlot j = .fastWinLoad ws w dst base off d) (extend : Bool := true) :
    winInfo ir j extend = some ⟨ws, false, base, Int32.ofInt (off.toInt - d.toNat),
      if extend then readProbeSpan ir.slots j dst base (Int32.ofInt (off.toInt - d.toNat))
        (d.toNat + w.bytes.toNat).toUInt32 else (d.toNat + w.bytes.toNat).toUInt32⟩ := by
  change IrOpView.decodeSlot (ir.getSlotRaw j).1 _ = _ at h
  rw [← rawLoAt_eq] at h
  unfold winInfo
  generalize rawLoAt ir j = lo at h ⊢
  rcases tag_cases (IrOpView.byte0 lo) with
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    rw [decodeSlot_macro _ _ h'] at h; cases h
  all_goals
    unfold IrOpView.decodeSlot at h
    simp only [h'] at h
    first
    | (cases h; done)
    | (cases h; unfold fastWinInfoRawCPS; simp only [h']; rfl)

/-- The unextended descriptor still records exactly the load's high endpoint. -/
theorem winInfo_load_exact {ws : UInt8} {w : MemWidth} {dst base : Reg} {off : Int16} {d : UInt16}
    (h : ir.getSlot j = .fastWinLoad ws w dst base off d) :
    winInfo ir j false = some ⟨ws, false, base, Int32.ofInt (off.toInt - d.toNat),
      (d.toNat + w.bytes.toNat).toUInt32⟩ :=
  winInfo_load h false

#trjitt_verify_axioms winInfo_load_exact

theorem winInfo_storeReg {ws : UInt8} {w : MemWidth} {src base : Reg} {off : Int16} {d : UInt16}
    (h : ir.getSlot j = .fastWinStoreReg ws w base src off d) :
    winInfo ir j = some ⟨ws, true, base, Int32.ofInt (off.toInt - d.toNat),
      (d.toNat + w.bytes.toNat).toUInt32⟩ := by
  change IrOpView.decodeSlot (ir.getSlotRaw j).1 _ = _ at h
  rw [← rawLoAt_eq] at h
  unfold winInfo
  generalize rawLoAt ir j = lo at h ⊢
  rcases tag_cases (IrOpView.byte0 lo) with
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    rw [decodeSlot_macro _ _ h'] at h; cases h
  all_goals
    unfold IrOpView.decodeSlot at h
    simp only [h'] at h
    first
    | (cases h; done)
    | (cases h; unfold fastWinInfoRawCPS; simp only [h']; rfl)

theorem winInfo_storeImm {ws : UInt8} {w : MemWidth} {base : Reg} {off : Int16} {d : UInt16}
    {imm : Int32}
    (h : ir.getSlot j = .fastWinStoreImm ws w base off d imm) :
    winInfo ir j = some ⟨ws, true, base, Int32.ofInt (off.toInt - d.toNat),
      (d.toNat + w.bytes.toNat).toUInt32⟩ := by
  change IrOpView.decodeSlot (ir.getSlotRaw j).1 _ = _ at h
  rw [← rawLoAt_eq] at h
  unfold winInfo
  generalize rawLoAt ir j = lo at h ⊢
  rcases tag_cases (IrOpView.byte0 lo) with
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    rw [decodeSlot_macro _ _ h'] at h; cases h
  all_goals
    unfold IrOpView.decodeSlot at h
    simp only [h'] at h
    first
    | (cases h; done)
    | (cases h; unfold fastWinInfoRawCPS; simp only [h']; rfl)

/-- The guard an access lies in, with its arithmetic done. -/
structure Guard (ir : PackedIrProg) (sl j : Nat) (gs : List Access) (ws : UInt8) (base : Reg) (off : Int)
    (delta bytes : Nat) (wr : Bool) (g : Access) : Prop where
  mem   : g ∈ gs
  slot  : g.ws = ws
  reg   : g.base = base
  at_   : g.min.toInt + (delta : Int) = off
  fits  : delta + bytes ≤ g.span.toNat
  perm  : wr = true → g.wr = true
  free  : ∀ i, Strides ir sl i → i < j → hasReg (defMask (rawLoAt ir i)) base = false

theorem Cover.guardWithin (h : Cover ir sl e gs) (hj : Strides ir sl j) (hlt : j < e) {ws : UInt8} {base : Reg}
    {wr : Bool} {off : Int} {delta bytes : Nat} (hd : delta < 65536) (hb : bytes ≤ 32)
    (ho : -32776 ≤ off ∧ off < 32768)
    {span : UInt32} (hle : (delta + bytes).toUInt32 ≤ span)
    (hx : winInfo ir j = some ⟨ws, wr, base, Int32.ofInt (off - delta), span⟩) :
    ∃ g, Guard ir sl j gs ws base off delta bytes wr g := by
  obtain ⟨g, hm, hin, hf⟩ := h j _ hj hlt hx
  refine ⟨g, hm, hin.ws.symm, hin.base.symm, ?_, ?_, hin.wr, ?_⟩
  · rw [← hin.min]
    show (Int32.ofInt (off - delta)).toInt + _ = _
    rw [Int32.toInt_ofInt_of_le (by omega) (by omega)]
    omega
  · have h1 := UInt32.le_iff_toNat_le.mp (UInt32.le_trans hle hin.span)
    have h2 : ((delta + bytes).toUInt32).toNat = delta + bytes := by
      change (delta + bytes) % 4294967296 = _
      exact Nat.mod_eq_of_lt (by omega)
    exact Nat.le_trans (Nat.le_of_eq h2.symm) h1
  · have hbe : g.base = base := hin.base.symm
    rw [← hbe]; exact hf

theorem Cover.guard (h : Cover ir sl e gs) (hj : Strides ir sl j) (hlt : j < e) {ws : UInt8} {base : Reg}
    {wr : Bool} {off : Int} {delta bytes : Nat} (hd : delta < 65536) (hb : bytes ≤ 32)
    (ho : -32776 ≤ off ∧ off < 32768)
    (hx : winInfo ir j = some ⟨ws, wr, base, Int32.ofInt (off - delta), (delta + bytes).toUInt32⟩) :
    ∃ g, Guard ir sl j gs ws base off delta bytes wr g :=
  h.guardWithin hj hlt hd hb ho (UInt32.le_refl _) hx

theorem off_range (o : Int16) : -32776 ≤ o.toInt ∧ o.toInt < 32768 := by
  have h1 := o.le_toInt
  have h2 := o.toInt_lt
  omega

theorem width_le (w : MemWidth) : w.bytes.toNat ≤ 32 := by cases w <;> decide

/-- **A window load of a slice** lies inside a guard: the hypotheses of `sim_fastWinLoad`. -/
theorem cover_load (h : Cover ir sl e gs) (hj : Strides ir sl j) (hlt : j < e) {ws : UInt8}
    {w : MemWidth} {dst base : Reg} {off : Int16} {d : UInt16}
    (hop : ir.getSlot j = .fastWinLoad ws w dst base off d) :
    ∃ g, Guard ir sl j gs ws base off.toInt d.toNat w.bytes.toNat false g :=
  h.guardWithin hj hlt d.toNat_lt (width_le w) (off_range off)
    (readProbeSpan_bounds ir.slots j dst base (Int32.ofInt (off.toInt - d.toNat)) _).1 (winInfo_load hop)

theorem cover_storeReg (h : Cover ir sl e gs) (hj : Strides ir sl j) (hlt : j < e) {ws : UInt8}
    {w : MemWidth} {src base : Reg} {off : Int16} {d : UInt16}
    (hop : ir.getSlot j = .fastWinStoreReg ws w base src off d) :
    ∃ g, Guard ir sl j gs ws base off.toInt d.toNat w.bytes.toNat true g :=
  h.guard hj hlt d.toNat_lt (width_le w) (off_range off) (winInfo_storeReg hop)

theorem cover_storeImm (h : Cover ir sl e gs) (hj : Strides ir sl j) (hlt : j < e) {ws : UInt8}
    {w : MemWidth} {base : Reg} {off : Int16} {d : UInt16} {imm : Int32}
    (hop : ir.getSlot j = .fastWinStoreImm ws w base off d imm) :
    ∃ g, Guard ir sl j gs ws base off.toInt d.toNat w.bytes.toNat true g :=
  h.guard hj hlt d.toNat_lt (width_le w) (off_range off) (winInfo_storeImm hop)

/-- The fields of a window load as the planner reads them. -/
theorem load_raw {ws : UInt8} {w : MemWidth} {dst base : Reg} {off : Int16} {d : UInt16}
    (h : ir.getSlot j = .fastWinLoad ws w dst base off d) :
    IrOpView.byte0 (rawLoAt ir j) = 25 ∧ memWidthOfU8 (IrOpView.byte1 (rawLoAt ir j) >>> 1) = w ∧
      IrOpView.byte3 (rawLoAt ir j) = base ∧ Int16.ofUInt16 (IrOpView.half2 (rawLoAt ir j)) = off := by
  change IrOpView.decodeSlot (ir.getSlotRaw j).1 _ = _ at h
  rw [← rawLoAt_eq] at h
  generalize rawLoAt ir j = lo at h ⊢
  rcases tag_cases (IrOpView.byte0 lo) with
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    rw [decodeSlot_macro _ _ h'] at h; cases h
  all_goals
    unfold IrOpView.decodeSlot at h
    simp only [h'] at h
    first
    | (cases h; done)
    | (cases h; exact ⟨h', rfl, rfl, rfl⟩)

theorem storeReg_raw {ws : UInt8} {w : MemWidth} {src base : Reg} {off : Int16} {d : UInt16}
    (h : ir.getSlot j = .fastWinStoreReg ws w base src off d) :
    IrOpView.byte0 (rawLoAt ir j) = 26 ∧ memWidthOfU8 (IrOpView.byte1 (rawLoAt ir j) >>> 1) = w ∧
      IrOpView.byte2 (rawLoAt ir j) = base ∧ Int16.ofUInt16 (IrOpView.half2 (rawLoAt ir j)) = off := by
  change IrOpView.decodeSlot (ir.getSlotRaw j).1 _ = _ at h
  rw [← rawLoAt_eq] at h
  generalize rawLoAt ir j = lo at h ⊢
  rcases tag_cases (IrOpView.byte0 lo) with
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    rw [decodeSlot_macro _ _ h'] at h; cases h
  all_goals
    unfold IrOpView.decodeSlot at h
    simp only [h'] at h
    first
    | (cases h; done)
    | (cases h; exact ⟨h', rfl, rfl, rfl⟩)

/-- The high word of a slot as the planner reads it. -/
abbrev hiAt : PackedIrProg → Nat → UInt64 := planner_const% rawHiAt

theorem hiAt_eq (ir : PackedIrProg) (pc : Nat) : hiAt ir pc = (ir.getSlotRaw pc).2 := by
  rw [PackedIrProg.getSlotRaw_eq_fast]
  show (planner_const% rawHiAt) ir pc = _
  delta_planner rawHiAt
  unfold PackedIrProg.getSlotRawFast
  dsimp only
  split <;> rfl

/-- The fields of a macro as the planner reads them. -/
theorem macro_raw {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}
    (h : ir.getSlot j = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1) :
    29 ≤ IrOpView.byte0 (rawLoAt ir j) ∧ MacroKind.ofU8 (IrOpView.byte1 (rawLoAt ir j)) = k ∧
      (IrOpView.half2 (rawLoAt ir j)).toUInt8 = r0 ∧ (IrOpView.half2 (rawLoAt ir j) >>> 8).toUInt8 = r1 ∧
      IrOpView.word0 (hiAt ir j) = a0 := by
  rw [hiAt_eq]
  change IrOpView.decodeSlot (ir.getSlotRaw j).1 _ = _ at h
  rw [← rawLoAt_eq] at h
  generalize rawLoAt ir j = lo at h ⊢
  rcases tag_cases (IrOpView.byte0 lo) with
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    rw [decodeSlot_macro _ _ h'] at h; cases h
    exact ⟨h', rfl, rfl, rfl, rfl⟩
  all_goals
    unfold IrOpView.decodeSlot at h
    simp only [h'] at h
    cases h

theorem winInfo_loadPair {sp ct ca ws r1 r2 r3 ws' t : UInt8} {a0 a1 : UInt32} {base : Reg}
    {off2 : Int16} {d2 : UInt16}
    (h : ir.getSlot j = .macroOp .winLoadPair64 sp ct ca ws r1 r2 r3 a0 a1)
    (h1 : ir.getSlot (j + 1) = .fastWinLoad ws' .b8 t base off2 d2) :
    winInfo ir j = some ⟨ws, false, base, Int32.ofInt (off2.toInt - 8 - a0.toUInt16.toNat),
      (a0.toUInt16.toNat + 16).toUInt32⟩ := by
  obtain ⟨ht, hk, hr, -, ha⟩ := macro_raw h
  obtain ⟨u1, u2, u3, u4⟩ := load_raw h1
  obtain ⟨-, -, -, -, n1, n2, n3⟩ := tag_ge_29 ht
  unfold winInfo fastWinInfoRawCPS
  simp only [n1, n2, n3, ht, hk, u1, u2, u3, u4, hr, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true, Bool.true_and, spanGuard]
  rw [ite_eq_left (by decide)]
  change some (Access.mk ws false base (Int32.ofInt (off2.toInt - 8 -
    ((IrOpView.word0 (hiAt ir j)).toUInt16.toNat : Int)))
      (((IrOpView.word0 (hiAt ir j)).toUInt16.toNat + 16).toUInt32)) = _
  rw [ha]

theorem winInfo_storePair {sp ct ca ws r1 r2 r3 ws' t : UInt8} {a0 a1 : UInt32} {base : Reg}
    {off2 : Int16} {d2 : UInt16}
    (h : ir.getSlot j = .macroOp .winStorePair64 sp ct ca ws r1 r2 r3 a0 a1)
    (h1 : ir.getSlot (j + 1) = .fastWinStoreReg ws' .b8 base t off2 d2) :
    winInfo ir j = some ⟨ws, true, base, Int32.ofInt (off2.toInt - 8 - a0.toUInt16.toNat),
      (a0.toUInt16.toNat + 16).toUInt32⟩ := by
  obtain ⟨ht, hk, hr, -, ha⟩ := macro_raw h
  obtain ⟨u1, u2, u3, u4⟩ := storeReg_raw h1
  obtain ⟨-, -, -, -, n1, n2, n3⟩ := tag_ge_29 ht
  unfold winInfo fastWinInfoRawCPS
  simp only [n1, n2, n3, ht, hk, u1, u2, u3, u4, hr, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true, Bool.true_and, spanGuard]
  rw [ite_eq_left (by decide)]
  change some (Access.mk ws true base (Int32.ofInt (off2.toInt - 8 -
    ((IrOpView.word0 (hiAt ir j)).toUInt16.toNat : Int)))
      (((IrOpView.word0 (hiAt ir j)).toUInt16.toNat + 16).toUInt32)) = _
  rw [ha]

/-- **A paired load of a slice**: both words, 16 bytes from `off2 - 8`, lie inside a guard. -/
theorem cover_loadPair (h : Cover ir sl e gs) (hj : Strides ir sl j) (hlt : j < e)
    {sp ct ca ws r1 r2 r3 ws' t : UInt8} {a0 a1 : UInt32} {base : Reg} {off2 : Int16} {d2 : UInt16}
    (hop : ir.getSlot j = .macroOp .winLoadPair64 sp ct ca ws r1 r2 r3 a0 a1)
    (hin : ir.getSlot (j + 1) = .fastWinLoad ws' .b8 t base off2 d2) :
    ∃ g, Guard ir sl j gs ws base (off2.toInt - 8) a0.toUInt16.toNat 16 false g :=
  h.guard hj hlt a0.toUInt16.toNat_lt (by decide) (by have := off2.le_toInt; have := off2.toInt_lt; omega)
    (winInfo_loadPair hop hin)

theorem cover_storePair (h : Cover ir sl e gs) (hj : Strides ir sl j) (hlt : j < e)
    {sp ct ca ws r1 r2 r3 ws' t : UInt8} {a0 a1 : UInt32} {base : Reg} {off2 : Int16} {d2 : UInt16}
    (hop : ir.getSlot j = .macroOp .winStorePair64 sp ct ca ws r1 r2 r3 a0 a1)
    (hin : ir.getSlot (j + 1) = .fastWinStoreReg ws' .b8 base t off2 d2) :
    ∃ g, Guard ir sl j gs ws base (off2.toInt - 8) a0.toUInt16.toNat 16 true g :=
  h.guard hj hlt a0.toUInt16.toNat_lt (by decide) (by have := off2.le_toInt; have := off2.toInt_lt; omega)
    (winInfo_storePair hop hin)

/-- **The comparison slice** has one guard per key, each over that key's 32 bytes. -/
theorem pubkey_guards {id : UInt32} {sp ct ca wa wb r2 r3 w3 w1 t3 t1 : UInt8} {a0 a1 : UInt32}
    {bA bB : Reg} {offA offB : Int16} {dA dB : UInt16}
    (hop : ir.getSlot j = .macroOp .pubkeyEqBranch sp ct ca wa wb r2 r3 a0 a1)
    (hA : ir.getSlot (j + 3) = .fastWinLoad w3 .b8 t3 bA offA dA)
    (hB : ir.getSlot (j + 1) = .fastWinLoad w1 .b8 t1 bB offB dB) :
    pubkeySliceRaw? ir j id (rawLoAt ir j) = some (.guarded2
      (spanGuard id wa false bA offA 8 a0.toUInt16 32) (spanGuard id wb false bB offB 0
        (a0 >>> 16).toUInt16 32)) := by
  obtain ⟨ht, hk, h0, h1, ha⟩ := macro_raw hop
  obtain ⟨u1, u2, u3, u4⟩ := load_raw hA
  obtain ⟨v1, v2, v3, v4⟩ := load_raw hB
  unfold pubkeySliceRaw?
  rw [hk, ite_eq_left (by rw [decide_eq_true ht]; rfl)]
  dsimp only
  rw [u1, u2, v1, v2, ite_eq_left (by decide), u3, u4, v3, v4, h0, h1]
  change some (SliceKind.guarded2 (spanGuard id wa false bA offA 8 (IrOpView.word0 (hiAt ir j)).toUInt16 32)
    (spanGuard id wb false bB offB 0 (IrOpView.word0 (hiAt ir j) >>> 16).toUInt16 32)) = _
  rw [ha]

end Ops

#trjitt_verify_axioms defMask_slot
#trjitt_verify_axioms cover_load
#trjitt_verify_axioms cover_storeReg
#trjitt_verify_axioms cover_storeImm
#trjitt_verify_axioms cover_loadPair
#trjitt_verify_axioms cover_storePair
#trjitt_verify_axioms pubkey_guards
#trjitt_verify_axioms outer_cov
#trjitt_verify_axioms buildMachPlan_covered

end Trjitt.Backend.MachPlanWindowProofs
