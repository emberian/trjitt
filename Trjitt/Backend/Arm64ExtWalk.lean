import Trjitt.Backend.Arm64SlowMem

/-!
# The ext-region walk of the ARM64 load helper

After the flat probes miss, the load helper walks the sorted `TrjittExtRegion` table: 32 bytes an
entry, `x19` the cursor and `x20` the end. `iter` runs one entry and `walk` the whole table.
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase

/-- The fourteen words of the loop, from the bound check to the back edge. -/
def loopWords : List (BitVec 32) :=
  [encodeCmpReg64 xCallDepth xFrameTop, encodeBcond Cond.cs 13#19,
   encodeLdp64Signed xTmp2 xTmp3 xCallDepth 0#7, encodeSubsReg64 xTmp1 xWin0 xTmp2,
   encodeBcond Cond.cc 8#19, encodeSubsReg64 xTmp3 xTmp3 xTmp1, encodeBcond Cond.cc 6#19,
   encodeCmpReg64 xTmp3 xWin1, encodeBcond Cond.cc 4#19, encodeLdr64 xTmp2 xCallDepth 2#12,
   encodeAddReg64 xTmp1 xTmp2 xTmp1, encodeB 9#26, encodeAddImm64 xCallDepth xCallDepth 32#12,
   encodeB (BitVec.ofInt 26 (-13))]

/-- Registers the loop may write: those of the probes and the cursor. -/
def loopMask : UInt32 := probeMask ||| regBit 19

/-- The table entry at `p`: guest base, length and host pointer. -/
structure EntryIs (s : ArmState) (p vm len host : BitVec 64) : Prop where
  pair : read_mem_bytes 16 p s = (len ++ vm).cast (by decide)
  host : read_mem_bytes 8 (p + 16#64) s = host

/-- One entry: on a hit the loop leaves for word `i + 20` with the host address in `xTmp1`, and on a
    miss it is back at the head with the cursor advanced. The table is not modified. -/
theorem iter (base : BitVec 64) (i : Nat) (s : ArmState) (hpc : r .PC s = wordAddr base i)
    (herr : r .ERR s = .None)
    (hw : ∀ k (hk : k < 14), fetch_inst (wordAddr base (i + k)) s = some (loopWords[k]'hk))
    {vm len host : BitVec 64}
    (hin : (r (.GPR xCallDepth) s).toNat < (r (.GPR xFrameTop) s).toNat)
    (he : EntryIs s (r (.GPR xCallDepth) s) vm len host) :
    let v := r (.GPR xWin0) s
    let n := r (.GPR xWin1) s
    (InRegion vm len v n → ∃ t, Cur base loopMask s (i + 20) t ∧
      r (.GPR xTmp1) t = host + (v - vm)) ∧
    (¬ InRegion vm len v n → ∃ t, Cur base loopMask s i t ∧
      r (.GPR xCallDepth) t = r (.GPR xCallDepth) s + 32#64) := by
  intro v n
  obtain ⟨s1, c1, g1, _, q1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_cmpReg64 _ (wordAddr base i) xCallDepth xFrameTop (by decide) (by decide))
    ⟨hpc, hw 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have cs1 : ConditionHolds Cond.cs s1 = false := by
    have h := q1 .ge (by decide)
    refine h.trans (decide_eq_false ?_)
    exact Nat.not_le.mpr hin
  obtain ⟨s2, c2, g2, _⟩ := c1.step (j := i + 2) (stepSpec_bcond _ (wordAddr base (i + 1)) Cond.cs _)
    ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => by
      rw [hu, cs1, ite_eq_right (by decide)]; exact wordAddr_succ _ _)
  have m2 : s2.mem = s.mem := c2.frame.mem_eq_of_pure
  have x2 : r (.GPR xCallDepth) s2 = r (.GPR xCallDepth) s := c2.frame.gpr _ (by decide)
  obtain ⟨s3, c3, g3, _, d3, l3⟩ := c2.step (j := i + 3)
    (stepSpec_ldp64Signed _ (wordAddr base (i + 2)) xTmp2 xTmp3 xCallDepth 0#7 (by decide) (by decide) (by decide))
    ⟨c2.pc, c2.fetch (hw 2 (by decide)), fun h => absurd h (by decide)⟩
    (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [x2, Arm64HostOracle.read_congr (by decide) (fun k _ => congrFun m2 _),
    show (BitVec.signExtend 64 0#7 <<< 3 : BitVec 64) = 0#64 by decide, BitVec.add_zero, he.pair] at d3 l3
  have d3' : r (.GPR xTmp2) s3 = vm := d3.trans (pair_lo len vm)
  have l3' : r (.GPR xTmp3) s3 = len := l3.trans (pair_hi len vm)
  obtain ⟨s4, c4, g4, _, e4, _, f4⟩ := c3.step (j := i + 4)
    (stepSpec_subsReg64 _ (wordAddr base (i + 3)) xTmp1 xWin0 xTmp2 (by decide) (by decide) (by decide))
    ⟨c3.pc, c3.fetch (hw 3 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [c3.frame.gpr xWin0 (by decide), d3'] at e4 f4
  -- every miss lands on word 12 and advances the cursor
  have next : ∀ {m : UInt32} {t : ArmState}, Cur base m s (i + 12) t → ((m &&& loopMask) == m) = true →
      r (.GPR xCallDepth) t = r (.GPR xCallDepth) s →
      ∃ u, Cur base loopMask s i u ∧ r (.GPR xCallDepth) u = r (.GPR xCallDepth) s + 32#64 := by
    intro m t c hm hx
    obtain ⟨u1, k1, _, _, a1⟩ := (c.widen hm).step (j := i + 13)
      (stepSpec_addImm64 _ (wordAddr base (i + 12)) xCallDepth xCallDepth 32#12 (by decide))
      ⟨c.pc, c.fetch (hw 12 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    obtain ⟨u2, k2, j2, _⟩ := k1.step (j := i) (stepSpec_b _ (wordAddr base (i + 13)) _)
      ⟨k1.pc, k1.fetch (hw 13 (by decide))⟩ (fun u hu => by
        rw [hu]
        have h := Arm64CoreSpecs.wordAddr_add_imm26 base (i + 13) i (by omega) (by omega)
        rwa [show ((i : Nat) : Int) - ((i + 13 : Nat) : Int) = -13 by omega] at h)
    refine ⟨u2, k2.widen (by decide), ?_⟩
    rw [j2.gpr _ (by decide), a1, hx]
    rfl
  have b4 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 4)) Cond.cc 8#19
  have cc4 : ConditionHolds Cond.cc s4 = !decide (vm.toNat ≤ v.toNat) := by
    rw [IndexedWinGuard.condHolds_cc_eq_not_cs, f4]
  by_cases h1 : vm.toNat ≤ v.toNat
  case neg =>
    refine ⟨fun h => absurd h.1 h1, fun _ => ?_⟩
    obtain ⟨s5, c5, _⟩ := c4.step (j := i + 12) b4 ⟨c4.pc, c4.fetch (hw 4 (by decide))⟩ (fun u hu => by
      rw [hu, cc4, decide_eq_false h1]; exact branch19 base (i + 4) 8 (by decide))
    exact next c5 (by decide) (c5.frame.gpr _ (by decide))
  obtain ⟨s5, c5, g5, _⟩ := c4.step (j := i + 5) b4 ⟨c4.pc, c4.fetch (hw 4 (by decide))⟩ (fun u hu => by
    rw [hu, cc4, decide_eq_true h1]; exact wordAddr_succ _ _)
  have t5 : r (.GPR xTmp1) s5 = v - vm := (g5.gpr _ (by decide)).trans e4
  have l5 : r (.GPR xTmp3) s5 = len := (g5.gpr _ (by decide)).trans ((g4.gpr _ (by decide)).trans l3')
  obtain ⟨s6, c6, g6, _, e6, _, f6⟩ := c5.step (j := i + 6)
    (stepSpec_subsReg64 _ (wordAddr base (i + 5)) xTmp3 xTmp3 xTmp1 (by decide) (by decide) (by decide))
    ⟨c5.pc, c5.fetch (hw 5 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [l5, t5] at e6 f6
  have b6 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 6)) Cond.cc 6#19
  have cc6 : ConditionHolds Cond.cc s6 = !decide ((v - vm).toNat ≤ len.toNat) := by
    rw [IndexedWinGuard.condHolds_cc_eq_not_cs, f6]
  by_cases h2 : (v - vm).toNat ≤ len.toNat
  case neg =>
    refine ⟨fun h => absurd h.2.1 h2, fun _ => ?_⟩
    obtain ⟨s7, c7, _⟩ := c6.step (j := i + 12) b6 ⟨c6.pc, c6.fetch (hw 6 (by decide))⟩ (fun u hu => by
      rw [hu, cc6, decide_eq_false h2]; exact branch19 base (i + 6) 6 (by decide))
    exact next c7 (by decide) (c7.frame.gpr _ (by decide))
  obtain ⟨s7, c7, g7, _⟩ := c6.step (j := i + 7) b6 ⟨c6.pc, c6.fetch (hw 6 (by decide))⟩ (fun u hu => by
    rw [hu, cc6, decide_eq_true h2]; exact wordAddr_succ _ _)
  obtain ⟨s8, c8, g8, _, q8⟩ := c7.step (j := i + 8)
    (stepSpec_cmpReg64 _ (wordAddr base (i + 7)) xTmp3 xWin1 (by decide) (by decide))
    ⟨c7.pc, c7.fetch (hw 7 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have cc8 : ConditionHolds Cond.cc s8 = decide ((len - (v - vm)).toNat < n.toNat) := by
    have h := q8 .lt (by decide)
    rw [g7.gpr _ (by decide), e6, c7.frame.gpr xWin1 (by decide)] at h
    exact h
  have b8 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 8)) Cond.cc 4#19
  by_cases h3 : n.toNat ≤ (len - (v - vm)).toNat
  case neg =>
    refine ⟨fun h => absurd h.2.2 h3, fun _ => ?_⟩
    obtain ⟨s9, c9, _⟩ := c8.step (j := i + 12) b8 ⟨c8.pc, c8.fetch (hw 8 (by decide))⟩ (fun u hu => by
      rw [hu, cc8, decide_eq_true (Nat.not_le.mp h3)]; exact branch19 base (i + 8) 4 (by decide))
    exact next c9 (by decide) (c9.frame.gpr _ (by decide))
  refine ⟨fun _ => ?_, fun h => absurd ⟨h1, h2, h3⟩ h⟩
  obtain ⟨s9, c9, g9, _⟩ := c8.step (j := i + 9) b8 ⟨c8.pc, c8.fetch (hw 8 (by decide))⟩ (fun u hu => by
    rw [hu, cc8, decide_eq_false (Nat.not_lt.mpr h3)]; exact wordAddr_succ _ _)
  have m9 : s9.mem = s.mem := c9.frame.mem_eq_of_pure
  obtain ⟨s10, c10, g10, _, e10⟩ := c9.step (j := i + 10)
    (stepSpec_ldr64 _ (wordAddr base (i + 9)) xTmp2 xCallDepth 2#12 (by decide) (by decide))
    ⟨c9.pc, c9.fetch (hw 9 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [c9.frame.gpr xCallDepth (by decide), Arm64HostOracle.read_congr (by decide) (fun k _ => congrFun m9 _),
    show (BitVec.zeroExtend 64 2#12 <<< 3 : BitVec 64) = 16#64 by decide, he.host] at e10
  obtain ⟨s11, c11, g11, _, e11⟩ := c10.step (j := i + 11)
    (stepSpec_addReg64 _ (wordAddr base (i + 10)) xTmp1 xTmp2 xTmp1 (by decide) (by decide) (by decide))
    ⟨c10.pc, c10.fetch (hw 10 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have k10 := g6.trans (g7.trans (g8.trans (g9.trans g10)))
  rw [e10, k10.gpr xTmp1 (by decide), t5] at e11
  obtain ⟨s12, c12, g12, _⟩ := c11.step (j := i + 20) (stepSpec_b _ (wordAddr base (i + 11)) 9#26)
    ⟨c11.pc, c11.fetch (hw 11 (by decide))⟩ (fun u hu => hu.trans (branch26 base (i + 11) 9 (by decide)))
  exact ⟨s12, c12.widen (by decide), (g12.gpr _ (by decide)).trans e11⟩

instance (b len v n : BitVec 64) : Decidable (InRegion b len v n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- One entry of the table as the loop reads it. -/
structure Entry where
  vm   : BitVec 64
  len  : BitVec 64
  host : BitVec 64

/-- Two runs in sequence. -/
theorem Cur.then {base : BitVec 64} {m : UInt32} {s t u : ArmState} {i j : Nat}
    (h1 : Cur base m s i t) (h2 : Cur base m t j u) : Cur base m s j u := by
  obtain ⟨k1, r1⟩ := h1.run
  obtain ⟨k2, r2⟩ := h2.run
  exact ⟨h2.pc, (h1.frame.trans h2.frame).weaken (by simp) (by decide), k1 + k2, r1.trans r2⟩

/-- **The walk.** From the loop head with the cursor at the first of `es`, stored consecutively up
    to the end pointer: if no entry holds the range the loop reaches word `i + 14` (the failure
    exit), and otherwise it reaches word `i + 20` with the host address given by the first entry
    that does. -/
theorem walk (base : BitVec 64) (i : Nat) (es : List Entry) :
    ∀ (s : ArmState), r .PC s = wordAddr base i → r .ERR s = .None →
      (∀ k (hk : k < 14), fetch_inst (wordAddr base (i + k)) s = some (loopWords[k]'hk)) →
      (r (.GPR xFrameTop) s).toNat = (r (.GPR xCallDepth) s).toNat + 32 * es.length →
      (∀ k (hk : k < es.length), EntryIs s (r (.GPR xCallDepth) s + BitVec.ofNat 64 (32 * k))
        es[k].vm es[k].len es[k].host) →
      let v := r (.GPR xWin0) s
      let n := r (.GPR xWin1) s
      match es.find? (fun e => decide (InRegion e.vm e.len v n)) with
      | none => ∃ t, Cur base loopMask s (i + 14) t
      | some e => ∃ t, Cur base loopMask s (i + 20) t ∧ r (.GPR xTmp1) t = e.host + (v - e.vm) := by
  induction es with
  | nil =>
    intro s hpc herr hw hend _ v n
    obtain ⟨s1, c1, _, _, q1⟩ := (Cur.start hpc herr).step (j := i + 1)
      (stepSpec_cmpReg64 _ (wordAddr base i) xCallDepth xFrameTop (by decide) (by decide))
      ⟨hpc, hw 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have cs1 : ConditionHolds Cond.cs s1 = true :=
      (q1 .ge (by decide)).trans (decide_eq_true (show (r (.GPR xFrameTop) s).toNat ≤
        (r (.GPR xCallDepth) s).toNat by simp at hend; omega))
    obtain ⟨s2, c2, _⟩ := c1.step (j := i + 14) (stepSpec_bcond _ (wordAddr base (i + 1)) Cond.cs _)
      ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => by
        rw [hu, cs1, ite_eq_left rfl]; exact branch19 base (i + 1) 13 (by decide))
    exact ⟨s2, c2.widen (by decide)⟩
  | cons e es ih =>
    intro s hpc herr hw hend hes v n
    have h0 := hes 0 (by simp)
    simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at h0
    simp only [List.length_cons] at hend
    have ht := (r (.GPR xFrameTop) s).isLt
    obtain ⟨hit, miss⟩ := iter base i s hpc herr hw (by omega) h0
    by_cases hin : InRegion e.vm e.len v n
    · simp only [List.find?_cons, hin, decide_true]
      exact hit hin
    · simp only [List.find?_cons, hin, decide_false]
      obtain ⟨t, ct, xt⟩ := miss hin
      have mt : t.mem = s.mem := ct.frame.mem_eq_of_pure
      have v' : r (.GPR xWin0) t = v := ct.frame.gpr _ (by decide)
      have n' : r (.GPR xWin1) t = n := ct.frame.gpr _ (by decide)
      have hx : (r (.GPR xCallDepth) s + 32#64).toNat = (r (.GPR xCallDepth) s).toNat + 32 :=
        Arm64HostOracle.add_toNat (i := 32) (by omega)
      have h := ih t ct.pc ct.frame.err (fun k hk => ct.fetch (hw k hk))
        (by rw [ct.frame.gpr xFrameTop (by decide), xt, hx]; omega)
        (fun k hk => by
          have hk1 := hes (k + 1) (by simp; omega)
          rw [xt, BitVec.add_assoc, show 32#64 + BitVec.ofNat 64 (32 * k) = BitVec.ofNat 64 (32 * (k + 1)) by
            rw [show 32#64 = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]; congr 1; omega]
          exact ⟨(Arm64HostOracle.read_congr (by decide) (fun j _ => congrFun mt _)).trans hk1.pair,
            (Arm64HostOracle.read_congr (by decide) (fun j _ => congrFun mt _)).trans hk1.host⟩)
      dsimp only at h
      rw [v', n'] at h
      split at h <;> rename_i hf <;> simp only [hf]
      · obtain ⟨u, cu⟩ := h
        exact ⟨u, ct.then cu⟩
      · obtain ⟨u, cu, hu⟩ := h
        exact ⟨u, ct.then cu, hu⟩

#trjitt_verify_axioms iter
#trjitt_verify_axioms walk

end Trjitt.Backend.Arm64SlowMem
