import Trjitt.Backend.Arm64StoreWalk
import Trjitt.Backend.Arm64Lookup

/-!
# The search of the ARM64 store helper

`storeSearch` runs the binary search over a nonempty sorted table. It chooses the last start at or
below the address, falling back to index zero if the address precedes the first start.
`storeFind` is the result for a table, and `storeFind_at` reads it off the entry the search ends at.
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle (add_toNat read_congr)

/-- The low word of a 16-byte read. -/
theorem read16_split' {a : BitVec 64} {s : ArmState} {hi lo : BitVec 64} :
    read_mem_bytes 16 a s = (hi ++ lo).cast (by decide) → read_mem_bytes 8 a s = lo := by
  intro h
  rw [← pair_lo hi lo, ← h]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', Memory.State.read_mem_bytes_eq_mem_read_bytes,
    Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.getLsbD_read_bytes (by decide),
    Memory.getLsbD_read_bytes (by decide)]
  have h1 : j < 8 * 8 := hj
  have h2 : 0 + j < 16 * 8 := by omega
  simp only [hj, h1, h2, Nat.zero_add, decide_true, Bool.true_and]
  simp only [show j < 16 * 8 by omega, decide_true, Bool.true_and]

/-! ## The machine -/

/-- Half the entries left. -/
theorem half_ubfx {size : Nat} (h : size < 2 ^ 64) :
    (BitVecBridges.evalUbfx64 (UInt64.ofBitVec (BitVec.ofNat 64 size)) 1 63).toBitVec = BitVec.ofNat 64 (size / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVecBridges.evalUbfx64]
  simp
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show size / 2 < _ by omega), Nat.shiftRight_eq_div_pow]
  exact (Nat.and_two_pow_sub_one_eq_mod (size / 2 ^ 1) 63).trans (Nat.mod_eq_of_lt (by omega))

/-- What the search reads: `N` entries from `tab` on that start at `key 0`, `key 1`, .., in order. -/
structure Keys (s : ArmState) (tab : BitVec 64) (N : Nat) (key : Nat → BitVec 64) : Prop where
  at_   : ∀ k, k < N → read_mem_bytes 8 (tab + BitVec.ofNat 64 (32 * k)) s = key k
  mono  : ∀ j k, j ≤ k → k < N → (key j).toNat ≤ (key k).toNat
  small : N < 2 ^ 64

theorem Keys.keep {s t : ArmState} {tab : BitVec 64} {N : Nat} {key : Nat → BitVec 64} (h : Keys s tab N key)
    (hm : t.mem = s.mem) : Keys t tab N key :=
  ⟨fun k hk => (read_congr (by decide) (fun j _ => congrFun hm _)).trans (h.at_ k hk), h.mono, h.small⟩

/-- Where the search leaves: behind its last word, with the cursor at the entry it ended at. -/
def Searched (base : BitVec 64) (i : Nat) (s : ArmState) (tab : BitVec 64) (N : Nat) (key : Nat → BitVec 64) : Prop :=
  ∃ t k, Cur base restMask s (i + 10) t ∧ EndsAt key N (r (.GPR xWin0) s) k ∧
    r (.GPR xCallDepth) t = tab + BitVec.ofNat 64 (32 * k)

/-- The rounds of the search, from the word that halves the number of entries left. -/
theorem storeRounds (base : BitVec 64) (i : Nat) {tab : BitVec 64} {N : Nat} {key : Nat → BitVec 64} :
    ∀ (size lo : Nat) (u : ArmState), r .PC u = wordAddr base (i + 2) → r .ERR u = .None →
      HasWords base i u storeSearchWords → Keys u tab N key → 2 ≤ size → lo + size ≤ N →
      (lo = 0 ∨ (key lo).toNat ≤ (r (.GPR xWin0) u).toNat) →
      (∀ j, lo + size ≤ j → j < N → (r (.GPR xWin0) u).toNat < (key j).toNat) →
      r (.GPR xCallDepth) u = tab + BitVec.ofNat 64 (32 * lo) → r (.GPR xFrameTop) u = BitVec.ofNat 64 size →
      Searched base i u tab N key := by
  intro size
  induction size using Nat.strongRecOn with
  | ind size ih =>
    intro lo u hpc herr hw hk h2 hle h1 h3 hx hsz
    have hN := hk.small
    generalize hv : r (.GPR xWin0) u = v at h1 h3
    obtain ⟨s1, c1, g1, _, e1⟩ := (Cur.start hpc herr).step (j := i + 3)
      (stepSpec_ubfx64 _ (wordAddr base (i + 2)) xTmp2 xFrameTop 1 63 (by decide) (by decide) (by decide) (by decide) (by decide))
      ⟨hpc, hw 2 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [hsz, half_ubfx (by omega)] at e1
    obtain ⟨s2, c2, g2, _, e2⟩ := c1.step (j := i + 4)
      (stepSpec_addReg64Lsl _ (wordAddr base (i + 3)) xTmp1 xCallDepth xTmp2 5#6 (by decide) (by decide) (by decide))
      ⟨c1.pc, c1.fetch (hw 3 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [c1.frame.gpr xCallDepth (by decide), hx, e1, shl5, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add] at e2
    obtain ⟨s3, c3, g3, _, e3⟩ := c2.step (j := i + 5)
      (stepSpec_subReg64 _ (wordAddr base (i + 4)) xFrameTop xFrameTop xTmp2 (by decide) (by decide) (by decide))
      ⟨c2.pc, c2.fetch (hw 4 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have rest : r (.GPR xFrameTop) s3 = BitVec.ofNat 64 (size - size / 2) := by
      rw [e3, c2.frame.gpr xFrameTop (by decide), hsz, g2.gpr _ (by decide), e1]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    obtain ⟨s4, c4, g4, _, e4⟩ := c3.step (j := i + 6)
      (stepSpec_ldr64 _ (wordAddr base (i + 5)) xTmp3 xTmp1 0#12 (by decide) (by decide))
      ⟨c3.pc, c3.fetch (hw 5 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [g3.gpr _ (by decide), e2, show (BitVec.zeroExtend 64 0#12 <<< 3 : BitVec 64) = 0#64 by decide, BitVec.add_zero,
      (hk.keep c3.frame.mem_eq_of_pure).at_ _ (by omega)] at e4
    obtain ⟨s5, c5, g5, _, q5⟩ := c4.step (j := i + 7)
      (stepSpec_cmpReg64 _ (wordAddr base (i + 6)) xWin0 xTmp3 (by decide) (by decide))
      ⟨c4.pc, c4.fetch (hw 6 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have z5 : ConditionHolds Cond.cs s5 = decide ((key (lo + size / 2)).toNat ≤ v.toNat) := by
      have h := q5 .ge (by decide)
      rw [e4, c4.frame.gpr xWin0 (by decide), hv] at h
      exact h
    obtain ⟨s6, c6, g6, _, e6⟩ := c5.step (j := i + 8)
      (stepSpec_csel64 _ (wordAddr base (i + 7)) xCallDepth xTmp1 xCallDepth Cond.cs (by decide) (by decide) (by decide))
      ⟨c5.pc, c5.fetch (hw 7 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [z5, (g3.trans (g4.trans g5)).gpr xTmp1 (by decide), e2, c5.frame.gpr xCallDepth (by decide), hx] at e6
    obtain ⟨s7, c7, g7, _, q7⟩ := c6.step (j := i + 9)
      (stepSpec_cmpImm64 _ (wordAddr base (i + 8)) xFrameTop 1#12)
      ⟨c6.pc, c6.fetch (hw 8 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have rest6 : r (.GPR xFrameTop) s6 = BitVec.ofNat 64 (size - size / 2) := ((g4.trans (g5.trans g6)).gpr _ (by decide)).trans rest
    have z7 : ConditionHolds Cond.hi s7 = decide (1 < size - size / 2) := by
      refine (q7 .gt (by decide)).trans ?_
      rw [rest6]
      show decide ((BitVec.zeroExtend 64 1#12).toNat < (BitVec.ofNat 64 (size - size / 2)).toNat) = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show size - size / 2 < 2 ^ 64 by omega)]; rfl
    have b7 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 9)) Cond.hi (BitVec.ofInt 19 (-7))
    obtain ⟨n1, n2, n3⟩ := halve hk.mono h2 hle h1 h3
    generalize hlo : (if (key (lo + size / 2)).toNat ≤ v.toNat then lo + size / 2 else lo) = lo' at n1 n2 n3
    have x7 : r (.GPR xCallDepth) s7 = tab + BitVec.ofNat 64 (32 * lo') := by
      rw [g7.gpr _ (by decide), e6, ← hlo]
      by_cases h : (key (lo + size / 2)).toNat ≤ v.toNat <;> simp [h]
    by_cases hs : 1 < size - size / 2
    · obtain ⟨s8, c8, g8, _⟩ := c7.step (j := i + 2) b7 ⟨c7.pc, c7.fetch (hw 9 (by decide))⟩ (fun u hu => by
        rw [hu, z7, decide_eq_true hs, ite_eq_left rfl]
        have h := Arm64CoreSpecs.wordAddr_add_imm19 base (i + 9) (i + 2) (by omega) (by omega)
        rwa [show ((i + 2 : Nat) : Int) - ((i + 9 : Nat) : Int) = -7 by omega] at h)
      have c8 : Cur base restMask u (i + 2) s8 := c8.widen (by decide)
      have v8 : r (.GPR xWin0) s8 = v := (c8.frame.gpr _ (by decide)).trans hv
      obtain ⟨t, k, ct, ek, xt⟩ := ih (size - size / 2) (by omega) lo' s8 c8.pc c8.frame.err (hw.keep c8)
        (hk.keep c8.frame.mem_eq_of_pure) hs n1 (by rw [v8]; exact n2) (by rw [v8]; exact n3)
        ((g8.gpr _ (by decide)).trans x7) ((g8.gpr _ (by decide)).trans ((g7.gpr _ (by decide)).trans rest6))
      exact ⟨t, k, c8.then ct, by rw [hv]; rwa [v8] at ek, xt⟩
    · obtain ⟨s8, c8, g8, _⟩ := c7.step (j := i + 10) b7 ⟨c7.pc, c7.fetch (hw 9 (by decide))⟩ (fun u hu => by
        rw [hu, z7, decide_eq_false hs, ite_eq_right (by decide)]; exact wordAddr_succ _ _)
      exact ⟨s8, lo', c8.widen (by decide), by rw [hv]; exact ⟨by omega, n2, fun j h4 h5 => n3 j (by omega) h5⟩,
        (g8.gpr _ (by decide)).trans x7⟩

/-- The store helper returns a cursor to the last entry starting at or below the address,
    or to the first entry if none qualifies. The cursor alone does not establish a hit. -/
theorem storeSearch (base : BitVec 64) (i : Nat) {tab : BitVec 64} {N : Nat} {key : Nat → BitVec 64} {s : ArmState}
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None) (hw : HasWords base i s storeSearchWords)
    (hk : Keys s tab N key) (hN : 0 < N) (hx : r (.GPR xCallDepth) s = tab)
    (hsz : r (.GPR xFrameTop) s = BitVec.ofNat 64 N) : Searched base i s tab N key := by
  have hlt := hk.small
  have x0 : ∀ {t : ArmState}, r (.GPR xCallDepth) t = r (.GPR xCallDepth) s →
      r (.GPR xCallDepth) t = tab + BitVec.ofNat 64 (32 * 0) := fun h => by rw [h, hx]; simp
  obtain ⟨s1, c1, g1, _, q1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_cmpImm64 _ (wordAddr base i) xFrameTop 1#12)
    ⟨hpc, hw 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have z1 : ConditionHolds Cond.ls s1 = decide (N ≤ 1) := by
    refine (q1 .le (by decide)).trans ?_
    rw [hsz]
    show decide ((BitVec.ofNat 64 N).toNat ≤ (BitVec.zeroExtend 64 1#12).toNat) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; rfl
  have b1 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 1)) Cond.ls 9#19
  by_cases h1 : N ≤ 1
  · obtain ⟨s2, c2, g2, _⟩ := c1.step (j := i + 10) b1 ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => by
      rw [hu, z1, decide_eq_true h1, ite_eq_left rfl]; exact branch19 base (i + 1) 9 (by decide))
    exact ⟨s2, 0, c2.widen (by decide), ⟨hN, .inl rfl, fun j h2 h3 => by omega⟩, x0 (g2.gpr _ (by decide) |>.trans (g1.gpr _ (by decide)))⟩
  · obtain ⟨s2, c2, g2, _⟩ := c1.step (j := i + 2) b1 ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => by
      rw [hu, z1, decide_eq_false h1, ite_eq_right (by decide)]; exact wordAddr_succ _ _)
    have c2 : Cur base restMask s (i + 2) s2 := c2.widen (by decide)
    obtain ⟨t, k, ct, ek, xt⟩ := storeRounds base i N 0 s2 c2.pc c2.frame.err (hw.keep c2) (hk.keep c2.frame.mem_eq_of_pure)
      (by omega) (by omega) (.inl rfl) (fun j h2 h3 => by omega) (x0 ((g2.gpr _ (by decide)).trans (g1.gpr _ (by decide))))
      ((g2.gpr _ (by decide)).trans ((g1.gpr _ (by decide)).trans hsz))
    exact ⟨t, k, c2.then ct, by rwa [c2.frame.gpr xWin0 (by decide)] at ek, xt⟩

/-! ## The result -/

/-- The last entry that starts at or below `v`. -/
def lastBelow (v : BitVec 64) : List StoreEntry → Option StoreEntry
  | [] => none
  | e :: es => (lastBelow v es).or (if e.vm.toNat ≤ v.toNat then some e else none)

/-- What a store of `n` bytes at `v` comes to on a table. -/
def storeFind (v n : BitVec 64) (es : List StoreEntry) : Found :=
  match lastBelow v es with
  | some e => e.find v n
  | none => .refuse

theorem lastBelow_none {v : BitVec 64} {es : List StoreEntry} (h : ∀ e ∈ es, v.toNat < e.vm.toNat) : lastBelow v es = none := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold lastBelow
    rw [ih fun x hx => h x (List.mem_cons_of_mem _ hx), ite_eq_right (Nat.not_le.mpr (h e (List.mem_cons_self ..)))]
    rfl

theorem lastBelow_some {v : BitVec 64} {es : List StoreEntry} :
    ∀ {k : Nat} (hk : k < es.length), es[k].vm.toNat ≤ v.toNat → (∀ j (hj : j < es.length), k < j → v.toNat < es[j].vm.toNat) →
      lastBelow v es = some es[k] := by
  induction es with
  | nil => intro k hk; cases hk
  | cons e es ih =>
    intro k hk h1 h2
    unfold lastBelow
    cases k with
    | zero =>
      rw [lastBelow_none fun x hx => ?_, ite_eq_left (show e.vm.toNat ≤ v.toNat from h1)]
      · rfl
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        exact h2 (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_pos _)
    | succ k =>
      rw [ih (k := k) (Nat.lt_of_succ_lt_succ hk) h1 fun j hj hkj => h2 (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hkj)]
      rfl

/-- The result for a table is the result for the entry its search ends at. -/
theorem storeFind_at {v n : BitVec 64} {es : List StoreEntry} {k : Nat} (hk : k < es.length)
    (h1 : k = 0 ∨ es[k].vm.toNat ≤ v.toNat) (h2 : ∀ j (hj : j < es.length), k < j → v.toNat < es[j].vm.toNat) :
    storeFind v n es = es[k].find v n := by
  unfold storeFind
  by_cases h : es[k].vm.toNat ≤ v.toNat
  · rw [lastBelow_some hk h h2]
  · have h0 : k = 0 := h1.resolve_right h
    subst h0
    rw [lastBelow_none fun x hx => ?_]
    · unfold StoreEntry.find; rw [ite_eq_left (Nat.not_le.mp h)]
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · exact Nat.not_le.mp h
      · exact h2 j hj h0

#trjitt_verify_axioms storeSearch
#trjitt_verify_axioms storeFind_at

end Trjitt.Backend.Arm64SlowMem
