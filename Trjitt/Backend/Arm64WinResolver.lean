import Trjitt.Backend.Arm64ExtFastSim
import Trjitt.Backend.Arm64StoreWalk
import Trjitt.Backend.X64OpSimMem

/-!
# The window resolver on ARM64

`emitArm64ResolveWindowExtHelper` turns a guest address in `xTmp1` and a span in `xTmp2` into a host pointer when one ext
region holds the whole window, writable and not copy-on-write for a store window, and returns 0 otherwise. The driver puts
the fast path of the lookup helpers in front of it.

`resolves` runs both: a nonzero result is the host pointer of the window (`WinPtr`), and nothing changes but the three
scratch registers, the native stack below `sp` and the remembered table index. That it finds every window is not claimed. A window it
misses is replayed by the cold stepper.
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout)
open Trjitt.Backend.X64OpSimMem (WinPtr)
open Trjitt.Backend.Arm64ColdStepper (emitArm64ExtFast measureArm64ExtFastWords emitArm64ResolveWindowExtHelper)

/-! ## The words -/

/-- Save four registers, refuse a window that wraps, and set the cursor on the ext table. -/
def resolveHead (x : Nat) : List (BitVec 32) :=
  [encodeStp64Pre xWin0 xWin1 31#5 (BitVec.ofInt 7 (-2)), encodeStp64Pre xCallDepth xFrameTop 31#5 (BitVec.ofInt 7 (-2)),
   encodeMovReg64 xWin0 xTmp1, encodeMovReg64 xWin1 xTmp2, encodeCbz64 xWin1 4#19, encodeSubImm64 xTmp3 xWin1 1#12,
   encodeAddsReg64 31#5 xWin0 xTmp3, encodeBcond Cond.cs (BitVec.ofNat 19 (19 + x)),
   encodeLdp64Signed xCallDepth xFrameTop xCtx 33#7, encodeCbz64 xFrameTop (BitVec.ofNat 19 (17 + x)),
   encodeCbz64 xCallDepth (BitVec.ofNat 19 (16 + x)), encodeAddReg64 xFrameTop xCallDepth xFrameTop 0#2 5#6]

/-- Compare the window with the entry at the cursor. -/
def resolveTest (x : Nat) : List (BitVec 32) :=
  [encodeCmpReg64 xCallDepth xFrameTop, encodeBcond Cond.cs (BitVec.ofNat 19 (13 + x)),
   encodeLdp64Signed xTmp2 xTmp3 xCallDepth 0#7, encodeSubsReg64 xTmp1 xWin0 xTmp2,
   encodeBcond Cond.cc (BitVec.ofNat 19 (8 + x)), encodeSubsReg64 xTmp3 xTmp3 xTmp1, encodeBcond Cond.cc (BitVec.ofNat 19 (6 + x)),
   encodeCmpReg64 xTmp3 xWin1, encodeBcond Cond.cc (BitVec.ofNat 19 (4 + x))]

/-- A store window wants a writable entry with no pending copy. -/
def resolveFlags : List (BitVec 32) :=
  [encodeLdr32 xTmp3 xCallDepth 6#12, encodeUbfx64 xTmp3 xTmp3 0 2, Arm64Emit.encodeCmpImm64 xTmp3 1#12, encodeBcond Cond.ne 4#19]

/-- Take the entry, or go on to the next. -/
def resolveTake (x : Nat) : List (BitVec 32) :=
  [encodeLdr64 xTmp2 xCallDepth 2#12, encodeAddReg64 xTmp1 xTmp2 xTmp1, encodeB 7#26,
   encodeAddImm64 xCallDepth xCallDepth 32#12, encodeB (BitVec.ofInt 26 (-(Int.ofNat (13 + x))))]

def resolveLoop (wr : Bool) : List (BitVec 32) :=
  resolveTest (fastExtra wr) ++ ((if wr then resolveFlags else []) ++ resolveTake (fastExtra wr))

/-- `emitArm64ResolveWindowExtHelper`. -/
def resolveWords (wr : Bool) : List (BitVec 32) :=
  resolveHead (fastExtra wr) ++ (resolveLoop wr ++ ([encodeMovz64 xTmp1 0#16 0#2] ++ (leaveWords ++ leaveWords)))

/-- They are the words the emitter writes. -/
theorem resolveWords_emitted (b : CodeBuf) (wr : Bool) : b.emitArm64Words (resolveWords wr) = emitArm64ResolveWindowExtHelper b wr := by
  cases wr <;> rfl

/-! ## The loop -/

/-- Entry `i` holds the window `[v, v + n)`, writable and without a pending copy for a store window. -/
def Holding (L : HostLayout) (wr : Bool) (v n : BitVec 64) (i : Nat) : Prop :=
  InRegion (L.ext i).vmAddr (L.ext i).len v n ∧ (wr = true → (L.ext i).flags &&& 3 = 1)

/-- **One entry.** The host leaves with the host pointer of the window, or it is at the head again with the cursor advanced. -/
theorem resolveIter (base : BitVec 64) (i : Nat) (wr : Bool) (s : ArmState) (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hw : HasWords base i s (resolveLoop wr)) (L : HostLayout) (e : Nat)
    (hin : (r (.GPR xCallDepth) s).toNat < (r (.GPR xFrameTop) s).toNat)
    (he : EntryIs s (r (.GPR xCallDepth) s) (L.ext e).vmAddr (L.ext e).len (L.ext e).hostPtr)
    (hfl : read_mem_bytes 4 (r (.GPR xCallDepth) s + 24#64) s = (L.ext e).flags) :
    let v := r (.GPR xWin0) s
    let n := r (.GPR xWin1) s
    (∃ t, Cur base loopMask s (i + 18 + fastExtra wr) t ∧ Holding L wr v n e ∧ r (.GPR xTmp1) t = (L.ext e).hostPtr + (v - (L.ext e).vmAddr)) ∨
    ∃ t, Cur base loopMask s i t ∧ r (.GPR xCallDepth) t = r (.GPR xCallDepth) s + 32#64 := by
  intro v n
  have hx4 : fastExtra wr ≤ 4 := by cases wr <;> decide
  obtain ⟨w1, hw⟩ := hw.append
  obtain ⟨w2, w3⟩ := hw.append
  have w3 : HasWords base (i + 9 + fastExtra wr) s (resolveTake (fastExtra wr)) := by cases wr <;> exact w3
  have w2 : HasWords base (i + 9) s (if wr then resolveFlags else []) := w2
  obtain ⟨s1, c1, g1, _, q1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_cmpReg64 _ (wordAddr base i) xCallDepth xFrameTop (by decide) (by decide))
    ⟨hpc, w1 0 (by simp [resolveTest])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have cs1 : ConditionHolds Cond.cs s1 = false := (q1 .ge (by decide)).trans (decide_eq_false (Nat.not_le.mpr hin))
  obtain ⟨s2, c2, g2, _⟩ := c1.step (j := i + 2) (stepSpec_bcond _ (wordAddr base (i + 1)) Cond.cs _)
    ⟨c1.pc, c1.fetch (w1 1 (by simp [resolveTest]))⟩ (fun u hu => by
      rw [hu, cs1, ite_eq_right (by decide)]; exact wordAddr_succ _ _)
  have m2 : s2.mem = s.mem := c2.frame.mem_eq_of_pure
  obtain ⟨s3, c3, g3, _, d3, l3⟩ := c2.step (j := i + 3)
    (stepSpec_ldp64Signed _ (wordAddr base (i + 2)) xTmp2 xTmp3 xCallDepth 0#7 (by decide) (by decide) (by decide))
    ⟨c2.pc, c2.fetch (w1 2 (by simp [resolveTest])), fun h => absurd h (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [c2.frame.gpr xCallDepth (by decide), read_congr (by decide) (fun k _ => congrFun m2 _),
    show (BitVec.signExtend 64 0#7 <<< 3 : BitVec 64) = 0#64 by decide, BitVec.add_zero, he.pair] at d3 l3
  have d3 := d3.trans (pair_lo (L.ext e).len (L.ext e).vmAddr)
  have l3 := l3.trans (pair_hi (L.ext e).len (L.ext e).vmAddr)
  obtain ⟨s4, c4, g4, _, e4, _, f4⟩ := c3.step (j := i + 4)
    (stepSpec_subsReg64 _ (wordAddr base (i + 3)) xTmp1 xWin0 xTmp2 (by decide) (by decide) (by decide))
    ⟨c3.pc, c3.fetch (w1 3 (by simp [resolveTest]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [c3.frame.gpr xWin0 (by decide), d3] at e4 f4
  -- the word that advances the cursor
  have next : ∀ {m : UInt32} {t : ArmState}, Cur base m s (i + 12 + fastExtra wr) t → ((m &&& probeMask) == m) = true →
      ∃ u, Cur base loopMask s i u ∧ r (.GPR xCallDepth) u = r (.GPR xCallDepth) s + 32#64 := by
    intro m t c hm
    have c := c.widen hm
    obtain ⟨u1, k1, _, _, a1⟩ := c.step (j := i + 13 + fastExtra wr)
      (stepSpec_addImm64 _ (wordAddr base (i + 12 + fastExtra wr)) xCallDepth xCallDepth 32#12 (by decide))
      ⟨c.pc, c.fetch (by have := w3 3 (by simp [resolveTake]); rwa [show i + 9 + fastExtra wr + 3 = i + 12 + fastExtra wr by omega] at this)⟩
      (fun u hu => hu.1.trans ((wordAddr_succ _ _).trans (by congr 1; omega)))
    obtain ⟨u2, k2, j2, _⟩ := k1.step (j := i) (stepSpec_b _ (wordAddr base (i + 13 + fastExtra wr)) _)
      ⟨k1.pc, k1.fetch (by have := w3 4 (by simp [resolveTake]); rwa [show i + 9 + fastExtra wr + 4 = i + 13 + fastExtra wr by omega] at this)⟩
      (fun u hu => by
        rw [hu]
        have h := Arm64CoreSpecs.wordAddr_add_imm26 base (i + 13 + fastExtra wr) i (by omega) (by omega)
        rwa [show ((i : Nat) : Int) - ((i + 13 + fastExtra wr : Nat) : Int) = -(Int.ofNat (13 + fastExtra wr)) by simp; omega] at h)
    refine ⟨u2, k2.widen (by decide), ?_⟩
    rw [j2.gpr _ (by decide), a1, c.frame.gpr xCallDepth (by decide)]
    rfl
  have b4 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 4)) Cond.cc (BitVec.ofNat 19 (8 + fastExtra wr))
  have cc4 : ConditionHolds Cond.cc s4 = !decide ((L.ext e).vmAddr.toNat ≤ v.toNat) := by
    rw [IndexedWinGuard.condHolds_cc_eq_not_cs, f4]
  by_cases h1 : (L.ext e).vmAddr.toNat ≤ v.toNat
  case neg =>
    obtain ⟨s5, c5, _⟩ := c4.step (j := i + 12 + fastExtra wr) b4 ⟨c4.pc, c4.fetch (w1 4 (by simp [resolveTest]))⟩ (fun u hu => by
      rw [hu, cc4, decide_eq_false h1]; exact (branch19 base (i + 4) _ (by omega)).trans (by congr 1; omega))
    exact .inr (next c5 (by decide))
  obtain ⟨s5, c5, g5, _⟩ := c4.step (j := i + 5) b4 ⟨c4.pc, c4.fetch (w1 4 (by simp [resolveTest]))⟩ (fun u hu => by
    rw [hu, cc4, decide_eq_true h1]; exact wordAddr_succ _ _)
  have t5 : r (.GPR xTmp1) s5 = v - (L.ext e).vmAddr := (g5.gpr _ (by decide)).trans e4
  have l5 : r (.GPR xTmp3) s5 = (L.ext e).len := (g5.gpr _ (by decide)).trans ((g4.gpr _ (by decide)).trans l3)
  obtain ⟨s6, c6, g6, _, e6, _, f6⟩ := c5.step (j := i + 6)
    (stepSpec_subsReg64 _ (wordAddr base (i + 5)) xTmp3 xTmp3 xTmp1 (by decide) (by decide) (by decide))
    ⟨c5.pc, c5.fetch (w1 5 (by simp [resolveTest]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [l5, t5] at e6 f6
  have b6 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 6)) Cond.cc (BitVec.ofNat 19 (6 + fastExtra wr))
  have cc6 : ConditionHolds Cond.cc s6 = !decide ((v - (L.ext e).vmAddr).toNat ≤ (L.ext e).len.toNat) := by
    rw [IndexedWinGuard.condHolds_cc_eq_not_cs, f6]
  by_cases h2 : (v - (L.ext e).vmAddr).toNat ≤ (L.ext e).len.toNat
  case neg =>
    obtain ⟨s7, c7, _⟩ := c6.step (j := i + 12 + fastExtra wr) b6 ⟨c6.pc, c6.fetch (w1 6 (by simp [resolveTest]))⟩ (fun u hu => by
      rw [hu, cc6, decide_eq_false h2]; exact (branch19 base (i + 6) _ (by omega)).trans (by congr 1; omega))
    exact .inr (next c7 (by decide))
  obtain ⟨s7, c7, g7, _⟩ := c6.step (j := i + 7) b6 ⟨c6.pc, c6.fetch (w1 6 (by simp [resolveTest]))⟩ (fun u hu => by
    rw [hu, cc6, decide_eq_true h2]; exact wordAddr_succ _ _)
  obtain ⟨s8, c8, g8, _, q8⟩ := c7.step (j := i + 8)
    (stepSpec_cmpReg64 _ (wordAddr base (i + 7)) xTmp3 xWin1 (by decide) (by decide))
    ⟨c7.pc, c7.fetch (w1 7 (by simp [resolveTest]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have cc8 : ConditionHolds Cond.cc s8 = decide (((L.ext e).len - (v - (L.ext e).vmAddr)).toNat < n.toNat) := by
    have h := q8 .lt (by decide)
    rw [g7.gpr _ (by decide), e6, c7.frame.gpr xWin1 (by decide)] at h
    exact h
  have b8 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 8)) Cond.cc (BitVec.ofNat 19 (4 + fastExtra wr))
  by_cases h3 : n.toNat ≤ ((L.ext e).len - (v - (L.ext e).vmAddr)).toNat
  case neg =>
    obtain ⟨s9, c9, _⟩ := c8.step (j := i + 12 + fastExtra wr) b8 ⟨c8.pc, c8.fetch (w1 8 (by simp [resolveTest]))⟩ (fun u hu => by
      rw [hu, cc8, decide_eq_true (Nat.not_le.mp h3)]; exact (branch19 base (i + 8) _ (by omega)).trans (by congr 1; omega))
    exact .inr (next c9 (by decide))
  obtain ⟨s9, c9, g9, _⟩ := c8.step (j := i + 9) b8 ⟨c8.pc, c8.fetch (w1 8 (by simp [resolveTest]))⟩ (fun u hu => by
    rw [hu, cc8, decide_eq_false (Nat.not_lt.mpr h3)]; exact wordAddr_succ _ _)
  have t9 : r (.GPR xTmp1) s9 = v - (L.ext e).vmAddr := (g6.trans (g7.trans (g8.trans g9))).gpr xTmp1 (by decide) |>.trans t5
  have c9 : Cur base probeMask s (i + 9) s9 := c9.widen (by decide)
  -- the permission check of a store window
  have flags : (∃ t, Cur base probeMask s (i + 12 + fastExtra wr) t) ∨ ((wr = true → (L.ext e).flags &&& 3 = 1) ∧
      ∃ t, Cur base probeMask s (i + 9 + fastExtra wr) t ∧ r (.GPR xTmp1) t = v - (L.ext e).vmAddr) := by
    cases wr
    · exact .inr ⟨fun h => absurd h (by decide), s9, c9, t9⟩
    simp only [↓reduceIte] at w2
    obtain ⟨t1, k1, j1, _, e1⟩ := c9.step (j := i + 10)
      (stepSpec_ldr32 _ (wordAddr base (i + 9)) xTmp3 xCallDepth 6#12 (by decide) (by decide))
      ⟨c9.pc, c9.fetch (w2 0 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [c9.frame.gpr xCallDepth (by decide), read_congr (s := s) (by decide) (fun _ _ => congrFun c9.frame.mem_eq_of_pure _),
      show (BitVec.zeroExtend 64 6#12 <<< 2 : BitVec 64) = 24#64 by decide, hfl] at e1
    obtain ⟨t2, k2, j2, _, e2⟩ := k1.step (j := i + 11)
      (stepSpec_ubfx64 _ (wordAddr base (i + 10)) xTmp3 xTmp3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide))
      ⟨k1.pc, k1.fetch (w2 1 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [e1] at e2
    obtain ⟨t3, k3, j3, _, q3⟩ := k2.step (j := i + 12)
      (stepSpec_cmpImm64 _ (wordAddr base (i + 11)) xTmp3 1#12)
      ⟨k2.pc, k2.fetch (w2 2 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have z3 : ConditionHolds Cond.ne t3 = !decide ((L.ext e).flags &&& 3 = 1) := by
      refine (q3 .ne (by decide)).trans ?_
      rw [e2, Bool.eq_iff_iff]
      simp only [evalJcc64, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      exact not_congr ⟨fun h => (ubfx_low _ 1 (by decide)).mp (congrArg UInt64.toBitVec h),
        fun h => congrArg UInt64.ofBitVec ((ubfx_low _ 1 (by decide)).mpr h)⟩
    have b3 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 12)) Cond.ne 4#19
    by_cases hf : (L.ext e).flags &&& 3 = 1
    · obtain ⟨t4, k4, j4, _⟩ := k3.step (j := i + 13) b3 ⟨k3.pc, k3.fetch (w2 3 (by decide))⟩ (fun u hu => by
        rw [hu, z3, decide_eq_true hf]; exact wordAddr_succ _ _)
      exact .inr ⟨fun _ => hf, t4, k4.widen (by decide), (j1.trans (j2.trans (j3.trans j4))).gpr xTmp1 (by decide) |>.trans t9⟩
    · obtain ⟨t4, k4, _⟩ := k3.step (j := i + 16) b3 ⟨k3.pc, k3.fetch (w2 3 (by decide))⟩ (fun u hu => by
        rw [hu, z3, decide_eq_false hf]; exact branch19 base (i + 12) 4 (by decide))
      exact .inl ⟨t4, k4.widen (by decide)⟩
  rcases flags with ⟨t, c⟩ | ⟨hf, t, c, ht⟩
  · exact .inr (next c (by decide))
  obtain ⟨t1, k1, j1, _, e1⟩ := c.step (j := i + 9 + fastExtra wr + 1)
    (stepSpec_ldr64 _ (wordAddr base (i + 9 + fastExtra wr)) xTmp2 xCallDepth 2#12 (by decide) (by decide))
    ⟨c.pc, c.fetch (w3 0 (by simp [resolveTake]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [c.frame.gpr xCallDepth (by decide), read_congr (s := s) (by decide) (fun _ _ => congrFun c.frame.mem_eq_of_pure _),
    show (BitVec.zeroExtend 64 2#12 <<< 3 : BitVec 64) = 16#64 by decide, he.host] at e1
  obtain ⟨t2, k2, j2, _, e2⟩ := k1.step (j := i + 9 + fastExtra wr + 2)
    (stepSpec_addReg64 _ (wordAddr base (i + 9 + fastExtra wr + 1)) xTmp1 xTmp2 xTmp1 (by decide) (by decide) (by decide))
    ⟨k1.pc, k1.fetch (w3 1 (by simp [resolveTake]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [e1, j1.gpr xTmp1 (by decide), ht] at e2
  obtain ⟨t3, k3, j3, _⟩ := k2.step (j := i + 18 + fastExtra wr) (stepSpec_b _ (wordAddr base (i + 9 + fastExtra wr + 2)) 7#26)
    ⟨k2.pc, k2.fetch (w3 2 (by simp [resolveTake]))⟩ (fun u hu =>
      hu.trans ((branch26 base (i + 9 + fastExtra wr + 2) 7 (by decide)).trans (by congr 1; omega)))
  exact .inl ⟨t3, k3.widen (by decide), ⟨⟨h1, h2, h3⟩, hf⟩, (j3.gpr _ (by decide)).trans e2⟩

/-- **The walk** from entry `k` on: it takes an entry that holds the window, or it runs off the end of the table. -/
theorem resolveWalk (base : BitVec 64) (i : Nat) (wr : Bool) (L : HostLayout) (N : Nat) (hN : L.extPtr.toNat + 32 * N < 2 ^ 64) :
    ∀ (n k : Nat) (s : ArmState), N = k + n → r .PC s = wordAddr base i → r .ERR s = .None → HasWords base i s (resolveLoop wr) →
      r (.GPR xCallDepth) s = L.extPtr + BitVec.ofNat 64 (32 * k) → r (.GPR xFrameTop) s = L.extPtr + BitVec.ofNat 64 (32 * N) →
      (∀ e, e < N → EntryIs s (L.extPtr + BitVec.ofNat 64 (32 * e)) (L.ext e).vmAddr (L.ext e).len (L.ext e).hostPtr ∧
        read_mem_bytes 4 (L.extPtr + BitVec.ofNat 64 (32 * e) + 24#64) s = (L.ext e).flags) →
      (∃ t e, Cur base loopMask s (i + 18 + fastExtra wr) t ∧ e < N ∧ Holding L wr (r (.GPR xWin0) s) (r (.GPR xWin1) s) e ∧
        r (.GPR xTmp1) t = (L.ext e).hostPtr + (r (.GPR xWin0) s - (L.ext e).vmAddr)) ∨
      ∃ t, Cur base loopMask s (i + 14 + fastExtra wr) t := by
  have hx4 : fastExtra wr ≤ 4 := by cases wr <;> decide
  have at' : ∀ k, k ≤ N → (L.extPtr + BitVec.ofNat 64 (32 * k)).toNat = L.extPtr.toNat + 32 * k := fun k hk => add_toNat (by omega)
  intro n
  induction n with
  | zero =>
    intro k s hk hpc herr hw hc hf _
    obtain rfl : N = k := by omega
    obtain ⟨w1, _⟩ := hw.append
    obtain ⟨s1, c1, _, _, q1⟩ := (Cur.start hpc herr).step (j := i + 1)
      (stepSpec_cmpReg64 _ (wordAddr base i) xCallDepth xFrameTop (by decide) (by decide))
      ⟨hpc, w1 0 (by simp [resolveTest])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have cs1 : ConditionHolds Cond.cs s1 = true := (q1 .ge (by decide)).trans (decide_eq_true (by rw [hc, hf]; exact Nat.le_refl _))
    obtain ⟨s2, c2, _⟩ := c1.step (j := i + 14 + fastExtra wr) (stepSpec_bcond _ (wordAddr base (i + 1)) Cond.cs _)
      ⟨c1.pc, c1.fetch (w1 1 (by simp [resolveTest]))⟩ (fun u hu => by
        rw [hu, cs1, ite_eq_left rfl]; exact (branch19 base (i + 1) _ (by omega)).trans (by congr 1; omega))
    exact .inr ⟨s2, c2.widen (by decide)⟩
  | succ n ih =>
    intro k s hk hpc herr hw hc hf ht
    obtain ⟨h1, h2⟩ := ht k (by omega)
    rw [← hc] at h1 h2
    rcases resolveIter base i wr s hpc herr hw L k (by rw [hc, hf, at' k (by omega), at' N (Nat.le_refl _)]; omega) h1 h2 with ⟨t, c, hh, a⟩ | ⟨t, c, a⟩
    · exact .inl ⟨t, k, c, by omega, hh, a⟩
    have mt : t.mem = s.mem := c.frame.mem_eq_of_pure
    have a' : r (.GPR xCallDepth) t = L.extPtr + BitVec.ofNat 64 (32 * (k + 1)) := by
      rw [a, hc, BitVec.add_assoc, show 32#64 = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]; congr 1
    have h := ih (k + 1) t (by omega) c.pc c.frame.err (hw.keep c) a' ((c.frame.gpr _ (by decide)).trans hf) (fun e he => by
      obtain ⟨g1, g2⟩ := ht e he
      exact ⟨⟨(read_congr (by decide) (fun j _ => congrFun mt _)).trans g1.pair, (read_congr (by decide) (fun j _ => congrFun mt _)).trans g1.host⟩,
        (read_congr (by decide) (fun j _ => congrFun mt _)).trans g2⟩)
    rw [c.frame.gpr xWin0 (by decide), c.frame.gpr xWin1 (by decide)] at h
    rcases h with ⟨u, e, cu, he, hh, au⟩ | ⟨u, cu⟩
    · exact .inl ⟨u, e, c.then cu, he, hh, au⟩
    · exact .inr ⟨u, c.then cu⟩

/-! ## The helper -/

section
variable {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {wr : Bool} {base : BitVec 64} {j : Nat} {s : ArmState}

/-- What a caller of the resolver finds in `xTmp1`. -/
def Resolved (L : HostLayout) (m : GuestMem) (wr : Bool) (v n res : BitVec 64) : Prop :=
  res = 0#64 ∨ ∃ e, e < L.count ∧ Holding L wr v n e ∧ res = (L.ext e).hostPtr + (v - (L.ext e).vmAddr)

/-- **The resolver**, called with a guest address in `xTmp1` and a span in `xTmp2`. -/
theorem resolveHelper (hw : HasWords base j s (resolveWords wr)) (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None)
    (hsp : CheckSPAlignment s) (hm : GuestMapped ver env L m s) (hwf : EnvWf env) (hx : r (.GPR xCtx) s = env.ctx)
    (room : env.stack.base.toNat + 32 ≤ (r (.GPR 31#5) s).toNat ∧ (r (.GPR 31#5) s).toNat ≤ env.stack.base.toNat + env.stack.len) :
    ∃ k t, StepN arm64HostMachine k s t ∧ Returned s t ∧ Resolved L m wr (r (.GPR xTmp1) s) (r (.GPR xTmp2) s) (r (.GPR xTmp1) t) := by
  have hx4 : fastExtra wr ≤ 4 := by cases wr <;> decide
  have hN : L.extPtr.toNat + 32 * L.count < 2 ^ 64 := by
    have h := hm.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at h
    dsimp only at h
    omega
  obtain ⟨w1, hw⟩ := hw.append
  obtain ⟨w2, hw⟩ := hw.append
  obtain ⟨w3, hw⟩ := hw.append
  obtain ⟨w4, w5⟩ := hw.append
  have w2 : HasWords base (j + 12) s (resolveLoop wr) := w2
  have w3 : HasWords base (j + 26 + fastExtra wr) s [encodeMovz64 xTmp1 0#16 0#2] := by cases wr <;> exact w3
  have w4 : HasWords base (j + 27 + fastExtra wr) s leaveWords := by cases wr <;> exact w4
  have w5 : HasWords base (j + 30 + fastExtra wr) s leaveWords := by cases wr <;> exact w5
  have fetch_of : ∀ {t : ArmState}, t.program = s.program → ∀ {i : Nat} {ws : List (BitVec 32)}, HasWords base i s ws → HasWords base i t ws :=
    fun hp _ _ h k hk => fetch_prog hp (h k hk)
  have hlt := (r (.GPR 31#5) s).isLt
  have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have n32 : (r (.GPR 31#5) s - 32#64).toNat = (r (.GPR 31#5) s).toNat - 32 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨t1, r1, p1, e1, g1, s1, o1, m1⟩ := push base j xWin0 xWin1 (by decide) (by decide) s hpc herr hsp (w1 0 (by simp [resolveHead]))
  obtain ⟨t2, r2, p2, e2, g2, s2, o2, m2⟩ := push base (j + 1) xCallDepth xFrameTop (by decide) (by decide)
    t1 p1 e1 (aligned_sub s hsp t1 (-1) (s1.trans (by
      rw [show (16 : Int) * (-1) = -16 by decide, show BitVec.ofInt 64 (-16) = -16#64 by decide, ← BitVec.sub_eq_add_neg])))
    (fetch_of g1 w1 1 (by simp [resolveHead]))
  have s2' : r (.GPR 31#5) t1 - 16#64 = r (.GPR 31#5) s - 32#64 := by
    rw [s1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [s2', o1 _ (by decide), o1 _ (by decide)] at m2
  have in2 : Inside s t2 := by
    refine ⟨e2, g2.trans g1, s2.trans s2', fun rn h0 _ _ _ _ _ _ _ => (o2 rn h0).trans (o1 rn h0), ?_, ?_, fun a ha => ?_⟩
    · rw [read_congr (by decide) (fun k _ => congrFun m2 _)]
      exact read16_write16_same _ _ _ (by rw [n32]; omega)
    · rw [read_congr (s := t1) (by decide) (fun k hk => (congrFun m2 _).trans
        (mem_write16_other _ _ _ _ (by rw [n32]; omega) (Or.inr (by rw [add_toNat (by rw [n16]; omega), n16, n32]; omega)))),
        read_congr (by decide) (fun k _ => congrFun m1 _)]
      exact read16_write16_same _ _ _ (by rw [n16]; omega)
    · unfold Below at ha
      refine ((congrFun m2 a).trans (mem_write16_other _ _ _ _ (by rw [n32]; omega) (by rw [n32]; omega))).trans
        ((congrFun m1 a).trans (mem_write16_other _ _ _ _ (by rw [n16]; omega) (by rw [n16]; omega)))
  have two : StepN arm64HostMachine 2 s t2 := .succ r1 (.succ r2 (.zero _))
  have k2 : ∀ rn, rn ≠ 31#5 → r (.GPR rn) t2 = r (.GPR rn) s := fun rn h => (o2 rn h).trans (o1 rn h)
  have hm2 : GuestMapped ver env L m t2 := mapped_quieted hm hwf room fun a h1 _ => in2.mem a h1
  have w1 := fetch_of in2.program w1
  -- the two ways out, from any point behind the pushes
  have fail : ∀ {t : ArmState}, Cur base allMask t2 (j + 26 + fastExtra wr) t → ∃ k t, StepN arm64HostMachine k s t ∧ Returned s t ∧
      Resolved L m wr (r (.GPR xTmp1) s) (r (.GPR xTmp2) s) (r (.GPR xTmp1) t) := by
    intro t c
    obtain ⟨u, cu, _, _, z⟩ := c.step (j := j + 27 + fastExtra wr)
      (stepSpec_movz64 _ (wordAddr base (j + 26 + fastExtra wr)) xTmp1 0#16 0#2 (by decide))
      ⟨c.pc, c.fetch (fetch_of in2.program w3 0 (by simp))⟩ (fun u hu => hu.1.trans ((wordAddr_succ _ _).trans (by congr 1; omega)))
    obtain ⟨kr, hr⟩ := cu.run
    obtain ⟨kl, v, hl, ret, a1, _⟩ := leave base (j + 27 + fastExtra wr) (in2.run cu (by decide)) cu.pc hsp
      (fetch_of (cu.frame.prog.trans in2.program) w4)
    exact ⟨_, v, (two.trans hr).trans hl, ret, .inl (a1.trans (z.trans (show BitVec.partInstall (0#2 ++ 0b0000#4).toNat 16 0#16 0#64 = 0#64 by decide)))⟩
  obtain ⟨u1, c1, g1, _, x1⟩ := (Cur.start p2 e2).step (j := j + 3)
    (stepSpec_movReg64 _ (wordAddr base (j + 2)) xWin0 xTmp1 (by decide) (by decide))
    ⟨p2, w1 2 (by simp [resolveHead])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨u2, c2, g2, _, y2⟩ := c1.step (j := j + 4)
    (stepSpec_movReg64 _ (wordAddr base (j + 3)) xWin1 xTmp2 (by decide) (by decide))
    ⟨c1.pc, c1.fetch (w1 3 (by simp [resolveHead]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [k2 _ (by decide)] at x1
  rw [g1.gpr xTmp2 (by decide), k2 _ (by decide)] at y2
  have x2 : r (.GPR xWin0) u2 = r (.GPR xTmp1) s := (g2.gpr _ (by decide)).trans x1
  -- behind the wrap check, or out
  have wrap : (∃ t, Cur base allMask t2 (j + 26 + fastExtra wr) t) ∨ ∃ t, Cur base lookupMask t2 (j + 8) t ∧
      r (.GPR xWin0) t = r (.GPR xTmp1) s ∧ r (.GPR xWin1) t = r (.GPR xTmp2) s := by
    have b2 := stepSpec_cbz64 defaultZoneMap (wordAddr base (j + 4)) xWin1 4#19 (by decide)
    by_cases h0 : r (.GPR xWin1) u2 = 0#64
    · obtain ⟨u3, c3, g3, _⟩ := c2.step (j := j + 8) b2 ⟨c2.pc, c2.fetch (w1 4 (by simp [resolveHead]))⟩ (fun u hu => by
        rw [hu, ite_eq_left h0]; exact branch19 base (j + 4) 4 (by decide))
      exact .inr ⟨u3, c3.widen (by decide), (g3.gpr _ (by simp)).trans x2, (g3.gpr _ (by simp)).trans y2⟩
    obtain ⟨u3, c3, g3, _⟩ := c2.step (j := j + 5) b2 ⟨c2.pc, c2.fetch (w1 4 (by simp [resolveHead]))⟩ (fun u hu => by
      rw [hu, ite_eq_right h0]; exact wordAddr_succ _ _)
    obtain ⟨u4, c4, g4, _⟩ := c3.step (j := j + 6)
      (stepSpec_subImm64 _ (wordAddr base (j + 5)) xTmp3 xWin1 1#12 (by decide))
      ⟨c3.pc, c3.fetch (w1 5 (by simp [resolveHead]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    obtain ⟨u5, c5, g5, _⟩ := c4.step (j := j + 7)
      (stepSpec_cmnReg64 _ (wordAddr base (j + 6)) xWin0 xTmp3 (by decide) (by decide))
      ⟨c4.pc, c4.fetch (w1 6 (by simp [resolveHead]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have b5 := stepSpec_bcond defaultZoneMap (wordAddr base (j + 7)) Cond.cs (BitVec.ofNat 19 (19 + fastExtra wr))
    cases hc : ConditionHolds Cond.cs u5
    · obtain ⟨u6, c6, g6, _⟩ := c5.step (j := j + 8) b5 ⟨c5.pc, c5.fetch (w1 7 (by simp [resolveHead]))⟩ (fun u hu => by
        rw [hu, hc, ite_eq_right (by decide)]; exact wordAddr_succ _ _)
      have g := g3.trans (g4.trans (g5.trans g6))
      exact .inr ⟨u6, c6.widen (by decide), (g.gpr _ (by decide)).trans x2, (g.gpr _ (by decide)).trans y2⟩
    · obtain ⟨u6, c6, _⟩ := c5.step (j := j + 26 + fastExtra wr) b5 ⟨c5.pc, c5.fetch (w1 7 (by simp [resolveHead]))⟩ (fun u hu => by
        rw [hu, hc, ite_eq_left rfl]; exact (branch19 base (j + 7) _ (by omega)).trans (by congr 1; omega))
      exact .inl ⟨u6, c6.widen (by decide)⟩
  rcases wrap with ⟨t, c⟩ | ⟨u3, c3, x3, y3⟩
  · exact fail c
  obtain ⟨u4, c4, g4, _, p4, l4⟩ := c3.step (j := j + 9)
    (stepSpec_ldp64Signed _ (wordAddr base (j + 8)) xCallDepth xFrameTop xCtx 33#7 (by decide) (by decide) (by decide))
    ⟨c3.pc, c3.fetch (w1 8 (by simp [resolveHead])), fun h => absurd h (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [c3.frame.gpr xCtx (by decide), k2 _ (by decide), hx, show (BitVec.signExtend 64 33#7 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x108 by decide,
    read_congr (s := t2) (by decide) (fun _ _ => congrFun c3.frame.mem_eq_of_pure _), ctx_pair, hm2.ext_ptr, hm2.ext_count] at p4 l4
  have p4 := p4.trans (pair_lo _ L.extPtr)
  have l4 := l4.trans (pair_hi _ L.extPtr)
  have c4 : Cur base allMask t2 (j + 9) u4 := c4.widen (by decide)
  have b4 := stepSpec_cbz64 defaultZoneMap (wordAddr base (j + 9)) xFrameTop (BitVec.ofNat 19 (17 + fastExtra wr)) (by decide)
  by_cases h0 : BitVec.ofNat 64 L.count = 0#64
  · obtain ⟨u5, c5, _⟩ := c4.step (j := j + 26 + fastExtra wr) b4 ⟨c4.pc, c4.fetch (w1 9 (by simp [resolveHead]))⟩ (fun u hu => by
      rw [hu, l4, ite_eq_left h0]; exact (branch19 base (j + 9) _ (by omega)).trans (by congr 1; omega))
    exact fail (c5.widen (by decide))
  have hn : L.count ≠ 0 := fun h => h0 (by rw [h])
  obtain ⟨u5, c5, g5, _⟩ := c4.step (j := j + 10) b4 ⟨c4.pc, c4.fetch (w1 9 (by simp [resolveHead]))⟩ (fun u hu => by
    rw [hu, l4, ite_eq_right h0]; exact wordAddr_succ _ _)
  have p5 : r (.GPR xCallDepth) u5 = L.extPtr := (g5.gpr _ (by simp)).trans p4
  obtain ⟨u6, c6, g6, _⟩ := c5.step (j := j + 11)
    (stepSpec_cbz64 _ (wordAddr base (j + 10)) xCallDepth (BitVec.ofNat 19 (16 + fastExtra wr)) (by decide))
    ⟨c5.pc, c5.fetch (w1 10 (by simp [resolveHead]))⟩ (fun u hu => by
      rw [hu, p5, ite_eq_right (show L.extPtr ≠ 0#64 from hm.ext_ptr_ne hn)]; exact wordAddr_succ _ _)
  obtain ⟨u7, c7, g7, _, e7⟩ := c6.step (j := j + 12)
    (stepSpec_addReg64Lsl _ (wordAddr base (j + 11)) xFrameTop xCallDepth xFrameTop 5#6 (by decide) (by decide) (by decide))
    ⟨c6.pc, c6.fetch (w1 11 (by simp [resolveHead]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [g6.gpr xCallDepth (by simp), p5, g6.gpr xFrameTop (by simp), g5.gpr _ (by simp), l4, shl5] at e7
  have c7 : Cur base allMask t2 (j + 12) u7 := c7.widen (by decide)
  have g47 := g4.trans (g5.trans (g6.trans g7))
  have m7 : GuestMapped ver env L m u7 := mapped_quieted hm hwf room fun a h1 _ =>
    (congrFun c7.frame.mem_eq_of_pure a).trans (in2.mem a h1)
  have h := resolveWalk base (j + 12) wr L L.count hN L.count 0 u7 (Nat.zero_add _).symm c7.pc c7.frame.err
    ((fetch_of in2.program w2).keep c7) (((g7.gpr _ (by decide)).trans ((g6.gpr _ (by simp)).trans p5)).trans (by simp)) e7
    (fun e he => entry_of_mapped m7 he)
  rw [g47.gpr xWin0 (by decide), g47.gpr xWin1 (by decide), x3, y3] at h
  rcases h with ⟨u, e, cu, he, hh, au⟩ | ⟨u, cu⟩
  · have c := c7.then (cu.widen (by decide))
    obtain ⟨kr, hr⟩ := c.run
    obtain ⟨kl, v, hl, ret, a1, _⟩ := leave base (j + 30 + fastExtra wr) (in2.run c (by decide)) (c.pc.trans (by congr 1)) hsp
      (fetch_of (c.frame.prog.trans in2.program) w5)
    exact ⟨_, v, (two.trans hr).trans hl, ret, .inr ⟨e, he, hh, a1.trans au⟩⟩
  · have c := c7.then (cu.widen (by decide))
    exact fail (show Cur base allMask t2 (j + 26 + fastExtra wr) u from ⟨c.pc.trans (by congr 1), c.frame, c.run⟩)

/-- Entry `e` holds the window: its host pointer. -/
theorem winPtr_holding {v : UInt64} {n : BitVec 64} {e : Nat} (he : e < L.count) (h : Holding L wr v.toBitVec n e) :
    WinPtr L m v.toNat n.toNat wr ((L.ext e).hostPtr + (v.toBitVec - (L.ext e).vmAddr)) := by
  obtain ⟨⟨h1, h2, h3⟩, hf⟩ := h
  have h1 : (L.ext e).vmAddr.toNat ≤ v.toNat := h1
  have hv : (v.toBitVec - (L.ext e).vmAddr).toNat = v.toNat - (L.ext e).vmAddr.toNat := by
    rw [BitVec.toNat_sub]
    have := v.toBitVec.isLt
    have : v.toBitVec.toNat = v.toNat := rfl
    omega
  have hs : ((L.ext e).len - (v.toBitVec - (L.ext e).vmAddr)).toNat = (L.ext e).len.toNat - (v.toNat - (L.ext e).vmAddr.toNat) := by
    rw [BitVec.toNat_sub, hv]
    have := (L.ext e).len.isLt
    omega
  rw [hs] at h3
  rw [hv] at h2
  refine .ext e he h1 (by omega) hf ?_
  unfold ZellicX86.Addr.add
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := v.toBitVec.isLt; have : v.toBitVec.toNat = v.toNat := rfl; omega)]

/-- **The resolver's label**: the fast path, then the resolver. It returns to `x30` with 0 or the host pointer of the window in
    `xTmp1`, and keeps every register but the three scratch ones. -/
theorem resolves (hw : HasWords base j s (fastWords wr ++ resolveWords wr)) (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None)
    (hsp : CheckSPAlignment s) (hm : GuestMapped ver env L m s) (hwf : EnvWf env) (hx : r (.GPR xCtx) s = env.ctx)
    (room : env.stack.base.toNat + 32 ≤ (r (.GPR 31#5) s).toNat ∧ (r (.GPR 31#5) s).toNat ≤ env.stack.base.toNat + env.stack.len)
    {v : UInt64} (hv : r (.GPR xTmp1) s = v.toBitVec) :
    ∃ k t, StepN arm64HostMachine k s t ∧ r .PC t = r (.GPR 30#5) s ∧ r .ERR t = .None ∧ t.program = s.program ∧
      (∀ rn, rn ≠ xTmp1 → rn ≠ xTmp2 → rn ≠ xTmp3 → r (.GPR rn) t = r (.GPR rn) s) ∧
      Quieted env.ctx (r (.GPR 31#5) s) s t ∧
      (r (.GPR xTmp1) t = 0#64 ∨ WinPtr L m v.toNat (r (.GPR xTmp2) s).toNat wr (r (.GPR xTmp1) t)) := by
  obtain ⟨w1, w2⟩ := hw.append
  rw [fastWords_length] at w2
  rcases fastPath ⟨w1, hsp, hm, hwf, hx, room⟩ hpc herr with ⟨k, t, hk, p, P⟩ | ⟨k, t, i, hk, p, hi, h1, h2, P⟩
  · have hq : Quieted env.ctx (r (.GPR 31#5) s) s t := hx ▸ P.mem
    have sp : r (.GPR 31#5) t = r (.GPR 31#5) s := P.gpr _ (by decide) (by decide)
    obtain ⟨k', u, hk', R, hr⟩ := resolveHelper (fun i hi => fetch_prog P.program (w2 i hi)) p P.err (CheckSPAlignment_of_r_sp_eq sp hsp)
      (mapped_quieted hm hwf room hq) hwf ((P.gpr _ (by decide) (by decide)).trans hx) (by rw [sp]; exact room)
    rw [P.addr, P.gpr xTmp2 (by decide) (by decide), hv] at hr
    refine ⟨_, u, hk.trans hk', R.pc.trans (P.gpr _ (by decide) (by decide)), R.err, R.program.trans P.program,
      fun rn a b c => (R.gpr rn a b c).trans (P.gpr rn a c), fun a h1 h2 => (R.mem a (by rw [sp]; exact h1)).trans (hq a h1 h2), ?_⟩
    rcases hr with h | ⟨e, he, hh, h⟩
    · exact .inl h
    · exact .inr (h ▸ winPtr_holding he hh)
  · refine ⟨k, t, hk, p, P.err, P.program, fun rn a _ c => P.gpr rn a c, hx ▸ P.mem, .inr ?_⟩
    rw [P.addr, hv]
    rw [hv] at h1
    exact winPtr_holding hi ⟨h1, h2⟩

end

#trjitt_verify_axioms resolveWords_emitted
#trjitt_verify_axioms resolveIter
#trjitt_verify_axioms resolveWalk
#trjitt_verify_axioms resolveHelper
#trjitt_verify_axioms resolves

end Trjitt.Backend.Arm64SlowMem
