import Trjitt.Backend.Arm64LoadHelper

/-!
# The ext-region walk of the ARM64 store helper

A store also needs the entry's permission flags. For each entry the loop leaves with the host
address (writable), leaves for the copy-on-write callback (a pending `COW` entry, or a `GROWABLE`
or `COW` entry whose length the store runs past), refuses the store (read-only), or moves on.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase

/-- Words 3 to 32 of the store helper's ext-region search. -/
def storeLoopWords : List (BitVec 32) :=
  [encodeCmpReg64 xCallDepth xFrameTop, encodeBcond Cond.cs 29#19,
   encodeLdp64Signed xTmp2 xTmp3 xCallDepth 0#7, encodeSubsReg64 xTmp1 xWin0 xTmp2,
   encodeBcond Cond.cc 24#19, encodeSubsReg64 xTmp3 xTmp3 xTmp1, encodeBcond Cond.cc 13#19,
   encodeCmpReg64 xTmp3 xWin1, encodeBcond Cond.cc 11#19,
   encodeLdr32 xTmp3 xCallDepth 6#12, encodeUbfx64 xTmp3 xTmp3 0 2, Arm64Emit.encodeCmpImm64 xTmp3 1#12,
   encodeBcond Cond.eq 4#19, Arm64Emit.encodeCmpImm64 xTmp3 2#12, encodeBcond Cond.eq 27#19, encodeB 15#26,
   encodeLdr64 xTmp2 xCallDepth 2#12, encodeAddReg64 xTmp1 xTmp2 xTmp1, encodeB 19#26,
   encodeLdr32 xTmp3 xCallDepth 6#12, encodeUbfx64 xTmp3 xTmp3 1 2, encodeCbz64 xTmp3 7#19,
   encodeAddImm64 xTmp2 xCallDepth 32#12, encodeCmpReg64 xTmp2 xFrameTop, encodeBcond Cond.cs 17#19,
   encodeLdr64 xTmp2 xTmp2 0#12, encodeCmpReg64 xWin0 xTmp2, encodeBcond Cond.cc 14#19,
   encodeAddImm64 xCallDepth xCallDepth 32#12, encodeB (BitVec.ofInt 26 (-29))]

theorem stepSpec_ldr32 (zones : ZoneMap) (addr : BitVec 64) (rt rn : BitVec 5) (imm12 : BitVec 12)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rt.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeLdr32 rt rn imm12))
      (fun s s' => r .PC s' = addr + 4#64 ∧ r (.GPR rt) s' =
        BitVec.setWidth 64 (read_mem_bytes 4 (r (.GPR rn) s + (BitVec.zeroExtend 64 imm12 <<< 2)) s)) :=
  stepSpec_loadWidth zones addr .b4 rt rn imm12 h_rt h_rn

/-- What the loop does with one entry. -/
inductive Verdict where
  | hit | cow | refuse | next

/-- The verdict for a store of `n` bytes at `v` on an entry `(vm, len, flags)`. `after` is the guest
    base of the following entry, `none` for the last. -/
def verdict (vm len v n : BitVec 64) (flags : BitVec 32) (after : Option (BitVec 64)) : Verdict :=
  if v.toNat < vm.toNat then .next
  else if InRegion vm len v n then
    if flags &&& 3 = 1 then .hit else if flags &&& 3 = 2 then .cow else .refuse
  else if flags &&& 6 = 0 then .next
  else match after with
    | none => .cow
    | some a => if v.toNat < a.toNat then .cow else .next

theorem and3_toNat {w : Nat} (hw : 2 ≤ w) (x : BitVec w) : (x &&& BitVec.ofNat w 3).toNat = x.toNat % 4 := by
  have h3 : (3 : Nat) < 2 ^ w := Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw)
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 2

/-- `UBFX` of the two permission bits. -/
theorem ubfx_low (f : BitVec 32) (k : Nat) (hk : k < 4) :
    (BitVecBridges.evalUbfx64 (UInt64.ofBitVec (BitVec.setWidth 64 f)) 0 2).toBitVec = BitVec.ofNat 64 k ↔
      f &&& 3 = BitVec.ofNat 32 k := by
  have hf := f.isLt
  have e1 : ((BitVecBridges.evalUbfx64 (UInt64.ofBitVec (BitVec.setWidth 64 f)) 0 2).toBitVec).toNat = f.toNat % 4 := by
    simp only [BitVecBridges.evalUbfx64]
    simp
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Nat.and_two_pow_sub_one_eq_mod f.toNat 2
  have e2 := and3_toNat (by decide) f
  constructor
  · intro h
    have h := congrArg BitVec.toNat h
    rw [e1, BitVec.toNat_ofNat] at h
    apply BitVec.eq_of_toNat_eq
    refine e2.trans ?_
    rw [BitVec.toNat_ofNat]; omega
  · intro h
    have h := congrArg BitVec.toNat h
    have h := e2.symm.trans h
    rw [BitVec.toNat_ofNat] at h
    apply BitVec.eq_of_toNat_eq
    rw [e1, BitVec.toNat_ofNat]; omega

/-- `UBFX` of the `COW` and `GROWABLE` bits. -/
theorem ubfx_grow (f : BitVec 32) :
    (BitVecBridges.evalUbfx64 (UInt64.ofBitVec (BitVec.setWidth 64 f)) 1 2).toBitVec = 0#64 ↔ f &&& 6 = 0 := by
  have hf := f.isLt
  have e1 : ((BitVecBridges.evalUbfx64 (UInt64.ofBitVec (BitVec.setWidth 64 f)) 1 2).toBitVec).toNat = f.toNat / 2 % 4 := by
    simp only [BitVecBridges.evalUbfx64]
    simp
    rw [Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod (f.toNat / 2 ^ 1) 2
  have e2 : (f &&& 6).toNat = 2 * (f.toNat / 2 % 4) := by
    have h6 : (f &&& 6).toNat = f.toNat &&& 6 := BitVec.toNat_and ..
    have hle : f.toNat &&& 6 ≤ 6 := Nat.and_le_right
    have hm : (f.toNat &&& 6) % 2 ^ 3 = (f.toNat % 2 ^ 3) &&& 6 := Nat.and_mod_two_pow
    have hr : ∀ r : Fin 8, r.val &&& 6 = 2 * (r.val / 2 % 4) := by decide
    have hq := hr ⟨f.toNat % 8, by omega⟩
    dsimp only at hq
    rw [h6]
    have : (f.toNat % 2 ^ 3) = f.toNat % 8 := rfl
    rw [this, hq] at hm
    omega
  constructor
  · intro h
    have h := congrArg BitVec.toNat h
    rw [e1] at h
    apply BitVec.eq_of_toNat_eq
    rw [e2]
    have h : f.toNat / 2 % 4 = 0 := h
    rw [h]; rfl
  · intro h
    have h := congrArg BitVec.toNat h
    rw [e2] at h
    apply BitVec.eq_of_toNat_eq
    rw [e1]
    have h : 2 * (f.toNat / 2 % 4) = 0 := h
    show f.toNat / 2 % 4 = 0
    omega

theorem mask_or {a b m : UInt32} (ha : ((a &&& m) == a) = true) (hb : ((b &&& m) == b) = true) :
    (((a ||| b) &&& m) == (a ||| b)) = true := by
  simp only [beq_iff_eq] at ha hb ⊢
  have ha := congrArg UInt32.toBitVec ha
  have hb := congrArg UInt32.toBitVec hb
  apply UInt32.eq_of_toBitVec_eq
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or] at ha hb ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have ha := congrArg (·.getLsbD i) ha
  have hb := congrArg (·.getLsbD i) hb
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at ha hb ⊢
  revert ha hb
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases m.toBitVec.getLsbD i <;> decide

/-- The table entry at `p`, with its flags word. -/
structure StoreEntryIs (s : ArmState) (p vm len host : BitVec 64) (flags : BitVec 32) : Prop
    extends EntryIs s p vm len host where
  flags : read_mem_bytes 4 (p + 24#64) s = flags

/-- Where the loop is after one entry. -/
def StoreStep (base : BitVec 64) (i : Nat) (s : ArmState) (vm host : BitVec 64) : Verdict → Prop
  | .hit => ∃ t, Cur base loopMask s (i + 37) t ∧ r (.GPR xTmp1) t = host + (r (.GPR xWin0) s - vm)
  | .cow => ∃ t, Cur base loopMask s (i + 41) t
  | .refuse => ∃ t, Cur base loopMask s (i + 30) t
  | .next => ∃ t, Cur base loopMask s i t ∧ r (.GPR xCallDepth) t = r (.GPR xCallDepth) s + 32#64

/-- **One entry of the store walk.** The host follows `verdict`. -/
theorem storeIter (base : BitVec 64) (i : Nat) (s : ArmState) (hpc : r .PC s = wordAddr base i)
    (herr : r .ERR s = .None) (hw : HasWords base i s storeLoopWords)
    {vm len host : BitVec 64} {fl : BitVec 32} {after : Option (BitVec 64)}
    (hin : (r (.GPR xCallDepth) s).toNat + 32 ≤ (r (.GPR xFrameTop) s).toNat)
    (he : StoreEntryIs s (r (.GPR xCallDepth) s) vm len host fl)
    (ha : match after with
      | none => (r (.GPR xFrameTop) s).toNat = (r (.GPR xCallDepth) s).toNat + 32
      | some a => (r (.GPR xCallDepth) s).toNat + 32 < (r (.GPR xFrameTop) s).toNat ∧
          read_mem_bytes 8 (r (.GPR xCallDepth) s + 32#64) s = a) :
    StoreStep base i s vm host (verdict vm len (r (.GPR xWin0) s) (r (.GPR xWin1) s) fl after) := by
  generalize hv : r (.GPR xWin0) s = v
  generalize hn : r (.GPR xWin1) s = n
  have hp32 : (r (.GPR xCallDepth) s + 32#64).toNat = (r (.GPR xCallDepth) s).toNat + 32 :=
    Arm64HostOracle.add_toNat (i := 32) (by have := (r (.GPR xFrameTop) s).isLt; omega)
  -- reads of the table from any later point
  have rd : ∀ {m : UInt32} {j : Nat} {t : ArmState}, Cur base m s j t → ∀ (k : Nat) (a : BitVec 64),
      k < 2 ^ 64 → read_mem_bytes k a t = read_mem_bytes k a s := fun c k a hk =>
    Arm64HostOracle.read_congr hk (fun _ _ => congrFun c.frame.mem_eq_of_pure _)
  obtain ⟨s1, c1, g1, _, q1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_cmpReg64 _ (wordAddr base i) xCallDepth xFrameTop (by decide) (by decide))
    ⟨hpc, hw 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have cs1 : ConditionHolds Cond.cs s1 = false :=
    (q1 .ge (by decide)).trans (decide_eq_false (Nat.not_le.mpr (show (r (.GPR xCallDepth) s).toNat <
      (r (.GPR xFrameTop) s).toNat by omega)))
  obtain ⟨s2, c2, g2, _⟩ := c1.step (j := i + 2) (stepSpec_bcond _ (wordAddr base (i + 1)) Cond.cs _)
    ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => by
      rw [hu, cs1, ite_eq_right (by decide)]; exact wordAddr_succ _ _)
  obtain ⟨s3, c3, g3, _, d3, l3⟩ := c2.step (j := i + 3)
    (stepSpec_ldp64Signed _ (wordAddr base (i + 2)) xTmp2 xTmp3 xCallDepth 0#7 (by decide) (by decide) (by decide))
    ⟨c2.pc, c2.fetch (hw 2 (by decide)), fun h => absurd h (by decide)⟩
    (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [c2.frame.gpr xCallDepth (by decide), rd c2 _ _ (by decide),
    show (BitVec.signExtend 64 0#7 <<< 3 : BitVec 64) = 0#64 by decide, BitVec.add_zero, he.pair] at d3 l3
  have d3' : r (.GPR xTmp2) s3 = vm := d3.trans (pair_lo len vm)
  have l3' : r (.GPR xTmp3) s3 = len := l3.trans (pair_hi len vm)
  obtain ⟨s4, c4, g4, _, e4, _, f4⟩ := c3.step (j := i + 4)
    (stepSpec_subsReg64 _ (wordAddr base (i + 3)) xTmp1 xWin0 xTmp2 (by decide) (by decide) (by decide))
    ⟨c3.pc, c3.fetch (hw 3 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [c3.frame.gpr xWin0 (by decide), d3', hv] at e4 f4
  -- the probe registers never include the cursor
  have x19 : ∀ {m : UInt32} {j : Nat} {t : ArmState}, Cur base m s j t → ((m &&& probeMask) == m) = true →
      r (.GPR xCallDepth) t = r (.GPR xCallDepth) s := fun c hm => (c.widen hm).frame.gpr _ (by decide)
  -- word 28 advances the cursor
  have next : ∀ {m : UInt32} {t : ArmState}, Cur base m s (i + 28) t → ((m &&& probeMask) == m) = true →
      StoreStep base i s vm host .next := by
    intro m t c hm
    have hx := x19 c hm
    have c := c.widen hm
    obtain ⟨u1, k1, _, _, a1⟩ := c.step (j := i + 29)
      (stepSpec_addImm64 _ (wordAddr base (i + 28)) xCallDepth xCallDepth 32#12 (by decide))
      ⟨c.pc, c.fetch (hw 28 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    obtain ⟨u2, k2, j2, _⟩ := k1.step (j := i) (stepSpec_b _ (wordAddr base (i + 29)) _)
      ⟨k1.pc, k1.fetch (hw 29 (by decide))⟩ (fun u hu => by
        rw [hu]
        have h := Arm64CoreSpecs.wordAddr_add_imm26 base (i + 29) i (by omega) (by omega)
        rwa [show ((i : Nat) : Int) - ((i + 29 : Nat) : Int) = -29 by omega] at h)
    refine ⟨u2, k2.widen (by decide), ?_⟩
    rw [j2.gpr _ (by decide), a1, hx]
    rfl
  -- the flags word, at word `j`, shifted right by `sh`
  have flagsAt : ∀ {m : UInt32} {t : ArmState} (j sh : Nat), Cur base m s (i + j) t →
      ((m &&& probeMask) == m) = true → sh + 2 ≤ 64 →
      fetch_inst (wordAddr base (i + j)) s = some (encodeLdr32 xTmp3 xCallDepth 6#12) →
      fetch_inst (wordAddr base (i + j + 1)) s = some (encodeUbfx64 xTmp3 xTmp3 sh 2) →
      ∃ u, Cur base probeMask s (i + j + 2) u ∧ Arm64Frame defaultZoneMap (regBit 15) 0 t u ∧
        r (.GPR xTmp3) u = (BitVecBridges.evalUbfx64 (UInt64.ofBitVec (BitVec.setWidth 64 fl)) sh 2).toBitVec := by
    intro m t j sh c hm hsh w0 w1
    have hx := x19 c hm
    obtain ⟨u1, k1, f1, _, a1⟩ := c.step (j := i + j + 1)
      (stepSpec_ldr32 _ (wordAddr base (i + j)) xTmp3 xCallDepth 6#12 (by decide) (by decide))
      ⟨c.pc, c.fetch w0⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [hx, rd c _ _ (by decide), show (BitVec.zeroExtend 64 6#12 <<< 2 : BitVec 64) = 24#64 by decide, he.flags] at a1
    obtain ⟨u2, k2, f2, _, a2⟩ := k1.step (j := i + j + 2)
      (stepSpec_ubfx64 _ (wordAddr base (i + j + 1)) xTmp3 xTmp3 sh 2 (by decide) (by decide) hsh (by decide) (by decide))
      ⟨k1.pc, k1.fetch w1⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [a1] at a2
    have hm' := mask_or (mask_or hm (b := regBit xTmp3.toNat) (by decide)) (b := regBit xTmp3.toNat) (by decide)
    exact ⟨u2, k2.widen hm', (f1.trans f2).weaken (by decide) (by decide), a2⟩
  have b4 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 4)) Cond.cc 24#19
  have cc4 : ConditionHolds Cond.cc s4 = !decide (vm.toNat ≤ v.toNat) := by
    rw [IndexedWinGuard.condHolds_cc_eq_not_cs, f4]
  by_cases h1 : vm.toNat ≤ v.toNat
  case neg =>
    obtain ⟨s5, c5, _⟩ := c4.step (j := i + 28) b4 ⟨c4.pc, c4.fetch (hw 4 (by decide))⟩ (fun u hu => by
      rw [hu, cc4, decide_eq_false h1]; exact branch19 base (i + 4) 24 (by decide))
    unfold verdict
    rw [ite_eq_left (Nat.not_le.mp h1)]
    exact next c5 (by decide)
  have h1' : ¬ v.toNat < vm.toNat := Nat.not_lt.mpr h1
  obtain ⟨s5, c5, g5, _⟩ := c4.step (j := i + 5) b4 ⟨c4.pc, c4.fetch (hw 4 (by decide))⟩ (fun u hu => by
    rw [hu, cc4, decide_eq_true h1]; exact wordAddr_succ _ _)
  have t5 : r (.GPR xTmp1) s5 = v - vm := (g5.gpr _ (by decide)).trans e4
  have l5 : r (.GPR xTmp3) s5 = len := (g5.gpr _ (by decide)).trans ((g4.gpr _ (by decide)).trans l3')
  -- words 19 to 27: a store past the entry's length
  have grow : ∀ {m : UInt32} {t : ArmState}, Cur base m s (i + 19) t → ((m &&& probeMask) == m) = true →
      ¬ InRegion vm len v n → StoreStep base i s vm host (verdict vm len v n fl after) := by
    intro m t c hm hout
    unfold verdict
    rw [ite_eq_right h1', ite_eq_right hout]
    obtain ⟨u2, k2, _, a2⟩ := flagsAt 19 1 c hm (by decide) (hw 19 (by decide)) (hw 20 (by decide))
    have b21 := stepSpec_cbz64 defaultZoneMap (wordAddr base (i + 21)) xTmp3 7#19 (by decide)
    by_cases hz : fl &&& 6 = 0
    · rw [ite_eq_left hz]
      obtain ⟨u3, k3, _⟩ := k2.step (j := i + 28) b21 ⟨k2.pc, k2.fetch (hw 21 (by decide))⟩ (fun u hu => by
        rw [hu, a2, ite_eq_left ((ubfx_grow fl).mpr hz)]; exact branch19 base (i + 21) 7 (by decide))
      exact next k3 (by decide)
    rw [ite_eq_right hz]
    obtain ⟨u3, k3, _⟩ := k2.step (j := i + 22) b21 ⟨k2.pc, k2.fetch (hw 21 (by decide))⟩ (fun u hu => by
      rw [hu, a2, ite_eq_right (fun h => hz ((ubfx_grow fl).mp h))]; exact wordAddr_succ _ _)
    obtain ⟨u4, k4, f4', _, a4⟩ := k3.step (j := i + 23)
      (stepSpec_addImm64 _ (wordAddr base (i + 22)) xTmp2 xCallDepth 32#12 (by decide))
      ⟨k3.pc, k3.fetch (hw 22 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [x19 k3 (by decide), show (BitVec.zeroExtend 64 32#12 : BitVec 64) = 32#64 by decide] at a4
    obtain ⟨u5, k5, f5', _, q5⟩ := k4.step (j := i + 24)
      (stepSpec_cmpReg64 _ (wordAddr base (i + 23)) xTmp2 xFrameTop (by decide) (by decide))
      ⟨k4.pc, k4.fetch (hw 23 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have cs5 : ConditionHolds Cond.cs u5 = decide ((r (.GPR xFrameTop) s).toNat ≤ (r (.GPR xCallDepth) s).toNat + 32) := by
      have h := q5 .ge (by decide)
      rw [a4, k4.frame.gpr xFrameTop (by decide)] at h
      refine h.trans ?_
      show decide ((r (.GPR xFrameTop) s).toNat ≤ (r (.GPR xCallDepth) s + 32#64).toNat) = _
      rw [hp32]
    have b24 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 24)) Cond.cs 17#19
    cases after with
    | none =>
      obtain ⟨u6, k6, _⟩ := k5.step (j := i + 41) b24 ⟨k5.pc, k5.fetch (hw 24 (by decide))⟩ (fun u hu => by
        rw [hu, cs5, decide_eq_true (by simp only at ha; omega)]; exact branch19 base (i + 24) 17 (by decide))
      exact ⟨u6, k6.widen (by decide)⟩
    | some a =>
      obtain ⟨hlt, hrd⟩ := ha
      obtain ⟨u6, k6, f6', _⟩ := k5.step (j := i + 25) b24 ⟨k5.pc, k5.fetch (hw 24 (by decide))⟩ (fun u hu => by
        rw [hu, cs5, decide_eq_false (by omega)]; exact wordAddr_succ _ _)
      obtain ⟨u7, k7, f7', _, a7⟩ := k6.step (j := i + 26)
        (stepSpec_ldr64 _ (wordAddr base (i + 25)) xTmp2 xTmp2 0#12 (by decide) (by decide))
        ⟨k6.pc, k6.fetch (hw 25 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
      rw [(f5'.trans f6').gpr xTmp2 (by decide), a4, rd k6 _ _ (by decide),
        show (BitVec.zeroExtend 64 0#12 <<< 3 : BitVec 64) = 0#64 by decide, BitVec.add_zero, hrd] at a7
      obtain ⟨u8, k8, _, _, q8⟩ := k7.step (j := i + 27)
        (stepSpec_cmpReg64 _ (wordAddr base (i + 26)) xWin0 xTmp2 (by decide) (by decide))
        ⟨k7.pc, k7.fetch (hw 26 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
      have cc8 : ConditionHolds Cond.cc u8 = decide (v.toNat < a.toNat) := by
        have h := q8 .lt (by decide)
        rw [a7, k7.frame.gpr xWin0 (by decide), hv] at h
        exact h
      have b27 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 27)) Cond.cc 14#19
      by_cases hva : v.toNat < a.toNat
      · obtain ⟨u9, k9, _⟩ := k8.step (j := i + 41) b27 ⟨k8.pc, k8.fetch (hw 27 (by decide))⟩ (fun u hu => by
          rw [hu, cc8, decide_eq_true hva]; exact branch19 base (i + 27) 14 (by decide))
        simp only [hva, ↓reduceIte]
        exact ⟨u9, k9.widen (by decide)⟩
      · obtain ⟨u9, k9, _⟩ := k8.step (j := i + 28) b27 ⟨k8.pc, k8.fetch (hw 27 (by decide))⟩ (fun u hu => by
          rw [hu, cc8, decide_eq_false hva]; exact wordAddr_succ _ _)
        simp only [hva, ↓reduceIte]
        exact next k9 (by decide)
  obtain ⟨s6, c6, g6, _, e6, _, f6⟩ := c5.step (j := i + 6)
    (stepSpec_subsReg64 _ (wordAddr base (i + 5)) xTmp3 xTmp3 xTmp1 (by decide) (by decide) (by decide))
    ⟨c5.pc, c5.fetch (hw 5 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [l5, t5] at e6 f6
  have b6 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 6)) Cond.cc 13#19
  have cc6 : ConditionHolds Cond.cc s6 = !decide ((v - vm).toNat ≤ len.toNat) := by
    rw [IndexedWinGuard.condHolds_cc_eq_not_cs, f6]
  by_cases h2 : (v - vm).toNat ≤ len.toNat
  case neg =>
    obtain ⟨s7, c7, _⟩ := c6.step (j := i + 19) b6 ⟨c6.pc, c6.fetch (hw 6 (by decide))⟩ (fun u hu => by
      rw [hu, cc6, decide_eq_false h2]; exact branch19 base (i + 6) 13 (by decide))
    exact grow c7 (by decide) (fun h => h2 h.2.1)
  obtain ⟨s7, c7, g7, _⟩ := c6.step (j := i + 7) b6 ⟨c6.pc, c6.fetch (hw 6 (by decide))⟩ (fun u hu => by
    rw [hu, cc6, decide_eq_true h2]; exact wordAddr_succ _ _)
  obtain ⟨s8, c8, g8, _, q8⟩ := c7.step (j := i + 8)
    (stepSpec_cmpReg64 _ (wordAddr base (i + 7)) xTmp3 xWin1 (by decide) (by decide))
    ⟨c7.pc, c7.fetch (hw 7 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have cc8 : ConditionHolds Cond.cc s8 = decide ((len - (v - vm)).toNat < n.toNat) := by
    have h := q8 .lt (by decide)
    rw [g7.gpr _ (by decide), e6, c7.frame.gpr xWin1 (by decide), hn] at h
    exact h
  have b8 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 8)) Cond.cc 11#19
  by_cases h3 : n.toNat ≤ (len - (v - vm)).toNat
  case neg =>
    obtain ⟨s9, c9, _⟩ := c8.step (j := i + 19) b8 ⟨c8.pc, c8.fetch (hw 8 (by decide))⟩ (fun u hu => by
      rw [hu, cc8, decide_eq_true (Nat.not_le.mp h3)]; exact branch19 base (i + 8) 11 (by decide))
    exact grow c9 (by decide) (fun h => h3 h.2.2)
  obtain ⟨s9, c9, g9, _⟩ := c8.step (j := i + 9) b8 ⟨c8.pc, c8.fetch (hw 8 (by decide))⟩ (fun u hu => by
    rw [hu, cc8, decide_eq_false (Nat.not_lt.mpr h3)]; exact wordAddr_succ _ _)
  have t9 : r (.GPR xTmp1) s9 = v - vm := ((g6.trans (g7.trans (g8.trans g9))).gpr _ (by decide)).trans t5
  -- in bounds: dispatch on the permission bits
  unfold verdict
  rw [ite_eq_right h1', ite_eq_left ⟨h1, h2, h3⟩]
  obtain ⟨u1, k1, j1, a1⟩ := flagsAt 9 0 c9 (by decide) (by decide) (hw 9 (by decide)) (hw 10 (by decide))
  have isBits : ∀ (t : ArmState) (k : Nat), k < 4 → r (.GPR xTmp3) t = r (.GPR xTmp3) u1 →
      evalJcc64 .eq (UInt64.ofBitVec (r (.GPR xTmp3) t)) (UInt64.ofBitVec (BitVec.ofNat 64 k)) =
        decide (fl &&& 3 = BitVec.ofNat 32 k) := by
    intro t k hk ht
    rw [ht, a1]
    by_cases h : fl &&& 3 = BitVec.ofNat 32 k
    · rw [(ubfx_low fl k hk).mpr h, decide_eq_true h]; simp [evalJcc64]
    · rw [decide_eq_false h]
      have := fun hc => h ((ubfx_low fl k hk).mp hc)
      simp only [evalJcc64, beq_eq_false_iff_ne, ne_eq]
      exact fun hc => this (congrArg UInt64.toBitVec hc)
  obtain ⟨u2, k2, j2, _, q2⟩ := k1.step (j := i + 12)
    (stepSpec_cmpImm64 _ (wordAddr base (i + 11)) xTmp3 1#12)
    ⟨k1.pc, k1.fetch (hw 11 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have z2 : ConditionHolds Cond.eq u2 = decide (fl &&& 3 = 1) := (q2 .eq (by decide)).trans (isBits u1 1 (by decide) rfl)
  have b12 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 12)) Cond.eq 4#19
  by_cases p1 : fl &&& 3 = 1
  · rw [ite_eq_left p1]
    obtain ⟨u3, k3, j3, _⟩ := k2.step (j := i + 16) b12 ⟨k2.pc, k2.fetch (hw 12 (by decide))⟩ (fun u hu => by
      rw [hu, z2, decide_eq_true p1]; exact branch19 base (i + 12) 4 (by decide))
    obtain ⟨u4, k4, j4, _, a4⟩ := k3.step (j := i + 17)
      (stepSpec_ldr64 _ (wordAddr base (i + 16)) xTmp2 xCallDepth 2#12 (by decide) (by decide))
      ⟨k3.pc, k3.fetch (hw 16 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [x19 k3 (by decide), rd k3 _ _ (by decide),
      show (BitVec.zeroExtend 64 2#12 <<< 3 : BitVec 64) = 16#64 by decide, he.host] at a4
    obtain ⟨u5, k5, _, _, a5⟩ := k4.step (j := i + 18)
      (stepSpec_addReg64 _ (wordAddr base (i + 17)) xTmp1 xTmp2 xTmp1 (by decide) (by decide) (by decide))
      ⟨k4.pc, k4.fetch (hw 17 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [a4, (j1.trans (j2.trans (j3.trans j4))).gpr xTmp1 (by decide), t9] at a5
    obtain ⟨u6, k6, j6, _⟩ := k5.step (j := i + 37) (stepSpec_b _ (wordAddr base (i + 18)) 19#26)
      ⟨k5.pc, k5.fetch (hw 18 (by decide))⟩ (fun u hu => hu.trans (branch26 base (i + 18) 19 (by decide)))
    exact ⟨u6, k6.widen (by decide), by rw [hv]; exact (j6.gpr _ (by decide)).trans a5⟩
  rw [ite_eq_right p1]
  obtain ⟨u3, k3, j3, _⟩ := k2.step (j := i + 13) b12 ⟨k2.pc, k2.fetch (hw 12 (by decide))⟩ (fun u hu => by
    rw [hu, z2, decide_eq_false p1]; exact wordAddr_succ _ _)
  obtain ⟨u4, k4, _, _, q4⟩ := k3.step (j := i + 14)
    (stepSpec_cmpImm64 _ (wordAddr base (i + 13)) xTmp3 2#12)
    ⟨k3.pc, k3.fetch (hw 13 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have z4 : ConditionHolds Cond.eq u4 = decide (fl &&& 3 = 2) :=
    (q4 .eq (by decide)).trans (isBits u3 2 (by decide) ((j2.trans j3).gpr _ (by decide)))
  have b14 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 14)) Cond.eq 27#19
  by_cases p2 : fl &&& 3 = 2
  · rw [ite_eq_left p2]
    obtain ⟨u5, k5, _⟩ := k4.step (j := i + 41) b14 ⟨k4.pc, k4.fetch (hw 14 (by decide))⟩ (fun u hu => by
      rw [hu, z4, decide_eq_true p2]; exact branch19 base (i + 14) 27 (by decide))
    exact ⟨u5, k5.widen (by decide)⟩
  rw [ite_eq_right p2]
  obtain ⟨u5, k5, _⟩ := k4.step (j := i + 15) b14 ⟨k4.pc, k4.fetch (hw 14 (by decide))⟩ (fun u hu => by
    rw [hu, z4, decide_eq_false p2]; exact wordAddr_succ _ _)
  obtain ⟨u6, k6, _⟩ := k5.step (j := i + 30) (stepSpec_b _ (wordAddr base (i + 15)) 15#26)
    ⟨k5.pc, k5.fetch (hw 15 (by decide))⟩ (fun u hu => hu.trans (branch26 base (i + 15) 15 (by decide)))
  exact ⟨u6, k6.widen (by decide)⟩

#trjitt_verify_axioms storeIter

end Trjitt.Backend.Arm64SlowMem
