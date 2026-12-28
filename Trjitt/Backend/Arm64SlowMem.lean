import Trjitt.Backend.Arm64HostOracle
import Trjitt.Backend.Arm64IndexedWinGuard
import Trjitt.Backend.Arm64CoreSpecs

/-!
# The ARM64 slow-path memory helper

`emitSlowMemHelperToBuf` translates a guest address by probing the flat regions in turn and then
walking the ext-region table. This file runs its pieces under LNSym. `probe` is the ten-word
region probe the helper emits for input, heap and stack: it falls through on a miss, and on a
hit it leaves the host address in `xTmp1` and branches out.
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase

/-! ## Threading single instructions -/

/-- `t` was reached from `s` inside straight code: it is at word `i`, and only the registers in
    `m` changed. -/
structure Cur (base : BitVec 64) (m : UInt32) (s : ArmState) (i : Nat) (t : ArmState) : Prop where
  pc    : r .PC t = wordAddr base i
  frame : Arm64Frame defaultZoneMap m 0 s t
  run   : ∃ k, StepN arm64HostMachine k s t

theorem Cur.start {base : BitVec 64} {s : ArmState} {i : Nat} (hpc : r .PC s = wordAddr base i)
    (herr : r .ERR s = .None) : Cur base 0 s i s :=
  ⟨hpc, .refl _ _ herr, 0, .zero _⟩

/-- Fetching sees only the program, which no step in the footprint changes. -/
theorem Cur.fetch {base : BitVec 64} {m : UInt32} {s t : ArmState} {i j : Nat} {op : BitVec 32}
    (h : Cur base m s i t) (hf : fetch_inst (wordAddr base j) s = some op) :
    fetch_inst (wordAddr base j) t = some op := by
  unfold fetch_inst at hf ⊢
  rw [h.frame.prog]
  exact hf

/-- One more instruction. -/
theorem Cur.step {base : BitVec 64} {m m' : UInt32} {s t : ArmState} {i j : Nat}
    {Pre : ArmState → Prop} {Post : ArmState → ArmState → Prop} (h : Cur base m s i t)
    (spec : Arm64StepSpec stepi_arm64_ext defaultZoneMap 1 m' 0 Pre Post) (hpre : Pre t)
    (hpc : ∀ u, Post t u → r .PC u = wordAddr base j) :
    ∃ u, Cur base (m ||| m') s j u ∧ Arm64Frame defaultZoneMap m' 0 t u ∧ Post t u := by
  obtain ⟨hf, hp⟩ := spec.sound t h.frame.err hpre
  obtain ⟨k, hk⟩ := h.run
  exact ⟨_, ⟨hpc _ hp, h.frame.trans hf, k + 1, hk.trans (stepN_arm64HostMachine_of_runSteps 1 t)⟩, hf, hp⟩

/-- A conditional or unconditional branch reaches word `j`. -/
theorem branch19 (base : BitVec 64) (i d : Nat) (hd : d < 2 ^ 18) :
    wordAddr base i + BitVec.signExtend 64 (BitVec.ofNat 19 d ++ 0b00#2) = wordAddr base (i + d) := by
  have h := Arm64CoreSpecs.wordAddr_add_imm19 base i (i + d) (by omega) (by omega)
  rwa [show ((i + d : Nat) : Int) - (i : Int) = (d : Int) by omega, BitVec.ofInt_natCast] at h

theorem branch26 (base : BitVec 64) (i d : Nat) (hd : d < 2 ^ 25) :
    wordAddr base i + BitVec.signExtend 64 (BitVec.ofInt 26 (Int.ofNat d) ++ 0b00#2) =
      wordAddr base (i + d) := by
  have h := Arm64CoreSpecs.wordAddr_add_imm26 base i (i + d) (by omega) (by omega)
  rwa [show ((i + d : Nat) : Int) - (i : Int) = Int.ofNat d by simp; omega] at h

/-! ## The region probe -/

theorem pair_lo (hi lo : BitVec 64) :
    BitVec.extractLsb' 0 64 ((hi ++ lo).cast (by decide : 64 + 64 = 16 * 8)) = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  simp only [hj, Nat.zero_add, decide_true, Bool.true_and, ↓reduceIte]

theorem pair_hi (hi lo : BitVec 64) :
    BitVec.extractLsb' 64 64 ((hi ++ lo).cast (by decide : 64 + 64 = 16 * 8)) = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ 64 + j < 64 := by omega
  have h2 : 64 + j - 64 = j := by omega
  simp only [hj, h1, h2, decide_true, Bool.true_and, ↓reduceIte]

/-- The nine words every probe ends with. `xTmp1` holds the region's guest base on entry; the host
    pointer and length are the context pair `pair7`. -/
def tailWords (pair7 : BitVec 7) (toOk : Nat) : List (BitVec 32) :=
  [encodeSubsReg64 xTmp1 xWin0 xTmp1, encodeBcond Cond.cc 8#19,
   encodeLdp64Signed xTmp2 xTmp3 xCtx pair7, encodeSubsReg64 xTmp3 xTmp3 xTmp1,
   encodeBcond Cond.cc 5#19, encodeCmpReg64 xTmp3 xWin1, encodeBcond Cond.cc 3#19,
   encodeAddReg64 xTmp1 xTmp2 xTmp1, encodeB (BitVec.ofInt 26 (Int.ofNat (toOk + 1)))]

/-- The ten words of `emitFixedProbe`: is `[xWin0, xWin0 + xWin1)` inside the region whose guest
    base is `hi <<< 32`? -/
def probeWords (hi : BitVec 16) (pair7 : BitVec 7) (toOk : Nat) : List (BitVec 32) :=
  encodeMovz64 xTmp1 hi 2#2 :: tailWords pair7 toOk

/-- The rodata probe loads its base from `ctx.rodata_vaddr`, or uses 0 where rodata is low. -/
def rodataWords (ver : Version) (pair7 : BitVec 7) (toOk : Nat) : List (BitVec 32) :=
  (if ver.lowerRodataVaddr then encodeMovz64 xTmp1 0#16 0#2 else encodeLdr64 xTmp1 xCtx 21#12) ::
    tailWords pair7 toOk

/-- Registers the probe may write: `x13`, `x14`, `x15` and the flags. -/
def probeMask : UInt32 := regBit 13 ||| regBit 14 ||| regBit 15 ||| flagsBit

/-- The guest range `[v, v + n)` lies in the region `[b, b + len)`, without wrapping. -/
def InRegion (b len v n : BitVec 64) : Prop :=
  b.toNat ≤ v.toNat ∧ (v - b).toNat ≤ len.toNat ∧ n.toNat ≤ (len - (v - b)).toNat

theorem Cur.widen {base : BitVec 64} {m m' : UInt32} {s t : ArmState} {i : Nat}
    (h : Cur base m s i t) (hm : ((m &&& m') == m) = true) : Cur base m' s i t :=
  ⟨h.pc, h.frame.weaken hm (by decide), h.run⟩

/-- **The probe decides `InRegion`.** Entered at word `i + 1` with the region base in `xTmp1`, the
    nine-word tail reaches word `i + 10` on a miss. On a hit it reaches the word `toOk` past the
    end of the probe with the host address in `xTmp1`. -/
theorem probe_tail (base : BitVec 64) (i : Nat) (pair7 : BitVec 7) (toOk : Nat)
    (hTo : toOk + 1 < 2 ^ 25) (s s1 : ArmState)
    {b ptr len : BitVec 64} (c1 : Cur base (regBit 13) s (i + 1) s1)
    (e1' : r (.GPR xTmp1) s1 = b)
    {w0 : BitVec 32} (hw : ∀ k (hk : k < 10), 1 ≤ k → fetch_inst (wordAddr base (i + k)) s =
      some ((w0 :: tailWords pair7 toOk)[k]'hk))
    (hpair : read_mem_bytes 16 (r (.GPR xCtx) s + ((BitVec.signExtend 64 pair7) <<< 3)) s =
      (len ++ ptr).cast (by decide)) :
    let v := r (.GPR xWin0) s
    let n := r (.GPR xWin1) s
    (InRegion b len v n → ∃ t, Cur base probeMask s (i + 10 + toOk) t ∧
      r (.GPR xTmp1) t = ptr + (v - b)) ∧
    (¬ InRegion b len v n → ∃ t, Cur base probeMask s (i + 10) t) := by
  intro v n
  obtain ⟨s2, c2, _, _, e2, _, f2⟩ := c1.step (j := i + 2)
    (stepSpec_subsReg64 _ (wordAddr base (i + 1)) xTmp1 xWin0 xTmp1 (by decide) (by decide) (by decide))
    ⟨c1.pc, c1.fetch (hw 1 (by decide) (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have v1 : r (.GPR xWin0) s1 = v := c1.frame.gpr _ (by decide)
  rw [v1, e1'] at e2 f2
  have b2 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 2)) Cond.cc 8#19
  have cc2 : ConditionHolds Cond.cc s2 = !decide (b.toNat ≤ v.toNat) := by
    rw [IndexedWinGuard.condHolds_cc_eq_not_cs, f2]
  by_cases h1 : b.toNat ≤ v.toNat
  case neg =>
    refine ⟨fun h => absurd h.1 h1, fun _ => ?_⟩
    obtain ⟨s3, c3, _⟩ := c2.step (j := i + 10) b2 ⟨c2.pc, c2.fetch (hw 2 (by decide) (by decide))⟩ (fun u hu => by
      rw [hu, cc2, decide_eq_false h1]
      exact branch19 base (i + 2) 8 (by decide))
    exact ⟨s3, c3.widen (by decide)⟩
  obtain ⟨s3, c3, g3, _⟩ := c2.step (j := i + 3) b2 ⟨c2.pc, c2.fetch (hw 2 (by decide) (by decide))⟩ (fun u hu => by
    rw [hu, cc2, decide_eq_true h1]
    exact wordAddr_succ _ _)
  have m3 : s3.mem = s.mem := c3.frame.mem_eq_of_pure
  obtain ⟨s4, c4, g4, _, d4, l4⟩ := c3.step (j := i + 4)
    (stepSpec_ldp64Signed _ (wordAddr base (i + 3)) xTmp2 xTmp3 xCtx pair7 (by decide) (by decide) (by decide))
    ⟨c3.pc, c3.fetch (hw 3 (by decide) (by decide)), fun h => absurd h (by decide)⟩
    (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have x3 : r (.GPR xCtx) s3 = r (.GPR xCtx) s := c3.frame.gpr _ (by decide)
  rw [x3, Arm64HostOracle.read_congr (by decide) (fun k _ => congrFun m3 _), hpair] at d4 l4
  have d4' : r (.GPR xTmp2) s4 = ptr := d4.trans (pair_lo len ptr)
  have l4' : r (.GPR xTmp3) s4 = len := l4.trans (pair_hi len ptr)
  have t4 : r (.GPR xTmp1) s4 = v - b :=
    (g4.gpr _ (by decide)).trans ((g3.gpr _ (by decide)).trans e2)
  obtain ⟨s5, c5, g5, _, e5, _, f5⟩ := c4.step (j := i + 5)
    (stepSpec_subsReg64 _ (wordAddr base (i + 4)) xTmp3 xTmp3 xTmp1 (by decide) (by decide) (by decide))
    ⟨c4.pc, c4.fetch (hw 4 (by decide) (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [l4', t4] at e5 f5
  have b5 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 5)) Cond.cc 5#19
  have cc5 : ConditionHolds Cond.cc s5 = !decide ((v - b).toNat ≤ len.toNat) := by
    rw [IndexedWinGuard.condHolds_cc_eq_not_cs, f5]
  by_cases h2 : (v - b).toNat ≤ len.toNat
  case neg =>
    refine ⟨fun h => absurd h.2.1 h2, fun _ => ?_⟩
    obtain ⟨s6, c6, _⟩ := c5.step (j := i + 10) b5 ⟨c5.pc, c5.fetch (hw 5 (by decide) (by decide))⟩ (fun u hu => by
      rw [hu, cc5, decide_eq_false h2]
      exact branch19 base (i + 5) 5 (by decide))
    exact ⟨s6, c6.widen (by decide)⟩
  obtain ⟨s6, c6, g6, _⟩ := c5.step (j := i + 6) b5 ⟨c5.pc, c5.fetch (hw 5 (by decide) (by decide))⟩ (fun u hu => by
    rw [hu, cc5, decide_eq_true h2]
    exact wordAddr_succ _ _)
  obtain ⟨s7, c7, g7, _, q7⟩ := c6.step (j := i + 7)
    (stepSpec_cmpReg64 _ (wordAddr base (i + 6)) xTmp3 xWin1 (by decide) (by decide))
    ⟨c6.pc, c6.fetch (hw 6 (by decide) (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have cc7 : ConditionHolds Cond.cc s7 = decide ((len - (v - b)).toNat < n.toNat) := by
    have h := q7 .lt (by decide)
    rw [g6.gpr _ (by decide), e5, c6.frame.gpr xWin1 (by decide)] at h
    exact h
  have b7 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 7)) Cond.cc 3#19
  by_cases h3 : n.toNat ≤ (len - (v - b)).toNat
  case neg =>
    refine ⟨fun h => absurd h.2.2 h3, fun _ => ?_⟩
    obtain ⟨s8, c8, _⟩ := c7.step (j := i + 10) b7 ⟨c7.pc, c7.fetch (hw 7 (by decide) (by decide))⟩ (fun u hu => by
      rw [hu, cc7, decide_eq_true (Nat.not_le.mp h3)]
      exact branch19 base (i + 7) 3 (by decide))
    exact ⟨s8, c8.widen (by decide)⟩
  refine ⟨fun _ => ?_, fun h => absurd ⟨h1, h2, h3⟩ h⟩
  obtain ⟨s8, c8, g8, _⟩ := c7.step (j := i + 8) b7 ⟨c7.pc, c7.fetch (hw 7 (by decide) (by decide))⟩ (fun u hu => by
    rw [hu, cc7, decide_eq_false (Nat.not_lt.mpr h3)]
    exact wordAddr_succ _ _)
  obtain ⟨s9, c9, _, _, e9⟩ := c8.step (j := i + 9)
    (stepSpec_addReg64 _ (wordAddr base (i + 8)) xTmp1 xTmp2 xTmp1 (by decide) (by decide) (by decide))
    ⟨c8.pc, c8.fetch (hw 8 (by decide) (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have k8 := g5.trans (g6.trans (g7.trans g8))
  rw [k8.gpr xTmp2 (by decide), k8.gpr xTmp1 (by decide), d4', t4] at e9
  obtain ⟨s10, c10, g10, _⟩ := c9.step (j := i + 10 + toOk) (stepSpec_b _ (wordAddr base (i + 9)) _)
    ⟨c9.pc, c9.fetch (hw 9 (by decide) (by decide))⟩ (fun u hu => by
      rw [hu, branch26 base (i + 9) (toOk + 1) hTo]
      congr 1; omega)
  exact ⟨s10, c10.widen (by decide), (g10.gpr _ (by decide)).trans e9⟩

/-- A flat-region probe, from its first word. -/
theorem probe (base : BitVec 64) (i : Nat) (hi : BitVec 16) (pair7 : BitVec 7) (toOk : Nat)
    (hTo : toOk + 1 < 2 ^ 25) (s : ArmState) (hpc : r .PC s = wordAddr base i)
    (herr : r .ERR s = .None)
    (hw : ∀ k (hk : k < 10), fetch_inst (wordAddr base (i + k)) s =
      some ((probeWords hi pair7 toOk)[k]'hk))
    {b ptr len : BitVec 64} (hb : BitVec.partInstall 32 16 hi 0#64 = b)
    (hpair : read_mem_bytes 16 (r (.GPR xCtx) s + ((BitVec.signExtend 64 pair7) <<< 3)) s =
      (len ++ ptr).cast (by decide)) :
    let v := r (.GPR xWin0) s
    let n := r (.GPR xWin1) s
    (InRegion b len v n → ∃ t, Cur base probeMask s (i + 10 + toOk) t ∧
      r (.GPR xTmp1) t = ptr + (v - b)) ∧
    (¬ InRegion b len v n → ∃ t, Cur base probeMask s (i + 10) t) := by
  obtain ⟨s1, c1, _, _, e1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_movz64 _ (wordAddr base i) xTmp1 hi 2#2 (by decide))
    ⟨hpc, hw 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  refine probe_tail base i pair7 toOk hTo s s1 (c1.widen (by decide)) (e1.trans hb) (fun k hk _ => hw k hk) hpair

theorem stepSpec_ldr64 (zones : ZoneMap) (addr : BitVec 64) (rt rn : BitVec 5) (imm12 : BitVec 12)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rt.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeLdr64 rt rn imm12))
      (fun s s' => r .PC s' = addr + 4#64 ∧ r (.GPR rt) s' =
        read_mem_bytes 8 (r (.GPR rn) s + (BitVec.zeroExtend 64 imm12 <<< 3)) s) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeLdr64 rt rn imm12)
      ⟨trivial, fun h => absurd (show (3#2 : BitVec 2) = 1#2 from h.1) (by decide)⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, Trjitt.Emit.MemAndCallSim.stepi_encodeLdr64 s addr rt rn imm12 h_rt h_rn herr hpc hf]
    refine ⟨arm64Frame_w_pc_w_gpr zones rt h_rt _ _ herr, r_of_w_same, ?_⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

/-- The rodata probe, for both rodata layouts. -/
theorem probe_rodata (ver : Version) (base : BitVec 64) (i : Nat) (pair7 : BitVec 7) (toOk : Nat)
    (hTo : toOk + 1 < 2 ^ 25) (s : ArmState) (hpc : r .PC s = wordAddr base i)
    (herr : r .ERR s = .None)
    (hw : ∀ k (hk : k < 10), fetch_inst (wordAddr base (i + k)) s =
      some ((rodataWords ver pair7 toOk)[k]'hk))
    {b ptr len : BitVec 64}
    (hb : if ver.lowerRodataVaddr then b = 0#64
          else read_mem_bytes 8 (r (.GPR xCtx) s + 0xA8#64) s = b)
    (hpair : read_mem_bytes 16 (r (.GPR xCtx) s + ((BitVec.signExtend 64 pair7) <<< 3)) s =
      (len ++ ptr).cast (by decide)) :
    let v := r (.GPR xWin0) s
    let n := r (.GPR xWin1) s
    (InRegion b len v n → ∃ t, Cur base probeMask s (i + 10 + toOk) t ∧
      r (.GPR xTmp1) t = ptr + (v - b)) ∧
    (¬ InRegion b len v n → ∃ t, Cur base probeMask s (i + 10) t) := by
  have h0 : ∃ s1, Cur base (regBit 13) s (i + 1) s1 ∧ r (.GPR xTmp1) s1 = b := by
    have w0 := hw 0 (by decide)
    simp only [rodataWords, List.getElem_cons_zero] at w0
    cases hv : ver.lowerRodataVaddr with
    | true =>
      simp only [hv, ↓reduceIte] at w0 hb
      obtain ⟨s1, c1, _, _, e1⟩ := (Cur.start hpc herr).step (j := i + 1)
        (stepSpec_movz64 _ (wordAddr base i) xTmp1 0#16 0#2 (by decide))
        ⟨hpc, w0⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
      exact ⟨s1, c1.widen (by decide), by rw [e1, hb]; decide⟩
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at w0 hb
      obtain ⟨s1, c1, _, _, e1⟩ := (Cur.start hpc herr).step (j := i + 1)
        (stepSpec_ldr64 _ (wordAddr base i) xTmp1 xCtx 21#12 (by decide) (by decide))
        ⟨hpc, w0⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
      rw [show (BitVec.zeroExtend 64 21#12 <<< 3 : BitVec 64) = 0xA8#64 by decide, hb] at e1
      exact ⟨s1, c1.widen (by decide), e1⟩
  obtain ⟨s1, c1, e1⟩ := h0
  refine probe_tail base i pair7 toOk hTo s s1 c1 e1 (fun k hk _ => hw k hk) hpair

/-! ## The overflow guard -/

/-- `CMN Xn, Xm` sets the carry exactly when the sum does not fit in 64 bits. -/
theorem stepSpec_cmnReg64 (zones : ZoneMap) (addr : BitVec 64) (rn rm : BitVec 5)
    (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 flagsBit 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeAddsReg64 31#5 rn rm 0#2 0#6))
      (fun s s' => r .PC s' = addr + 4#64 ∧ ConditionHolds Cond.cs s' =
        decide (2 ^ 64 ≤ (r (.GPR rn) s).toNat + (r (.GPR rm) s).toNat)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeAddsReg64 31#5 rn rm 0#2 0#6)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    have hst : stepi s = write_pstate (AddWithCarry (r (.GPR rn) s) (r (.GPR rm) s) 0#1).snd
        (w .PC (addr + 4#64) s) := by
      rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ herr hpc hf
        (decode_encodeAddsReg64 31#5 rn rm 0#2 0#6)]
      dsimp only [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg]
      have h03 : ¬((0#2 : BitVec 2) = 3#2) := by decide
      rw [ite_eq_right (fun hc => absurd hc h03), ite_eq_right (fun hc => by simp at hc)]
      change write_gpr_zr 64 31#5 (AddWithCarry (read_gpr_zr 64 rn s) (read_gpr_zr 64 rm s <<< 0) 0#1).fst
          (write_pstate (AddWithCarry (read_gpr_zr 64 rn s) (read_gpr_zr 64 rm s <<< 0) 0#1).snd
            (write_pc (read_pc s + 4#64) s)) = _
      simp only [h_rn, h_rm, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        read_gpr_zr, read_gpr, write_gpr_zr, write_pc, read_pc, hpc,
        BitVec.shiftLeft_zero, BitVec.setWidth_eq]
    rw [heq, hst]
    refine ⟨arm64Frame_write_pstate_w_pc zones _ _ herr, ?_, ?_⟩
    · rw [r_pc_write_pstate, r_of_w_same]
    · have hc : ∀ t : ArmState, ConditionHolds Cond.cs t = decide (read_flag .C t = 1#1) := by
        intro t
        have h4 : extractLsb' 1 3 Cond.cs = 0b001#3 := by decide
        have h5 : ¬ (lsb Cond.cs 0 = 1#1) := by decide
        simp only [ConditionHolds, h4, h5, false_and, ↓reduceIte]
      rw [hc, read_flag_C_write_pstate, addWithCarry_add_carry_flag]
      by_cases h : 2 ^ 64 ≤ (r (.GPR rn) s).toNat + (r (.GPR rm) s).toNat <;> simp [h]

/-- The five words after the register pushes: move the address and length into the window
    registers and leave when `address + (length - 1)` overflows. -/
def guardWords (toFail : Nat) : List (BitVec 32) :=
  [encodeMovReg64 xWin0 xTmp1, encodeMovReg64 xWin1 xTmp2, encodeSubImm64 xTmp3 xWin1 1#12,
   encodeAddsReg64 31#5 xWin0 xTmp3, encodeBcond Cond.cs (BitVec.ofInt 19 (Int.ofNat toFail))]

/-- Registers the guard and the probes may write. -/
def lookupMask : UInt32 := probeMask ||| regBit 16 ||| regBit 17

theorem guard (base : BitVec 64) (i toFail : Nat) (hTo : toFail < 2 ^ 18) (s : ArmState)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hw : ∀ k (hk : k < 5), fetch_inst (wordAddr base (i + k)) s = some ((guardWords toFail)[k]'hk)) :
    let v := r (.GPR xTmp1) s
    let n := r (.GPR xTmp2) s
    ∃ t, Cur base lookupMask s
        (if 2 ^ 64 ≤ v.toNat + (n - 1#64).toNat then i + 4 + toFail else i + 5) t ∧
      r (.GPR xWin0) t = v ∧ r (.GPR xWin1) t = n := by
  intro v n
  have c0 := Cur.start hpc herr
  obtain ⟨s1, c1, g1, _, e1⟩ := c0.step (j := i + 1)
    (stepSpec_movReg64 _ (wordAddr base i) xWin0 xTmp1 (by decide) (by decide))
    ⟨hpc, hw 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨s2, c2, g2, _, e2⟩ := c1.step (j := i + 2)
    (stepSpec_movReg64 _ (wordAddr base (i + 1)) xWin1 xTmp2 (by decide) (by decide))
    ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [g1.gpr xTmp2 (by decide)] at e2
  obtain ⟨s3, c3, g3, _, e3⟩ := c2.step (j := i + 3)
    (stepSpec_subImm64 _ (wordAddr base (i + 2)) xTmp3 xWin1 1#12 (by decide))
    ⟨c2.pc, c2.fetch (hw 2 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [e2, show (BitVec.zeroExtend 64 1#12 : BitVec 64) = 1#64 by decide] at e3
  have a3 : r (.GPR xWin0) s3 = v :=
    (g3.gpr _ (by decide)).trans ((g2.gpr _ (by decide)).trans e1)
  have n3 : r (.GPR xWin1) s3 = n := (g3.gpr _ (by decide)).trans e2
  obtain ⟨s4, c4, g4, _, e4⟩ := c3.step (j := i + 4)
    (stepSpec_cmnReg64 _ (wordAddr base (i + 3)) xWin0 xTmp3 (by decide) (by decide))
    ⟨c3.pc, c3.fetch (hw 3 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [a3, e3] at e4
  obtain ⟨s5, c5, g5, _⟩ := c4.step
    (j := if 2 ^ 64 ≤ v.toNat + (n - 1#64).toNat then i + 4 + toFail else i + 5)
    (stepSpec_bcond _ (wordAddr base (i + 4)) Cond.cs _)
    ⟨c4.pc, c4.fetch (hw 4 (by decide))⟩ (fun u hu => by
      rw [hu, e4]
      by_cases h : 2 ^ 64 ≤ v.toNat + (n - 1#64).toNat
      · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]
        exact branch19 base (i + 4) toFail hTo
      · rw [decide_eq_false h, ite_eq_right (by decide), ite_eq_right h]
        exact wordAddr_succ _ _)
  exact ⟨s5, c5.widen (by decide), (g5.gpr _ (by decide)).trans ((g4.gpr _ (by decide)).trans a3),
    (g5.gpr _ (by decide)).trans ((g4.gpr _ (by decide)).trans n3)⟩

#trjitt_verify_axioms stepSpec_cmnReg64
#trjitt_verify_axioms guard
#trjitt_verify_axioms Cur.step
#trjitt_verify_axioms probe_tail
#trjitt_verify_axioms probe
#trjitt_verify_axioms probe_rodata

end Trjitt.Backend.Arm64SlowMem
