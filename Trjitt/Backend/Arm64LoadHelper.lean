import Trjitt.Backend.Arm64Lookup

/-!
# The ARM64 load helper as a call

`loadHelper` runs `emitSlowMemHelperToBuf` for loads from its first word to its `RET`: it saves
the four registers the lookup uses below the stack pointer, looks the address up, restores them and
returns to `x30` with the host address, or 0, in `xTmp1`.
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

/-! ## Sixteen-byte stores -/

theorem read16_write16_same (a : BitVec 64) (v : BitVec (16 * 8)) (s : ArmState)
    (ha : a.toNat + 16 ≤ 2 ^ 64) : read_mem_bytes 16 a (write_mem_bytes 16 a v s) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hadd : (a + BitVec.ofNat 64 (j / 8)).toNat = a.toNat + j / 8 := add_toNat (by omega)
  rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.getLsbD_read_bytes (by omega),
    Memory.write_mem_bytes_eq_mem_write_bytes, Memory.getLsbD_write_bytes ha]
  have hnlt : ¬ a + BitVec.ofNat 64 (j / 8) < a := by rw [BitVec.lt_def, hadd]; omega
  have hnge : ¬ (a + BitVec.ofNat 64 (j / 8)).toNat ≥ a.toNat + 16 := by rw [hadd]; omega
  have hsub : (a + BitVec.ofNat 64 (j / 8) - a).toNat = j / 8 := by
    rw [BitVec.toNat_sub, hadd]; omega
  rw [ite_eq_right hnlt, ite_eq_right hnge, hsub, BitVec.getLsbD_extractLsByte]
  have h1 : j % 8 ≤ 7 := by omega
  have h2 : j / 8 * 8 + j % 8 = j := by omega
  simp [hj, h1, h2]

theorem mem_write16_other (a x : BitVec 64) (v : BitVec (16 * 8)) (s : ArmState)
    (ha : a.toNat + 16 ≤ 2 ^ 64) (hx : x.toNat < a.toNat ∨ a.toNat + 16 ≤ x.toNat) :
    (write_mem_bytes 16 a v s).mem x = s.mem x := by
  rw [Memory.write_mem_bytes_eq_mem_write_bytes]
  dsimp only
  rcases hx with h | h
  · exact Memory.write_bytes_eq_of_le (by omega) ha
  · exact Memory.write_bytes_eq_of_ge (by omega) ha

/-! ## Push and pop -/

/-- `STP a, b, [SP, #-16]!`. -/
theorem push (base : BitVec 64) (i : Nat) (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5)
    (s : ArmState) (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hsp : CheckSPAlignment s)
    (hf : fetch_inst (wordAddr base i) s = some (encodeStp64Pre a b 31#5 (BitVec.ofInt 7 (-2)))) :
    ∃ t, arm64HostMachine.step s t ∧ r .PC t = wordAddr base (i + 1) ∧ r .ERR t = .None ∧
      t.program = s.program ∧ r (.GPR 31#5) t = r (.GPR 31#5) s - 16#64 ∧
      (∀ rn, rn ≠ 31#5 → r (.GPR rn) t = r (.GPR rn) s) ∧
      t.mem = (write_mem_bytes 16 (r (.GPR 31#5) s - 16#64)
        ((r (.GPR b) s ++ r (.GPR a) s).cast (by decide)) s).mem := by
  have hs := stepi_ext_encodeStp64Pre_sp s _ a b _ ha hb hsp herr hpc hf
  have himm : r (.GPR 31#5) s + (BitVec.signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3) =
      r (.GPR 31#5) s - 16#64 := by
    rw [show (BitVec.signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3 : BitVec 64) = -16#64 by decide,
      ← BitVec.sub_eq_add_neg]
  dsimp only at hs
  rw [himm] at hs
  refine ⟨_, hs.symm, r_of_w_same.trans (wordAddr_succ _ _), ?_, ?_, ?_, fun rn hn => ?_, ?_⟩
  · simp [r_of_w_different, r_of_write_mem_bytes, herr]
  · simp only [w_program, write_mem_bytes_program]
  · rw [r_of_w_different (by decide), r_of_w_same]
  · rw [r_of_w_different (by simp), r_of_w_different (by simp [hn]), r_of_write_mem_bytes]
  · rw [ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]

/-- `LDP a, b, [SP], #16`, reading back a pushed pair. -/
theorem pop (base : BitVec 64) (i : Nat) (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5)
    (hab : a ≠ b) (s : ArmState) (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hsp : CheckSPAlignment s)
    (hf : fetch_inst (wordAddr base i) s = some (encodeLdp64Post a b 31#5 2#7))
    {x y : BitVec 64} (hm : read_mem_bytes 16 (r (.GPR 31#5) s) s = (y ++ x).cast (by decide)) :
    ∃ t, arm64HostMachine.step s t ∧ r .PC t = wordAddr base (i + 1) ∧ r .ERR t = .None ∧
      t.program = s.program ∧ r (.GPR 31#5) t = r (.GPR 31#5) s + 16#64 ∧ r (.GPR a) t = x ∧
      r (.GPR b) t = y ∧
      (∀ rn, rn ≠ 31#5 → rn ≠ a → rn ≠ b → r (.GPR rn) t = r (.GPR rn) s) ∧ t.mem = s.mem := by
  have hs := stepi_ext_encodeLdp64Post_sp s _ a b _ ha hb hab hsp herr hpc hf
  dsimp only at hs
  rw [hm, show (BitVec.signExtend 64 2#7 <<< 3 : BitVec 64) = 16#64 by decide, pair_lo, pair_hi] at hs
  refine ⟨_, hs.symm, r_of_w_same.trans (wordAddr_succ _ _), ?_, ?_, ?_, ?_, ?_, fun rn h1 h2 h3 => ?_, ?_⟩
  · simp [r_of_w_different, herr]
  · simp only [w_program]
  · rw [r_of_w_different (by decide), r_of_w_same]
  · rw [r_of_w_different (by simp), r_of_w_different (by simp [ha]), r_of_w_different (by simp [hab]),
      r_of_w_same]
  · rw [r_of_w_different (by simp), r_of_w_different (by simp [hb]), r_of_w_same]
  · rw [r_of_w_different (by simp), r_of_w_different (by simp [h1]), r_of_w_different (by simp [h3]),
      r_of_w_different (by simp [h2])]
  · simp only [ArmState.mem_w_eq_mem]

/-! ## The helper -/

/-- Restore the saved registers and return. -/
def leaveWords : List (BitVec 32) :=
  [encodeLdp64Post xCallDepth xFrameTop 31#5 2#7, encodeLdp64Post xWin0 xWin1 31#5 2#7, encodeRet 30#5]

/-- The miss exit: fault kind, a zero result and the guest address, then leave. -/
def missWords : List (BitVec 32) :=
  [encodeMovz64 xTmp2 (BitVec.ofNat 16 faultKindLoadAv.toNat) 0#2, encodeMovz64 xTmp1 0#16 0#2,
   encodeMovReg64 xTmp3 xWin0]

/-- The load helper. -/
def loadHelperWords (ver : Version) : List (BitVec 32) :=
  [encodeStp64Pre xWin0 xWin1 31#5 (BitVec.ofInt 7 (-2)),
   encodeStp64Pre xCallDepth xFrameTop 31#5 (BitVec.ofInt 7 (-2))] ++
  (lookupWords ver ++ (missWords ++ (leaveWords ++ leaveWords)))

/-- `a` lies in the 32 bytes below `sp`. -/
def Below (sp a : BitVec 64) : Prop := sp.toNat - 32 ≤ a.toNat ∧ a.toNat < sp.toNat

/-- The helper returned from the call entered at `s`: to `x30`, with the stack pointer, every
    register but `x13`, `x14`, `x15` and all memory outside the 32 bytes below the stack pointer
    as they were. -/
structure Returned (s t : ArmState) : Prop where
  pc      : r .PC t = r (.GPR 30#5) s
  err     : r .ERR t = .None
  program : t.program = s.program
  gpr     : ∀ rn, rn ≠ xTmp1 → rn ≠ xTmp2 → rn ≠ xTmp3 → r (.GPR rn) t = r (.GPR rn) s
  mem     : ∀ a, ¬ Below (r (.GPR 31#5) s) a → t.mem a = s.mem a

/-- The state between the pushes and the pops of a call entered at `s`. -/
structure Inside (s u : ArmState) : Prop where
  err     : r .ERR u = .None
  program : u.program = s.program
  sp      : r (.GPR 31#5) u = r (.GPR 31#5) s - 32#64
  gpr     : ∀ rn, rn ≠ 31#5 → rn ≠ xTmp1 → rn ≠ xTmp2 → rn ≠ xTmp3 → rn ≠ xWin0 → rn ≠ xWin1 →
              rn ≠ xCallDepth → rn ≠ xFrameTop → r (.GPR rn) u = r (.GPR rn) s
  low     : read_mem_bytes 16 (r (.GPR 31#5) s - 32#64) u =
              (r (.GPR xFrameTop) s ++ r (.GPR xCallDepth) s).cast (by decide)
  high    : read_mem_bytes 16 (r (.GPR 31#5) s - 16#64) u =
              (r (.GPR xWin1) s ++ r (.GPR xWin0) s).cast (by decide)
  mem     : ∀ a, ¬ Below (r (.GPR 31#5) s) a → u.mem a = s.mem a

theorem aligned_sub (s : ArmState) (h : CheckSPAlignment s) (t : ArmState) (k : Int)
    (ht : r (.GPR 31#5) t = r (.GPR 31#5) s + BitVec.ofInt 64 (16 * k)) : CheckSPAlignment t := by
  have ha : Aligned (r (.GPR 31#5) s) 4 := by
    simpa only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq] using h
  exact CheckSPAlignment_of_r_sp_aligned ht (aligned4_add_mul16 _ k ha)

/-- Everything but registers in the lookup's footprint survives a `Cur` run. -/
theorem Inside.run {base : BitVec 64} {m : UInt32} {s u t : ArmState} {i : Nat} (h : Inside s u)
    (c : Cur base m u i t) (hm : ((m &&& allMask) == m) = true) : Inside s t := by
  have cw : Cur base allMask u i t := c.widen hm
  have hmem : t.mem = u.mem := cw.frame.mem_eq_of_pure
  have rd : ∀ a, read_mem_bytes 16 a t = read_mem_bytes 16 a u :=
    fun a => read_congr (by decide) (fun k _ => congrFun hmem _)
  refine ⟨cw.frame.err, cw.frame.prog.trans h.program, cw.frame.sp.trans h.sp,
    fun rn h0 h1 h2 h3 h4 h5 h6 h7 => ?_, (rd _).trans h.low, (rd _).trans h.high,
    fun a ha => (congrFun hmem a).trans (h.mem a ha)⟩
  have key : ∀ f : Fin 32, ((allMask &&& regBit f.val) == 0) = true ∨
      BitVec.ofFin f ∈ ([31#5, xTmp1, xTmp2, xTmp3, xWin0, xWin1, xCallDepth, xFrameTop] : List (BitVec 5)) := by
    decide
  refine (cw.frame.gpr rn ?_).trans (h.gpr rn h0 h1 h2 h3 h4 h5 h6 h7)
  refine (key rn.toFin).resolve_right fun hin => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with e | e | e | e | e | e | e | e
  · exact h0 e
  · exact h1 e
  · exact h2 e
  · exact h3 e
  · exact h4 e
  · exact h5 e
  · exact h6 e
  · exact h7 e

/-- The three leaving words. -/
theorem leave (base : BitVec 64) (i : Nat) {s u : ArmState} (h : Inside s u)
    (hpc : r .PC u = wordAddr base i) (hsp : CheckSPAlignment s) (hw : HasWords base i u leaveWords) :
    ∃ k t, StepN arm64HostMachine k u t ∧ Returned s t ∧
      r (.GPR xTmp1) t = r (.GPR xTmp1) u ∧ r (.GPR xTmp2) t = r (.GPR xTmp2) u ∧
      r (.GPR xTmp3) t = r (.GPR xTmp3) u := by
  have fetch_of : ∀ {t : ArmState} {j : Nat} {op : BitVec 32}, t.program = u.program →
      fetch_inst (wordAddr base j) u = some op → fetch_inst (wordAddr base j) t = some op := by
    intro t j op hp hf
    unfold fetch_inst at hf ⊢
    rw [hp]; exact hf
  obtain ⟨t1, r1, p1, e1, g1, s1, a1, b1, o1, m1⟩ := pop base i xCallDepth xFrameTop (by decide) (by decide)
    (by decide) u hpc h.err (aligned_sub s hsp u (-2) (h.sp.trans (by
      rw [show (16 : Int) * (-2) = -32 by decide, show BitVec.ofInt 64 (-32) = -32#64 by decide,
        ← BitVec.sub_eq_add_neg]))) (hw 0 (by decide)) (by rw [h.sp]; exact h.low)
  have s1' : r (.GPR 31#5) t1 = r (.GPR 31#5) s - 16#64 := by
    rw [s1, h.sp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  obtain ⟨t2, r2, p2, e2, g2, s2, a2, b2, o2, m2⟩ := pop base (i + 1) xWin0 xWin1 (by decide) (by decide)
    (by decide) t1 p1 e1 (aligned_sub s hsp t1 (-1) (s1'.trans (by
      rw [show (16 : Int) * (-1) = -16 by decide, show BitVec.ofInt 64 (-16) = -16#64 by decide,
        ← BitVec.sub_eq_add_neg]))) (fetch_of g1 (hw 1 (by decide)))
      (by rw [s1', read_congr (by decide) (fun k _ => congrFun m1 _)]; exact h.high)
  have s2' : r (.GPR 31#5) t2 = r (.GPR 31#5) s := by
    rw [s2, s1']
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  obtain ⟨hf, pc⟩ := (stepSpec_ret defaultZoneMap _ 30#5).sound t2 e2
    ⟨p2, fetch_of (g2.trans g1) (hw 2 (by decide))⟩
  have keep : ∀ rn, rn ≠ 31#5 → rn ≠ xCallDepth → rn ≠ xFrameTop → rn ≠ xWin0 → rn ≠ xWin1 →
      r (.GPR rn) t2 = r (.GPR rn) u := fun rn h0 h1 h2 h3 h4 => (o2 rn h0 h3 h4).trans (o1 rn h0 h1 h2)
  have all : ∀ rn, r (.GPR rn) (runSteps stepi_arm64_ext 1 t2) = r (.GPR rn) t2 :=
    fun rn => hf.gpr rn (by simp)
  refine ⟨3, runSteps stepi_arm64_ext 1 t2, .succ r1 (.succ r2 (.succ rfl (.zero _))), ⟨?_, hf.err, ?_, fun rn n1 n2 n3 => ?_,
    fun a ha => ?_⟩, ?_, ?_, ?_⟩
  · rw [pc, keep _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hf.prog.trans (g2.trans (g1.trans h.program))
  · rw [all]
    by_cases q0 : rn = 31#5
    · subst q0; exact s2'
    by_cases q1 : rn = xWin0
    · subst q1; exact a2
    by_cases q2 : rn = xWin1
    · subst q2; exact b2
    by_cases q3 : rn = xCallDepth
    · subst q3; exact (o2 _ (by decide) (by decide) (by decide)).trans a1
    by_cases q4 : rn = xFrameTop
    · subst q4; exact (o2 _ (by decide) (by decide) (by decide)).trans b1
    exact (keep rn q0 q3 q4 q1 q2).trans (h.gpr rn q0 n1 n2 n3 q1 q2 q3 q4)
  · exact (congrFun (hf.mem_eq_of_pure.trans (m2.trans m1)) a).trans (h.mem a ha)
  all_goals exact (all _).trans (keep _ (by decide) (by decide) (by decide) (by decide) (by decide))

/-- What the caller finds in `xTmp1`: the host address, or 0 when no region holds the access. -/
def answer (v : BitVec 64) : Option Entry → BitVec 64
  | none => 0#64
  | some e => e.host + (v - e.vm)

/-- **The load helper.** Called with a guest address in `xTmp1` and a width in `xTmp2`, it returns
    to its caller with the host address of the first region that holds the access, or 0. The
    region tables must not lie in the 32 bytes below the stack pointer. -/
theorem loadHelper (ver : Version) (base : BitVec 64) (j : Nat) (s : ArmState)
    (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None) (hsp : CheckSPAlignment s)
    (room : 32 ≤ (r (.GPR 31#5) s).toNat) (hw : HasWords base j s (loadHelperWords ver))
    {st inp hp ro : Entry} {tab : BitVec 64} {es : List Entry}
    (ht : ∀ t : ArmState, (∀ a, ¬ Below (r (.GPR 31#5) s) a → t.mem a = s.mem a) →
      r (.GPR xCtx) t = r (.GPR xCtx) s → Tables ver t st inp hp ro tab es) :
    let v := r (.GPR xTmp1) s
    let n := r (.GPR xTmp2) s
    ∃ k t, StepN arm64HostMachine k s t ∧ Returned s t ∧
      r (.GPR xTmp1) t = answer v (if 2 ^ 64 ≤ v.toNat + (n - 1#64).toNat then none
        else serve (st :: inp :: hp :: ro :: es) v n) := by
  intro v n
  obtain ⟨wp, hw⟩ := hw.append
  obtain ⟨wl, hw⟩ := hw.append
  obtain ⟨wm, hw⟩ := hw.append
  obtain ⟨wa, wb⟩ := hw.append
  have fetch_of : ∀ {t : ArmState}, t.program = s.program → ∀ {i : Nat} {ws : List (BitVec 32)},
      HasWords base i s ws → HasWords base i t ws := by
    intro t hp i ws h k hk
    have hf := h k hk
    unfold fetch_inst at hf ⊢
    rw [hp]; exact hf
  have hlt := (r (.GPR 31#5) s).isLt
  have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have n32 : (r (.GPR 31#5) s - 32#64).toNat = (r (.GPR 31#5) s).toNat - 32 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨t1, r1, p1, e1, g1, s1, o1, m1⟩ := push base j xWin0 xWin1 (by decide) (by decide) s hpc herr
    hsp (wp 0 (by decide))
  obtain ⟨t2, r2, p2, e2, g2, s2, o2, m2⟩ := push base (j + 1) xCallDepth xFrameTop (by decide) (by decide)
    t1 p1 e1 (aligned_sub s hsp t1 (-1) (s1.trans (by
      rw [show (16 : Int) * (-1) = -16 by decide, show BitVec.ofInt 64 (-16) = -16#64 by decide,
        ← BitVec.sub_eq_add_neg]))) (fetch_of g1 wp 1 (by decide))
  have s2' : r (.GPR 31#5) t1 - 16#64 = r (.GPR 31#5) s - 32#64 := by
    rw [s1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [s2', o1 _ (by decide), o1 _ (by decide)] at m2
  have in2 : Inside s t2 := by
    refine ⟨e2, g2.trans g1, s2.trans s2', fun rn h0 _ _ _ _ _ _ _ => (o2 rn h0).trans (o1 rn h0),
      ?_, ?_, fun a ha => ?_⟩
    · rw [read_congr (by decide) (fun k _ => congrFun m2 _)]
      exact read16_write16_same _ _ _ (by rw [n32]; omega)
    · rw [read_congr (s := t1) (by decide) (fun k hk => (congrFun m2 _).trans
        (mem_write16_other _ _ _ _ (by rw [n32]; omega) (Or.inr (by
          rw [add_toNat (by rw [n16]; omega), n16, n32]; omega)))),
        read_congr (by decide) (fun k _ => congrFun m1 _)]
      exact read16_write16_same _ _ _ (by rw [n16]; omega)
    · unfold Below at ha
      refine ((congrFun m2 a).trans (mem_write16_other _ _ _ _ (by rw [n32]; omega) (by rw [n32]; omega))).trans
        ((congrFun m1 a).trans (mem_write16_other _ _ _ _ (by rw [n16]; omega) (by rw [n16]; omega)))
  have two : StepN arm64HostMachine 2 s t2 := .succ r1 (.succ r2 (.zero _))
  have k2 : ∀ rn, rn ≠ 31#5 → r (.GPR rn) t2 = r (.GPR rn) s := fun rn h => (o2 rn h).trans (o1 rn h)
  have h := lookup ver base (j + 2) t2 p2 e2 (fetch_of (g2.trans g1) wl)
    (ht t2 in2.mem (k2 _ (by decide)))
  dsimp only at h
  rw [k2 xTmp1 (by decide), k2 xTmp2 (by decide)] at h
  cases ho : (if 2 ^ 64 ≤ v.toNat + (n - 1#64).toNat then none
      else serve (st :: inp :: hp :: ro :: es) v n) with
  | some e =>
    simp only [v, n] at ho
    rw [ho] at h
    obtain ⟨u, cu, hu⟩ := h
    obtain ⟨kr, hr⟩ := cu.run
    obtain ⟨kl, t, hl, ret, a1, _⟩ := leave base (j + 70) (in2.run cu (by decide)) cu.pc hsp
      (fetch_of (cu.frame.prog.trans (g2.trans g1)) wb)
    exact ⟨_, t, (two.trans hr).trans hl, ret, a1.trans hu⟩
  | none =>
    simp only [v, n] at ho
    rw [ho] at h
    obtain ⟨u, cu⟩ := h
    have wm' := fetch_of (cu.frame.prog.trans (g2.trans g1)) wm
    obtain ⟨u1, c1, _, _, _⟩ := (Cur.start cu.pc cu.frame.err).step (j := j + 65)
      (stepSpec_movz64 _ (wordAddr base (j + 64)) xTmp2 _ 0#2 (by decide))
      ⟨cu.pc, wm' 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    obtain ⟨u2, c2, _, _, z2⟩ := c1.step (j := j + 66)
      (stepSpec_movz64 _ (wordAddr base (j + 65)) xTmp1 0#16 0#2 (by decide))
      ⟨c1.pc, c1.fetch (wm' 1 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    obtain ⟨u3, c3, g3, _, _⟩ := c2.step (j := j + 67)
      (stepSpec_movReg64 _ (wordAddr base (j + 66)) xTmp3 xWin0 (by decide) (by decide))
      ⟨c2.pc, c2.fetch (wm' 2 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    obtain ⟨kr, hr⟩ := cu.run
    obtain ⟨km, hm⟩ := c3.run
    obtain ⟨kl, t, hl, ret, a1, _⟩ := leave base (j + 67) ((in2.run cu (by decide)).run c3 (by decide)) c3.pc hsp
      (fetch_of (c3.frame.prog.trans (cu.frame.prog.trans (g2.trans g1))) wa)
    refine ⟨_, t, ((two.trans hr).trans hm).trans hl, ret, a1.trans ((g3.gpr _ (by decide)).trans (z2.trans ?_))⟩
    exact (show BitVec.partInstall (0#2 ++ 0b0000#4).toNat 16 0#16 0#64 = 0#64 by decide)

#trjitt_verify_axioms leave
#trjitt_verify_axioms loadHelper
#trjitt_verify_axioms read16_write16_same
#trjitt_verify_axioms push
#trjitt_verify_axioms pop

end Trjitt.Backend.Arm64SlowMem
