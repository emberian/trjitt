import Trjitt.Backend.Arm64HostFault
import Trjitt.Backend.Arm64StoreWalk

/-!
# The register restore after the store callback

`restore` runs words 104 to 113 of the store helper: reload the guest registers, the context
pointer and the link register from the frame, then the meter, the exit code and the address.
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

def restoreWords : List (BitVec 32) :=
  [encodeLdr64 (gprOf 10) 31#5 12#12, encodeLdp64Signed (gprOf 8) (gprOf 9) 31#5 10#7,
   encodeLdp64Signed (gprOf 6) (gprOf 7) 31#5 8#7, encodeLdp64Signed (gprOf 4) (gprOf 5) 31#5 6#7,
   encodeLdp64Signed (gprOf 2) (gprOf 3) 31#5 4#7, encodeLdp64Signed (gprOf 0) (gprOf 1) 31#5 2#7,
   encodeLdp64Post xCtx 30#5 31#5 14#7, encodeLdr64 xCu xCtx 11#12, encodeLdr32 xTmp1 xCtx 24#12,
   encodeMovReg64 xWin0 xCallDepth]

theorem u32_or_and_eq_zero {a b m : UInt32} (ha : a &&& m = 0) (hb : b &&& m = 0) : (a ||| b) &&& m = 0 := by
  have ha := congrArg UInt32.toBitVec ha
  have hb := congrArg UInt32.toBitVec hb
  apply UInt32.eq_of_toBitVec_eq
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or] at ha hb ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have ha := congrArg (·.getLsbD i) ha
  have hb := congrArg (·.getLsbD i) hb
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at ha hb ⊢
  rw [Bool.and_or_distrib_right, ha, hb]
  exact Bool.or_self _

/-- A state in the middle of the restore: memory, program and stack pointer are those after the
    call `t`, and the registers in `l` have their values from `s` again. -/
structure Rest (base : BitVec 64) (j : Nat) (s t : ArmState) (l : List (BitVec 5)) (u : ArmState) : Prop where
  run  : ∃ k, StepN arm64HostMachine k t u
  pc   : r .PC u = wordAddr base j
  err  : r .ERR u = .None
  prog : u.program = t.program
  mem  : u.mem = t.mem
  got  : ∀ rn ∈ l, r (.GPR rn) u = r (.GPR rn) s
  /-- The callee-saved registers, and the stack pointer until the last pop. -/
  kept : ∀ rn : BitVec 5, 19 ≤ rn.toNat → r (.GPR rn) u = r (.GPR rn) t ∨ rn = 30#5

/-- Registers the restore loads are all below `x19`. -/
theorem low_of_guest : ∀ j : Fin 11, (sbpfGpr j.val).toNat < 19 := by decide

/-- One reloaded pair. -/
theorem Rest.pair {base : BitVec 64} {j C S : Nat} {s t u : ArmState} {l : List (BitVec 5)}
    (h : Rest base j s t l u) (a b : BitVec 5) (imm : BitVec 7) (d : Nat)
    (hsp : r (.GPR 31#5) t = BitVec.ofNat 64 (S - 112)) (hal : CheckSPAlignment t)
    (hc : Cells t ((savedCells s C S).take 7))
    (hcell : (⟨BitVec.ofNat 64 (S - 112 + d), S - 112 + d, 16, pairOf s a b⟩ : Cell) ∈ (savedCells s C S).take 7)
    (ha : a.toNat < 19) (hb : b.toNat < 19) (hab : a ≠ b)
    (hf : fetch_inst (wordAddr base j) t = some (encodeLdp64Signed a b 31#5 imm))
    (hd : (BitVec.signExtend 64 imm <<< 3 : BitVec 64) = BitVec.ofNat 64 d) :
    ∃ u', Rest base (j + 1) s t (a :: b :: l) u' := by
  have ne31 : ∀ x : BitVec 5, x.toNat < 19 → x ≠ 31#5 := by
    rintro x hx rfl; revert hx; decide
  have spu : r (.GPR 31#5) u = r (.GPR 31#5) t := (h.kept 31#5 (by decide)).resolve_right (by decide)
  obtain ⟨u', c, g, _, e1, e2⟩ := (Cur.start h.pc h.err).step (j := j + 1)
    (stepSpec_ldp64Signed _ (wordAddr base j) a b 31#5 imm (ne31 a ha) (ne31 b hb) hab)
    ⟨h.pc, fetch_prog h.prog hf, fun _ => CheckSPAlignment_of_r_sp_eq spu hal⟩
    (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have rd : read_mem_bytes 16 (r (.GPR 31#5) u + (BitVec.signExtend 64 imm <<< 3)) u = pairOf s a b := by
    rw [spu, hsp, hd, ← BitVec.ofNat_add]
    exact (read_congr (by decide) (fun _ _ => congrFun h.mem _)).trans (hc.get hcell)
  rw [rd] at e1 e2
  have e1 := e1.trans (pair_lo (r (.GPR b) s) (r (.GPR a) s))
  have e2 := e2.trans (pair_hi (r (.GPR b) s) (r (.GPR a) s))
  have keep : ∀ rn, rn ≠ a → rn ≠ b → r (.GPR rn) u' = r (.GPR rn) u := by
    intro rn n1 n2
    refine g.gpr rn ?_
    have k1 := regBit_disj_of_ne (a := a) (b := rn) (Ne.symm n1)
    have k2 := regBit_disj_of_ne (a := b) (b := rn) (Ne.symm n2)
    simp only [beq_iff_eq] at k1 k2 ⊢
    rw [u32_or_and_eq_zero k1 k2]
  obtain ⟨k, hk⟩ := h.run
  obtain ⟨k', hk'⟩ := c.run
  refine ⟨u', ⟨k + k', hk.trans hk'⟩, c.pc, c.frame.err, c.frame.prog.trans h.prog,
    c.frame.mem_eq_of_pure.trans h.mem, fun rn hrn => ?_, fun rn hrn => ?_⟩
  · by_cases q1 : rn = a
    · subst q1; exact e1
    by_cases q2 : rn = b
    · subst q2; exact e2
    refine (keep rn q1 q2).trans (h.got rn ?_)
    simpa [q1, q2] using hrn
  · rcases h.kept rn hrn with hk | hk
    · refine .inl ((keep rn ?_ ?_).trans hk) <;> rintro rfl <;> omega
    · exact .inr hk

/-- `LDP Xa, Xb, [SP], #8*imm`. -/
theorem ldpPost {base : BitVec 64} {i : Nat} {s : ArmState} {a b : BitVec 5} (imm : BitVec 7)
    (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hab : a ≠ b) (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hsp : CheckSPAlignment s) (hf : fetch_inst (wordAddr base i) s = some (encodeLdp64Post a b 31#5 imm))
    {x y : BitVec 64} (hm : read_mem_bytes 16 (r (.GPR 31#5) s) s = (y ++ x).cast (by decide)) :
    ∃ t, arm64HostMachine.step s t ∧ r .PC t = wordAddr base (i + 1) ∧ r .ERR t = .None ∧
      t.program = s.program ∧ r (.GPR 31#5) t = r (.GPR 31#5) s + (BitVec.signExtend 64 imm <<< 3) ∧
      r (.GPR a) t = x ∧ r (.GPR b) t = y ∧
      (∀ rn, rn ≠ 31#5 → rn ≠ a → rn ≠ b → r (.GPR rn) t = r (.GPR rn) s) ∧ t.mem = s.mem := by
  have hs := stepi_ext_encodeLdp64Post_sp s _ a b _ ha hb hab hsp herr hpc hf
  dsimp only at hs
  rw [hm, pair_lo, pair_hi] at hs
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

/-- What the helper has after the restore, for a call entered at `s` that returned at `t`. -/
structure Restored (env : HostEnv) (base : BitVec 64) (j : Nat) (s t : ArmState) (v : UInt64) (S : Nat)
    (u : ArmState) : Prop where
  pc    : r .PC u = wordAddr base j
  err   : r .ERR u = .None
  prog  : u.program = s.program
  mem   : u.mem = t.mem
  sp    : r (.GPR 31#5) u = BitVec.ofNat 64 S
  regs  : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) u = r (.GPR (sbpfGpr k.val)) s
  ctx   : r (.GPR xCtx) u = r (.GPR xCtx) s
  link  : r (.GPR 30#5) u = r (.GPR 30#5) s
  cu    : r (.GPR xCu) u = r (.GPR xCu) s
  code  : r (.GPR xTmp1) u = BitVec.setWidth 64 (env.exitCode t)
  addr  : r (.GPR xWin0) u = v.toBitVec
  high  : ∀ rn : BitVec 5, 19 ≤ rn.toNat → rn.toNat ≤ 29 → r (.GPR rn) u = r (.GPR rn) t

/-- **The restore.** -/
theorem restore {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {base : BitVec 64} {i S width : Nat}
    {s t : ArmState} {v : UInt64} (h : Back ver env L m base i s v width S t)
    (hx : r (.GPR xCtx) s = env.ctx) (hroom : 112 ≤ S) (hSlt : S < 2 ^ 64)
    (hw : HasWords base (i + 17) s restoreWords) :
    ∃ k u, StepN arm64HostMachine k t u ∧ Restored env base (i + 27) s t v S u := by
  have ft : ∀ {j : Nat} {op : BitVec 32}, fetch_inst (wordAddr base j) s = some op →
      fetch_inst (wordAddr base j) t = some op := fun hf => fetch_prog h.prog hf
  -- r10
  obtain ⟨u1, st1, p1, er1, pg1, m1, v1, o1⟩ := ldr64sp (rt := gprOf 10) 12#12 (by decide) h.align h.pc h.err (ft (hw 0 (by decide)))
  have e1 : r (.GPR (gprOf 10)) u1 = r (.GPR (gprOf 10)) s := by
    rw [v1, h.sp, show (BitVec.zeroExtend 64 12#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 96 by decide,
      ← BitVec.ofNat_add, show S - 112 + 96 = S - 16 by omega]
    exact h.spilled.get (lo := S - 16) (by simp [savedCells])
  have q1 : Rest base (i + 17 + 1) s t [gprOf 10] u1 := by
    refine ⟨⟨1, .succ st1 (.zero _)⟩, p1, er1, pg1, m1, fun rn hrn => ?_, fun rn hrn => .inl (o1 rn ?_)⟩
    · rw [List.mem_singleton.mp hrn]; exact e1
    · rintro rfl; revert hrn; decide
  obtain ⟨u2, q2⟩ := q1.pair (gprOf 8) (gprOf 9) 10#7 80 h.sp h.align h.spilled
    (by rw [show S - 112 + 80 = S - 32 by omega]; simp [savedCells]) (by decide) (by decide) (by decide) (ft (hw 1 (by decide))) (by decide)
  obtain ⟨u3, q3⟩ := q2.pair (gprOf 6) (gprOf 7) 8#7 64 h.sp h.align h.spilled
    (by rw [show S - 112 + 64 = S - 48 by omega]; simp [savedCells]) (by decide) (by decide) (by decide) (ft (hw 2 (by decide))) (by decide)
  obtain ⟨u4, q4⟩ := q3.pair (gprOf 4) (gprOf 5) 6#7 48 h.sp h.align h.spilled
    (by rw [show S - 112 + 48 = S - 64 by omega]; simp [savedCells]) (by decide) (by decide) (by decide) (ft (hw 3 (by decide))) (by decide)
  obtain ⟨u5, q5⟩ := q4.pair (gprOf 2) (gprOf 3) 4#7 32 h.sp h.align h.spilled
    (by rw [show S - 112 + 32 = S - 80 by omega]; simp [savedCells]) (by decide) (by decide) (by decide) (ft (hw 4 (by decide))) (by decide)
  obtain ⟨u6, q6⟩ := q5.pair (gprOf 0) (gprOf 1) 2#7 16 h.sp h.align h.spilled
    (by rw [show S - 112 + 16 = S - 96 by omega]; simp [savedCells]) (by decide) (by decide) (by decide) (ft (hw 5 (by decide))) (by decide)
  -- context pointer and link register
  have sp6 : r (.GPR 31#5) u6 = r (.GPR 31#5) t := (q6.kept 31#5 (by decide)).resolve_right (by decide)
  obtain ⟨u7, st7, p7, er7, pg7, sp7, a7, b7, o7, m7⟩ := ldpPost (a := xCtx) (b := 30#5) 14#7 (by decide) (by decide) (by decide)
    q6.pc q6.err (CheckSPAlignment_of_r_sp_eq sp6 h.align) (fetch_prog q6.prog (ft (hw 6 (by decide))))
    (x := r (.GPR xCtx) s) (y := r (.GPR 30#5) s) (by
      rw [sp6, h.sp]
      exact (read_congr (by decide) (fun _ _ => congrFun q6.mem _)).trans (h.spilled.get (lo := S - 112) (v := pairOf s xCtx 30#5) (by simp [savedCells])))
  have sp7' : r (.GPR 31#5) u7 = BitVec.ofNat 64 S := by
    rw [sp7, sp6, h.sp, show (BitVec.signExtend 64 14#7 <<< 3 : BitVec 64) = BitVec.ofNat 64 112 by decide,
      ← BitVec.ofNat_add, show S - 112 + 112 = S by omega]
  have g7 : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) u7 = r (.GPR (sbpfGpr k.val)) s := by
    intro k
    have hne : ∀ k : Fin 11, sbpfGpr k.val ≠ 31#5 ∧ sbpfGpr k.val ≠ xCtx ∧ sbpfGpr k.val ≠ 30#5 := by decide
    have hmem : ∀ k : Fin 11, sbpfGpr k.val ∈ ([gprOf 0, gprOf 1, gprOf 2, gprOf 3, gprOf 4, gprOf 5, gprOf 6,
        gprOf 7, gprOf 8, gprOf 9, gprOf 10] : List (BitVec 5)) := by decide
    exact (o7 _ (hne k).1 (hne k).2.1 (hne k).2.2).trans (q6.got _ (hmem k))
  have k7 : ∀ rn : BitVec 5, 19 ≤ rn.toNat → rn.toNat ≤ 29 → r (.GPR rn) u7 = r (.GPR rn) t := by
    intro rn h1 h2
    have n30 : rn ≠ 30#5 := by rintro rfl; revert h2; decide
    refine (o7 rn ?_ ?_ n30).trans ((q6.kept rn h1).resolve_right n30)
    · rintro rfl; revert h2; decide
    · rintro rfl; revert h1; decide
  have mt : u7.mem = t.mem := m7.trans q6.mem
  have rdt : ∀ n a, n < 2 ^ 64 → read_mem_bytes n a u7 = read_mem_bytes n a t :=
    fun n a hn => read_congr hn (fun _ _ => congrFun mt _)
  have pt : u7.program = s.program := pg7.trans (q6.prog.trans h.prog)
  -- meter, exit code, address
  obtain ⟨u8, c8, g8, _, e8⟩ := (Cur.start p7 er7).step (j := i + 17 + 8)
    (stepSpec_ldr64 _ (wordAddr base (i + 17 + 7)) xCu xCtx 11#12 (by decide) (by decide))
    ⟨p7, fetch_prog pt (hw 7 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [a7, hx, show (BitVec.zeroExtend 64 11#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x58 by decide, rdt _ _ (by decide)] at e8
  have e8 : r (.GPR xCu) u8 = r (.GPR xCu) s := e8.trans h.result.choose_spec.cu
  obtain ⟨u9, c9, g9, _, e9⟩ := c8.step (j := i + 17 + 9)
    (stepSpec_ldr32 _ (wordAddr base (i + 17 + 8)) xTmp1 xCtx 24#12 (by decide) (by decide))
    ⟨c8.pc, c8.fetch (fetch_prog pt (hw 8 (by decide)))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [g8.gpr xCtx (by decide), a7, hx, show (BitVec.zeroExtend 64 24#12 <<< 2 : BitVec 64) = BitVec.ofNat 64 0x60 by decide,
    read_congr (s := t) (by decide) (fun _ _ => (congrFun c8.frame.mem_eq_of_pure _).trans (congrFun mt _))] at e9
  obtain ⟨u10, c10, g10, _, e10⟩ := c9.step (j := i + 17 + 10)
    (stepSpec_movReg64 _ (wordAddr base (i + 17 + 9)) xWin0 xCallDepth (by decide) (by decide))
    ⟨c9.pc, c9.fetch (fetch_prog pt (hw 9 (by decide)))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have f := c10.frame
  obtain ⟨ka, ra⟩ := q6.run
  obtain ⟨kb, rb⟩ := c10.run
  refine ⟨_, u10, (ra.trans (.succ st7 (.zero _))).trans rb, c10.pc, f.err, f.prog.trans pt,
    f.mem_eq_of_pure.trans mt, f.sp.trans sp7', fun k => ?_, (f.gpr _ (by decide)).trans a7,
    (f.gpr _ (by decide)).trans b7, (g10.gpr _ (by decide)).trans ((g9.gpr _ (by decide)).trans e8),
    (g10.gpr _ (by decide)).trans e9, ?_, fun rn h1 h2 => ?_⟩
  · have key : ∀ k : Fin 11, (((0 ||| regBit xCu.toNat ||| regBit xTmp1.toNat ||| regBit xWin0.toNat) &&&
        regBit (sbpfGpr k.val).toNat) == 0) = true := by decide
    exact (f.gpr _ (key k)).trans (g7 k)
  · rw [e10, g9.gpr _ (by decide), g8.gpr _ (by decide), k7 _ (by decide) (by decide)]
    exact h.addr
  · have key : ∀ x : Fin 32, 19 ≤ x.val → (((0 ||| regBit xCu.toNat ||| regBit xTmp1.toNat ||| regBit xWin0.toNat) &&&
        regBit x.val) == 0) = true := by decide
    exact (f.gpr rn (key rn.toFin h1)).trans (k7 rn h1 h2)

#trjitt_verify_axioms restore
#trjitt_verify_axioms Rest.pair

end Trjitt.Backend.Arm64SlowMem
