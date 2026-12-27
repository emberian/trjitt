-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeCalleeStep

/-!
# Counting in the copy of a callee

The instructions that the copy has and the callee does not: they add to the counter, a word in the frame below. And the places
where a run is lost.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

section
variable {X : Site} {iv : Array UInt64} {s0 s : VmState} {a : ASt} {k : Nat} {r : RSt}

/-! ## Counting -/

theorem bytes_b8 : MemWidth.b8.bytes.toNat = 8 := by decide
theorem stackAt_eq : stackAt = 0x200000000 := by unfold stackAt; rfl

theorem at_sound {X : Site} {n : Nat} {off : Int16} {va : Nat} (h : X.at' n off va = true) (hv : stackAt ≤ va ∧ va < 0x300000000) : (X.cfp n + offU off).toNat = stackAt + rel va := by
  unfold Site.at' at h
  have e : va.toUInt64.toNat = va := UInt64.toNat_ofNat_of_lt' (by have := hv.2; unfold UInt64.size; omega)
  exact (congrArg UInt64.toNat (of_decide_eq_true h)).trans (e.trans (by unfold rel; omega))

/-- Only the machine moved: registers but `r` as before. -/
theorem Runs.quiet {b : ASt} {s' : VmState} (h : Runs X iv s0 a k r s) (hb : b.pc = a.pc ∧ b.fp = a.fp ∧ b.frames = a.frames ∧ b.own = a.own ∧ b.outs = a.outs ∧ b.due ≤ k ∧ b.regs.size = 10)
    (hs : Sane s') (hpc : s'.pc = b.cpc) (hr : ∀ d : Reg, d.toNat < 10 → (b.av d).Is (r.reg d) (s'.getReg d)) (h10 : s'.getReg 10 = s.getReg 10) (hf : s'.frames = s.frames)
    (hm : Mems X iv (stk s0) a.own a.outs r (stk s')) (hcnt : readM (stk s') (rel X.cnt) .b8 = (k + 1 - b.due).toUInt64) (hcu : s'.cu.toInt ≤ s.cu.toInt)
    (hrest : { s'.mem with stack := s0.mem.stack } = s0.mem) : Runs X iv s0 b k r s' := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
  exact ⟨hs, b7, by rw [b1]; exact h.pc, hpc, h.rsz, hr, by rw [b2]; exact h.fp, by rw [h10, b3]; exact h.cfp, by rw [b3]; exact h.depth, by rw [b3, hf]; exact h.frames,
    by rw [b4, b5]; exact hm, ⟨b6, hcnt⟩, by have := h.room; omega, hrest⟩

/-- A scratch word changes nothing that is known. -/
theorem Mems.scratch (hX : Placed X) {S0 S : Mem} {own : List (Nat × MemWidth × AV)} {outs : List Nat} (H : Mems X iv S0 own outs r S) {va : Nat} (hv : va = X.cnt ∨ va = X.tmp) (x : UInt64) :
    Mems X iv S0 own outs r (writeM S (rel va) .b8 x) := by
  have p1 := hX.own; have p2 := hX.low; have p3 := hX.cnt
  have b8 : MemWidth.b8.bytes.toNat = 8 := by decide
  have hlo : stackAt ≤ va ∧ X.low ≤ va := by
    have s_lo : stackAt ≤ X.low := Nat.le_trans (Nat.le_add_right stackAt 4096) p2.1
    rcases hv with rfl | rfl
    · exact ⟨Nat.le_trans s_lo p3.1, p3.1⟩
    · exact ⟨Nat.le_trans s_lo p3.2.2.1, p3.2.2.1⟩
  have apart_of : ∀ a n, X.scratchApart a n = true → a + n ≤ va ∨ va + 8 ≤ a := fun a n hs => by
    unfold Site.scratchApart at hs
    rw [decide_eq_true_eq] at hs
    rcases hv with e | e <;> rw [e]
    · exact hs.1
    · exact hs.2
  have far : ∀ p ∈ cellsOf X.c, readM (writeM S (rel va) .b8 x) (rel p.1.toNat) p.2 = readM S (rel p.1.toNat) p.2 := fun p hp => by
    have hc := hX.cell p hp
    have hs := apart_of p.1.toNat p.2.bytes.toNat (hX.apart p hp)
    exact readM_off (by rw [b8]; unfold rel; omega)
  refine ⟨H.high, H.apart, fun e he => ?_, H.size, fun i v hi hv => by rw [far _ (mem_outs hi)]; exact H.outv i v hi hv, H.outs, fun i hi hn => by rw [far _ (mem_ins hi)]; exact H.ins i hi hn,
    fun j h1 h2 h3 => ?_⟩
  · have hz := H.high e he
    have hs := apart_of e.1 e.2.1.bytes.toNat (H.apart e he)
    have out : ∀ j, j < e.2.1.bytes.toNat → writeM S (rel va) .b8 x (rel (e.1 + j)) = S (rel (e.1 + j)) := fun j hj =>
      write_out hlo.1 (by omega) (by rw [b8]; omega)
    obtain ⟨q1, q2⟩ := H.own e he
    refine ⟨fun j hj => by rw [out j hj]; exact q1 j hj, fun c hc i hi => ?_⟩
    rw [q2 c hc i hi]
    split
    · rename_i hlt; exact (out i hlt).symm
    · rfl
  · rw [← H.low j h1 h2 h3]
    unfold writeM
    rw [ite_eq_right (by rw [b8]; rcases hv with e | e <;> rw [e] <;> assumption)]

theorem cu_less {s : VmState} (h : ¬ s.cu ≤ 0) : (s.cu - 1).toInt ≤ s.cu.toInt := by rw [cu_dec h]; omega

theorem Goes.live {prog : VerifiedProgram} {sys : SyscallHandler} {s : VmState} {P : VmState → Prop} (g : Goes prog sys s P) : Goes prog sys s fun s' => ¬ s.cu ≤ 0 ∧ P s' := by
  by_cases h : s.cu ≤ 0
  · exact .inl ⟨_, _, by unfold stepInsn; rw [ite_eq_left h], by decide⟩
  · exact g.mono fun _ h' => ⟨h, h'⟩

/-- The PC advances by `n` and CU cannot increase. Frames, non-stack
memory and registers other than `q` agree. This relation leaves return
data, return program ID and fault fields unconstrained. -/
structure Moved (q : Reg) (n : Nat) (s t : VmState) : Prop where
  sane : Sane t
  pc : t.pc = s.pc + n
  regs : ∀ d : Reg, d ≠ q → t.getReg d = s.getReg d
  frames : t.frames = s.frames
  cu : t.cu.toInt ≤ s.cu.toInt
  rest : ∀ g : MemRegion, { t.mem with stack := g } = { s.mem with stack := g }

theorem Moved.trans {q : Reg} {n m : Nat} {s t u : VmState} (h : Moved q n s t) (g : Moved q m t u) : Moved q (n + m) s u :=
  ⟨g.sane, by rw [g.pc, h.pc, Nat.add_assoc], fun d hd => (g.regs d hd).trans (h.regs d hd), g.frames.trans h.frames, Int.le_trans g.cu h.cu, fun x => (g.rest x).trans (h.rest x)⟩

theorem wrote_moved (h : Sane s) (hc : ¬ s.cu ≤ 0) {q : Reg} {v : UInt64} : Moved q 1 s (wrote s q v (s.pc + 1)) :=
  ⟨wrote_sane h, rfl, fun _ hd => wrote_ne hd, rfl, cu_less hc, fun _ => rfl⟩

theorem stored_moved (h : Sane s) (hc : ¬ s.cu ≤ 0) {q : Reg} {o : Nat} {w : MemWidth} {v : UInt64} : Moved q 1 s (stored s o w v (s.pc + 1)) :=
  ⟨stored_sane h, rfl, fun _ _ => rfl, rfl, cu_less hc, fun _ => rfl⟩

section
variable {prog : VerifiedProgram} {sys : SyscallHandler} (hver : prog.version = .v0) (hgap : prog.cfg.enableStackFrameGaps = false)

section
include hgap
theorem run_ldx {w : MemWidth} {d q : Reg} {off : Int16} (hi : prog.insns[s.pc]! = some (.ldx w d q off)) (hs : Sane s) (hd : d.toNat < 11) {o : Nat} (ha : (s.getReg q + offU off).toNat = stackAt + o)
    (hf : o + w.bytes.toNat ≤ stackLen) {n : Nat} {sF : VmState} (he : Ends prog sys n s sF) :
    ∃ m t, m < n ∧ Ends prog sys m t sF ∧ Moved d 1 s t ∧ t.getReg d = readM (stk s) o w ∧ stk t = stk s := by
  obtain ⟨m, t, rfl, ⟨hc, rfl⟩, e⟩ := he.goes (Goes.live (goes_ldx_stack (P := fun t => t = _) hgap hi hs ha hf rfl))
  exact ⟨m, _, Nat.lt_succ_self m, e, wrote_moved hs hc, wrote_self hs hd, rfl⟩

theorem run_stx {w : MemWidth} {d q : Reg} {off : Int16} (hi : prog.insns[s.pc]! = some (.stx w d q off)) (hs : Sane s) (x : Reg) {o : Nat} (ha : (s.getReg d + offU off).toNat = stackAt + o)
    (hf : o + w.bytes.toNat ≤ stackLen) {n : Nat} {sF : VmState} (he : Ends prog sys n s sF) :
    ∃ m t, m < n ∧ Ends prog sys m t sF ∧ Moved x 1 s t ∧ t.getReg x = s.getReg x ∧ stk t = writeM (stk s) o w (s.getReg q) := by
  obtain ⟨m, t, rfl, ⟨hc, rfl⟩, e⟩ := he.goes (Goes.live (goes_stx (P := fun t => t = _) hgap hi hs ha hf rfl))
  exact ⟨m, _, Nat.lt_succ_self m, e, stored_moved hs hc, rfl, stored_stk hs hf⟩
end

include hver in
theorem run_add {d : Reg} {m : Int32} (hi : prog.insns[s.pc]! = some (.alu64Imm .add d m)) (hs : Sane s) (hd : d.toNat < 11) {n : Nat} {sF : VmState} (he : Ends prog sys n s sF) :
    ∃ m' t, m' < n ∧ Ends prog sys m' t sF ∧ Moved d 1 s t ∧ t.getReg d = s.getReg d + sext32To64 m ∧ stk t = stk s := by
  obtain ⟨m', t, rfl, ⟨hc, rfl⟩, e⟩ := he.goes (Goes.live (goes_alu64Imm (P := fun t => t = wrote s d (s.getReg d + sext32To64 m) (s.pc + 1)) hver hi fun v hv => by cases hv; rfl))
  exact ⟨m', _, Nat.lt_succ_self m', e, wrote_moved hs hc, wrote_self hs hd, rfl⟩
end

theorem trunc_b8 (v : UInt64) : trunc .b8 v = v := WordIs.eq (trunc_is .b8 v) fun i hi => (ite_eq_left (show i < MemWidth.b8.bytes.toNat from hi)).symm

/-- `cnt += due` in register `q`. -/
theorem counts (hX : Placed X) {sys : SyscallHandler} {n : Nat} {due : Nat} (hs : Sane s) (h10 : s.getReg 10 = X.cfp n) {q : Reg} (hq : q.toNat < 10) (hc : countsAt X n s.pc q due = true)
    {m : Nat} {sF : VmState} (he : Ends X.Q sys m s sF) :
    ∃ m' t, m' < m ∧ Ends X.Q sys m' t sF ∧ Moved q 3 s t ∧ stk t = writeM (stk s) (rel X.cnt) .b8 (readM (stk s) (rel X.cnt) .b8 + due.toUInt64) := by
  have p1 := hX.own; have p2 := hX.low; have p3 := hX.cnt
  have s_lo : stackAt ≤ X.low := Nat.le_trans (Nat.le_add_right stackAt 4096) p2.1
  have fit : rel X.cnt + MemWidth.b8.bytes.toNat ≤ stackLen := by
    rw [bytes_b8]; have h1 := p3.1; have h2 := p3.2.1; unfold rel; omega
  have ne : (10 : Reg) ≠ q := fun e => by rw [← e] at hq; exact absurd hq (by decide)
  have big : stackAt ≤ X.cnt ∧ X.cnt < 0x300000000 :=
    ⟨Nat.le_trans s_lo p3.1, by have h2 := p3.2.1; have es := stackAt_eq; unfold stackLen at h2; omega⟩
  unfold countsAt at hc
  split at hc
  · rename_i a1 o1 b1 m1 c1 o2 h1 h2 h3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨g4, g5, g6⟩, g1⟩, g2⟩, g3⟩ := hc
    rw [g4] at h1; rw [g5] at h2; rw [g6] at h3
    obtain ⟨n1, t1, l1, e1, m1, r1, k1⟩ := run_ldx hX.gap h1 hs (by omega) (by rw [h10]; exact at_sound g1 big) fit he
    obtain ⟨n2, t2, l2, e2, m2, r2, k2⟩ := run_add hX.qver (by rw [m1.pc]; exact h2) m1.sane (by omega) e1
    obtain ⟨n3, t3, l3, e3, m3, r3, k3⟩ := run_stx hX.gap (by rw [m2.pc, m1.pc]; exact h3) m2.sane q (o := rel X.cnt) (by rw [m2.regs 10 ne, m1.regs 10 ne, h10]; exact at_sound g2 big) fit e2
    exact ⟨n3, t3, by omega, e3, (m1.trans m2).trans m3, by rw [k3, k2, k1, r2, r1, g3]⟩
  · cases hc

section
variable {prog : VerifiedProgram} {sys : SyscallHandler}

theorem run_alu64Imm (hver : prog.version = .v0) {op : AluOp} {d : Reg} {m : Int32} (hi : prog.insns[s.pc]! = some (.alu64Imm op d m)) (hs : Sane s) (hd : d.toNat < 11) {n : Nat} {sF : VmState} (he : Ends prog sys n s sF) :
    ∃ m' t v, m' < n ∧ Ends prog sys m' t sF ∧ Moved d 1 s t ∧ evalAlu64 .v0 op true (s.getReg d) (sext32To64 m) = some v ∧ t.getReg d = v ∧ stk t = stk s := by
  obtain ⟨m', t, rfl, ⟨hc, v, hv, rfl⟩, e⟩ := he.goes (Goes.live (goes_alu64Imm (P := fun t => ∃ v, evalAlu64 .v0 op true (s.getReg d) (sext32To64 m) = some v ∧ t = wrote s d v (s.pc + 1)) hver hi fun v hv => ⟨v, hv, rfl⟩))
  exact ⟨m', _, v, Nat.lt_succ_self m', e, wrote_moved hs hc, hv, wrote_self hs hd, rfl⟩

theorem run_mov {w32 : Bool} (hver : prog.version = .v0) {d r : Reg} (hi : prog.insns[s.pc]! = some (if w32 then .alu32Reg .mov d r else .alu64Reg .mov d r)) (hs : Sane s) (hd : d.toNat < 11) {n : Nat} {sF : VmState}
    (he : Ends prog sys n s sF) : ∃ m' t, m' < n ∧ Ends prog sys m' t sF ∧ Moved d 1 s t ∧ t.getReg d = (if w32 then (s.getReg r).toUInt32.toUInt64 else s.getReg r) ∧ stk t = stk s := by
  cases w32 with
  | false =>
    obtain ⟨m', t, rfl, ⟨hc, rfl⟩, e⟩ := he.goes (Goes.live (goes_alu64Reg (P := fun t => t = wrote s d (s.getReg r) (s.pc + 1)) hver hi fun v hv => by cases hv; rfl))
    exact ⟨m', _, Nat.lt_succ_self m', e, wrote_moved hs hc, wrote_self hs hd, rfl⟩
  | true =>
    obtain ⟨m', t, rfl, ⟨hc, rfl⟩, e⟩ := he.goes (Goes.live (goes_alu32Reg (P := fun t => t = wrote s d (s.getReg r).toUInt32.toUInt64 (s.pc + 1)) hver hi fun v hv => by cases hv; rfl))
    exact ⟨m', _, Nat.lt_succ_self m', e, wrote_moved hs hc, wrote_self hs hd, rfl⟩
end

theorem trap_lost {X : Site} {sys : SyscallHandler} (hX : Placed X) {s : VmState} (h : isTrap X.Q s.pc = true) (hs : Sane s) {n : Nat} {sF : VmState} (he : Ends X.Q sys n s sF) : False := by
  simp only [isTrap, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨m, s1, -, rfl, e1⟩ := he.goes (goes_alu64Imm (P := fun t => t = wrote s 0 0 (s.pc + 1)) hX.qver h.1 fun v hv => by cases hv; rfl)
  obtain ⟨m, s2, -, f, -⟩ := e1.goes (goes_alu64Reg (P := fun _ => False) hX.qver h.2 fun v hv => by
    rw [wrote_self hs (by decide)] at hv
    cases hv)
  exact f


/-- A test whose other side is a trap: a run that ends well comes through. -/
theorem run_past {X : Site} (hX : Placed X) {sys : SyscallHandler} {s : VmState} {c : JmpCond} {d : Reg} {off : Int16} {m : Int32} (hi : X.Q.insns[s.pc]! = some (.jcc64Imm c d off m)) (ht : isTrap X.Q (jumpTargetPc s.pc off) = true)
    (hs : Sane s) {n : Nat} {sF : VmState} (he : Ends X.Q sys n s sF) (q : Reg) : ∃ m' t, m' < n ∧ Ends X.Q sys m' t sF ∧ Moved q 1 s t ∧ t.getReg q = s.getReg q ∧ stk t = stk s ∧ evalJcc64 c (s.getReg d) (sext32To64 m) = false := by
  obtain ⟨m', t, rfl, ⟨hc, rfl⟩, e⟩ := he.goes (Goes.live (goes_jcc64Imm (P := fun t => t = _) hi rfl))
  cases hv : evalJcc64 c (s.getReg d) (sext32To64 m) with
  | true => rw [hv, ite_eq_left rfl] at e; exact (trap_lost hX (s := jumped s (jumpTargetPc s.pc off)) ht (jumped_sane hs) e).elim
  | false =>
    rw [hv, ite_eq_right (by decide)] at e
    exact ⟨m', _, Nat.lt_succ_self m', e, ⟨jumped_sane hs, rfl, fun _ _ => rfl, rfl, cu_less hc, fun _ => rfl⟩, rfl, rfl, rfl⟩

/-- **Looking an address up**: a run that ends well has come to the load, and the address is one of the data. -/
theorem looks {X : Site} (hX : Placed X) {sys : SyscallHandler} {s : VmState} (hs : Sane s) {t : Reg} {w : MemWidth} {r : Reg} {off : Int16} (ht : t.toNat < 10) (hne : t ≠ r) (h : looksAt X s.pc t w r off = true)
    {n : Nat} {sF : VmState} (he : Ends X.Q sys n s sF) :
    ∃ m' u, m' < n ∧ Ends X.Q sys m' u sF ∧ Moved t 6 s u ∧ stk u = stk s ∧ ∃ v, roWord X.P (s.getReg r + offU off) w = some v := by
  unfold looksAt at h
  split at h
  · rename_i t1 r1 t2 t3 o1 hh t4 r2 t5 o2 lo t6 o3 hi i0 i1 i2 i3 i4 i5
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨a1, a2, a3, a4, a5, a6, b1, b2⟩, p1⟩, p2⟩, p3⟩, q1, q2, q3⟩ := h
    rw [a1, b1] at i0; rw [a2] at i1; rw [a3] at i2; rw [a4, b2] at i3; rw [a5] at i4; rw [a6] at i5
    have rne : r ≠ t := fun e => hne e.symm
    obtain ⟨n1, u1, l1, e1, m1, v1, k1⟩ := run_mov (w32 := false) hX.qver i0 hs (by omega) he
    obtain ⟨n2, u2, x, l2, e2, m2, hx, v2, k2⟩ := run_alu64Imm hX.qver (by rw [m1.pc]; exact i1) m1.sane (by omega) e1
    have m12 := m1.trans m2
    obtain ⟨n3, u3, l3, e3, m3, v3, k3, j3⟩ := run_past hX (by rw [m12.pc]; exact i2) (by rw [m12.pc]; exact p1) m2.sane e2 t
    have m13 := m12.trans m3
    obtain ⟨n4, u4, l4, e4, m4, v4, k4⟩ := run_mov (w32 := true) hX.qver (by rw [m13.pc]; exact i3) m3.sane (by omega) e3
    have m14 := m13.trans m4
    obtain ⟨n5, u5, l5, e5, m5, v5, k5, j5⟩ := run_past hX (by rw [m14.pc]; exact i4) (by rw [m14.pc]; exact p2) m4.sane e4 t
    have m15 := m14.trans m5
    obtain ⟨n6, u6, l6, e6, m6, v6, k6, j6⟩ := run_past hX (by rw [m15.pc]; exact i5) (by rw [m15.pc]; exact p3) m5.sane e5 t
    refine ⟨n6, u6, by omega, e6, m15.trans m6, by rw [k6, k5, k4, k3, k2, k1], ?_⟩
    -- the high half
    have e1 : u2.getReg t = s.getReg r >>> (32 &&& 63) := by rw [v2]; rw [v1] at hx; exact (Option.some.inj hx).symm
    have h1 : (s.getReg r).toNat / 2 ^ 32 = (sext32To64 hh).toNat := by
      have : (u2.getReg t != sext32To64 hh) = false := j3
      have : u2.getReg t = sext32To64 hh := by simpa using this
      rw [← this, e1, UInt64.toNat_shiftRight, show ((32 &&& 63 : UInt64).toNat % 64) = 32 from rfl, Nat.shiftRight_eq_div_pow]
    -- the low half
    have e2 : (u4.getReg t).toNat = (s.getReg r).toNat % 2 ^ 32 := by rw [v4, m13.regs r rne]; simp
    have h2 : (sext32To64 lo).toNat ≤ (s.getReg r).toNat % 2 ^ 32 := by
      have : ¬ (u4.getReg t < sext32To64 lo) := of_decide_eq_false j5
      rw [← e2]; exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp this)
    have h3 : (s.getReg r).toNat % 2 ^ 32 ≤ (sext32To64 hi).toNat := by
      have : ¬ (u5.getReg t > sext32To64 hi) := of_decide_eq_false j6
      rw [v5] at this
      rw [← e2]; exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp this)
    have hr := (s.getReg r).toNat_lt
    have hw := width_pos w
    have big : (s.getReg r).toNat < 0x200000000 + 32769 := by
      have : -32768 ≤ off.toInt := off.toBitVec.le_toInt
      omega
    have ea := add_off (x := s.getReg r) (off := off) (n := (s.getReg r).toNat) rfl (by omega) (by omega)
    generalize s.getReg r + offU off = va at ea
    unfold Site.dataHi at q2 q3
    unfold Site.dataLo at q1 q2 q3
    unfold roWord
    dsimp only
    generalize (if X.P.p.version = .v3 then (0 : UInt64) else X.P.roVaddr) = B at q1 q2 q3 ⊢
    have c1 : va < 0x200000000 := UInt64.lt_iff_toNat_lt.mpr (by rw [show (0x200000000 : UInt64).toNat = 0x200000000 from rfl]; omega)
    have c2 : B ≤ va := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [ite_eq_left ⟨c1, c2, by rw [UInt64.toNat_sub_of_le _ _ c2]; omega⟩]
    exact ⟨_, rfl⟩
  · cases h

end
end Trjitt.Decompile.TapeCode
