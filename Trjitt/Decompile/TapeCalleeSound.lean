-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeCalleeSim
import Trjitt.Decompile.TapeCalleeCount

/-!
# What the copy of a callee is worth

`callee_sound` recovers the exact instruction count from the stack counter.
Replay succeeds exactly up to the replay limit. Agreement with the copy is
restricted to registers certified by `gives`, including r0 when it is live.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

section
variable {X : Site} {iv : Array UInt64} {s0 s : VmState} {a : ASt} {k : Nat} {r : RSt}

/-! ## The list -/

theorem framesLe_sound {F0 : List CallFrame} : ∀ {fs gs : List AFrame} {xs ys : List CallFrame}, framesLe fs gs = true → FramesAre X F0 fs xs ys → FramesAre X F0 gs xs ys ∧ gs.length = fs.length
  | [], [], _, _, _, h => ⟨h, rfl⟩
  | f :: fs, g :: gs, x :: xs, y :: ys, hl, h => by
    simp only [framesLe, AFrame.le, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5, l6, l7⟩, hl⟩ := hl
    obtain ⟨⟨e1, e2, e3, e4, e5, e6, e7, e8⟩, h⟩ := h
    obtain ⟨i1, i2⟩ := framesLe_sound hl h
    exact ⟨⟨⟨e1.trans l6, e2.trans l7, e3.trans l5, by rw [e4, i2], e5.le l1, e6.le l2, e7.le l3, e8.le l4⟩, i1⟩, by simp [i2]⟩
  | [], _ :: _, _, _, hl, _ => by cases hl
  | _ :: _, [], _, _, hl, _ => by cases hl
  | _ :: _, _ :: _, [], _, _, h => h.elim
  | _ :: _, _ :: _, _ :: _, [], _, h => h.elim

/-- What says less is true as well. -/
theorem Runs.le {b : ASt} (h : Runs X iv s0 a k r s) (hl : a.le b = true) : Runs X iv s0 b k r s := by
  simp only [ASt.le, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hl
  obtain ⟨⟨⟨⟨⟨⟨l1, l2, l3, l4⟩, l5⟩, l6⟩, l7⟩, l8⟩, l9⟩ := hl
  obtain ⟨f1, f2⟩ := framesLe_sound l7 h.frames
  refine ⟨h.sane, l6, h.pc.trans l1, h.cpc.trans l2, h.rsz, fun d hd => (h.regs d hd).le (l5 _ hd), h.fp.trans l3, by rw [f2]; exact h.cfp, by rw [f2]; exact h.depth, f1, ?_, by rw [← l4]; exact h.cnt, h.room, h.rest⟩
  have get := ownLe_sound l8
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, h.mems.size, h.mems.outv, fun i hi => h.mems.outs i (by simpa using l9 i hi), h.mems.ins, h.mems.low⟩
  · obtain ⟨v, hv, -⟩ := get e he
    exact ownGet_high h.mems.high hv
  · obtain ⟨v, hv, -⟩ := get e he
    exact ownGet_apart h.mems.apart hv
  · obtain ⟨v, hv, hle⟩ := get e he
    obtain ⟨g1, g2⟩ := ownGet_sound h.mems.own hv
    refine ⟨g1, fun c hc => ?_⟩
    rw [hc] at hle
    cases v with
    | k d => simp only [AV.le, beq_iff_eq] at hle; subst hle; exact g2 _ rfl
    | _ => cases hle

theorem follow_sound {nodes : Array Node} : ∀ {l : List ASt} {js : List Nat}, follow nodes l js = true → ∀ b ∈ l, ∃ j, j < nodes.size ∧ b.le nodes[j]!.st = true
  | [], _, _, b, hb => by cases hb
  | _ :: _, [], h, _, _ => by cases h
  | a :: l, j :: js, h, b, hb => by
    simp only [follow, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨j, h.1.1, h.1.2⟩
    · exact follow_sound h.2 b hb

/-- What holds of the machine `s'` at the callee's own exit, against a re-run state `r'` and a count `k'`. These are invariants only:
that the re-run reaches `r'` after `k'` instructions is `list_sound`, and `ReplayResult` in `callee_sound`. -/
structure Back (X : Site) (iv : Array UInt64) (s0 : VmState) (k' : Nat) (r' : RSt) (s' : VmState) : Prop where
  sane : Sane s'
  frames : s'.frames = s0.frames
  outs : ∀ i, i < X.c.outs.size → ∃ v, r'.out.getD i none = some v ∧ readM (stk s') (rel X.c.outs[i]!.1.toNat) X.c.outs[i]!.2 = v
  size : r'.out.size = X.c.outs.size
  low : ∀ j, j < rel X.low → ¬ (rel X.cnt ≤ j ∧ j < rel X.cnt + 8) → ¬ (rel X.tmp ≤ j ∧ j < rel X.tmp + 8) → stk s' j = stk s0 j
  cnt : readM (stk s') (rel X.cnt) .b8 = k'.toUInt64
  small : k' < 2 ^ 63
  rest : { s'.mem with stack := s0.mem.stack } = s0.mem

theorem live_cu {prog : VerifiedProgram} {sys : SyscallHandler} {n : Nat} {s sF : VmState} (h : Ends prog sys n s sF) : 0 < s.cu.toInt := by
  by_cases c : s.cu ≤ 0
  · obtain ⟨m, t, -, hp, -⟩ := h.goes (P := fun _ => False) (.inl ⟨_, _, by unfold stepInsn; rw [ite_eq_left c], by decide⟩)
    exact hp.elim
  · simpa using Int64.lt_iff_toInt_lt.mp (Int64.not_le.mp c)

theorem due_back {d k : Nat} {l : Nat} (h : d ≤ k) (hl : l ≤ d) : (k + 1 - d).toUInt64 + (d - l).toUInt64 = (k + 1 - l).toUInt64 := by
  rw [Nat.toUInt64_eq, Nat.toUInt64_eq, Nat.toUInt64_eq, ← UInt64.ofNat_add]; congr 1; omega

theorem ten_ne {q : Reg} (hq : q.toNat < 10) : (10 : Reg) ≠ q := fun e => by rw [← e] at hq; exact absurd hq (by decide)

/-- The counter was brought up to date. -/
theorem counted2 (hX : Placed X) (h : Runs X iv s0 a k r s) {q : Reg} {n : Nat} {t : VmState} (hm : Moved q n s t) (hs : ∃ x y, stk t = writeM (writeM (stk s) (rel X.tmp) .b8 x) (rel X.cnt) .b8 y)
    {b : ASt} (hc : readM (stk t) (rel X.cnt) .b8 = (k + 1 - b.due).toUInt64) (hb : b.pc = a.pc ∧ b.fp = a.fp ∧ b.frames = a.frames ∧ b.own = a.own ∧ b.outs = a.outs ∧ b.due ≤ k ∧ b.regs.size = 10)
    (hpc : t.pc = b.cpc) (hr : ∀ d : Reg, d.toNat < 10 → (b.av d).Is (r.reg d) (t.getReg d)) (h10 : t.getReg 10 = s.getReg 10) : Runs X iv s0 b k r t := by
  obtain ⟨x, y, e⟩ := hs
  exact h.quiet hb hm.sane hpc hr h10 hm.frames (by rw [e]; exact (h.mems.scratch hX (.inr rfl) x).scratch hX (.inl rfl) y) hc hm.cu ((hm.rest _).trans h.rest)

theorem counted (hX : Placed X) (h : Runs X iv s0 a k r s) {q : Reg} {n : Nat} {t : VmState} (hm : Moved q n s t) (hs : ∃ y, stk t = writeM (stk s) (rel X.cnt) .b8 y)
    {b : ASt} (hc : readM (stk t) (rel X.cnt) .b8 = (k + 1 - b.due).toUInt64) (hb : b.pc = a.pc ∧ b.fp = a.fp ∧ b.frames = a.frames ∧ b.own = a.own ∧ b.outs = a.outs ∧ b.due ≤ k ∧ b.regs.size = 10)
    (hpc : t.pc = b.cpc) (hr : ∀ d : Reg, d.toNat < 10 → (b.av d).Is (r.reg d) (t.getReg d)) (h10 : t.getReg 10 = s.getReg 10) : Runs X iv s0 b k r t := by
  obtain ⟨y, e⟩ := hs
  exact h.quiet hb hm.sane hpc hr h10 hm.frames (by rw [e]; exact h.mems.scratch hX (.inl rfl) y) hc hm.cu ((hm.rest _).trans h.rest)

/-- Where the re-run returns, the callee has left all its frames, by its exit. -/
theorem at_exit (h : Runs X iv s0 a k r s) {i : Insn} (hi : X.P.p.insns[a.pc]! = some i) (hn : a.pc < X.P.p.numSlots) (hr : rstep X.P X.c iv r = some (.inr r)) : i = .exit ∧ a.frames = [] := by
  rw [r_step h hi hn] at hr
  cases i with
  | exit =>
    refine ⟨rfl, ?_⟩
    simp only [rexec] at hr
    split at hr
    · cases hr
    · rename_i hf
      exact List.length_eq_zero_iff.mp (by have := h.depth; omega)
  | alu64Imm | alu64Reg | alu32Imm | alu32Reg | ldx | stx | stImm => simp only [rexec, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at hr
  | _ => simp only [rexec] at hr; first | cases hr | (split at hr <;> cases hr)

/-- The load behind a look: `u` is the machine there, `s` as it was before. -/
theorem table_load {sys : SyscallHandler} (hX : Placed X) (hs0 : s0.mem.stack.vaddr = 0x200000000) (hD : DataAt X.P X.Q.cfg s0.mem) (h : Runs X iv s0 a k r s) {b : ASt} {u : VmState} (h1 : Runs X iv s0 b k r u) (hpc : b.pc = a.pc)
    {w : MemWidth} {d q : Reg} {off : Int16} (hi : X.P.p.insns[a.pc]! = some (.ldx w d q off)) (hn : a.pc < X.P.p.numSlots) (hq : q.toNat < 10) (hu : a.av q ≠ .unset) (hreg : u.getReg q = s.getReg q)
    (hld : X.Q.insns[b.cpc]! = some (.ldx w d q off)) {v : UInt64} (hv : roWord X.P (s.getReg q + offU off) w = some v) {z : ASt} {c : Nat} (hz : { z with cpc := c } = b) {j : Nat} (hj : z.cpc + j = b.cpc + 1) {l : List ASt} (hl : z.put d (some .any) 1 j = some l)
    {n : Nat} {sF : VmState} (he : Ends X.Q sys n u sF) :
    ∃ m b' s1, b' ∈ l ∧ m < n ∧ Ends X.Q sys m s1 sF ∧ ∃ y, rstep X.P X.c iv r = some (.inl ((r.set d y).go (r.pc + 1))) ∧ Runs X iv s0 b' (k + 1) ((r.set d y).go (r.pc + 1)) s1 := by
  have rv : r.reg q = s.getReg q := by
    have := h.regs q hq
    cases ha : a.av q with
    | unset => exact absurd ha hu
    | any => rw [ha] at this; exact this
    | k c => rw [ha] at this; exact this.1.trans this.2.symm
  unfold ASt.put at hl
  split at hl
  · rename_i hd
    cases hl
    obtain ⟨m', s1, rfl, ⟨hc, y, hy, rfl⟩, e2⟩ := he.goes (Goes.live (goes_ldx (P := fun s' => ∃ y, u.mem.loadWithCfg X.Q.cfg w (u.getReg q + offU off) = some y ∧ s' = wrote u d y (u.pc + 1)) (by rw [h1.cpc]; exact hld) fun y hy => ⟨y, hy, rfl⟩))
    rw [hreg] at hy
    have ev := h1.data hs0 hX.gap hD hv hy
    subst ev
    have own : ownPlace X.P X.c (s.getReg q + offU off) w = some false := by
      unfold ownPlace
      have lo := roWord_low hv
      have p1 := hX.own; have p2 := hX.low
      rw [ite_eq_right (fun hh => by
        have a1 := UInt64.le_iff_toNat_le.mp hh.1
        have a2 := UInt64.lt_iff_toNat_lt.mp lo
        rw [show (0x200000000 : UInt64).toNat = 0x200000000 from rfl] at a2
        have := stackAt_eq
        omega)]
    have hstep : rstep X.P X.c iv r = some (.inl ((r.set d y).go (r.pc + 1))) := by
      rw [r_step h hi hn]
      simp only [rexec, rv, rload_data own hv]; rfl
    have h2 := h1.put hc hd (v := .any) (x := y) (y := y) rfl (n := 1) (m := 1)
    refine ⟨m', _, _, List.mem_singleton.mpr rfl, Nat.lt_succ_self m', e2, y, hstep, ?_⟩
    have e : (z.set d .any).to (z.pc + 1) (z.cpc + j) = (b.set d .any).to (b.pc + 1) (b.cpc + 1) := by rw [hj, ← hz]; rfl
    rw [e]; exact h2
  · cases hl

/-- From any state on the list, a run that ends well comes back, and the re-run ends. -/
theorem list_sound {sys : SyscallHandler} {nodes : Array Node} (hX : Placed X) (h0 : 0 < s0.frames.size) (hs0 : s0.mem.stack.vaddr = 0x200000000) (hD : X.mapped = true → DataAt X.P X.Q.cfg s0.mem) (hN : ∀ nd ∈ nodes, nodeOk X nodes nd = true) : ∀ (n : Nat) (nd : Node) (k : Nat) (r : RSt) (s sF : VmState),
    nd ∈ nodes → Runs X iv s0 nd.st k r s → Ends X.Q sys n s sF →
      ∃ m k' r' s', m < n ∧ Back X iv s0 k' r' s' ∧ Ends X.Q sys m (returned s' s'.frames.back!) sF ∧ k ≤ k' ∧ (∀ N, k' ≤ k + N → rrun X.P X.c iv N k r = some (k', r')) ∧
        (∀ q : Reg, q.toNat < 10 → gives X nodes q = true → r'.reg q = s'.getReg q) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro nd k r s sF hmem h he
  have hnd := hN nd hmem
  unfold nodeOk at hnd
  rw [Bool.and_eq_true] at hnd
  obtain ⟨-, hnd⟩ := hnd
  cases hl : nd.succ X with
  | none => rw [hl] at hnd; cases hnd
  | some l =>
  rw [hl] at hnd
  dsimp only at hnd
  -- on to a state of the list
  have go : ∀ {m : Nat} {b : ASt} {k1 : Nat} {r1 : RSt} {s1 : VmState}, m < n → b ∈ l → Runs X iv s0 b k1 r1 s1 → Ends X.Q sys m s1 sF →
      ∃ m' k' r' s', m' < m ∧ Back X iv s0 k' r' s' ∧ Ends X.Q sys m' (returned s' s'.frames.back!) sF ∧ k1 ≤ k' ∧ (∀ N, k' ≤ k1 + N → rrun X.P X.c iv N k1 r1 = some (k', r')) ∧
        (∀ q : Reg, q.toNat < 10 → gives X nodes q = true → r'.reg q = s'.getReg q) := fun {m b k1 r1 s1} hm hb hr1 he1 => by
    obtain ⟨j, hj, hle⟩ := follow_sound hnd b hb
    exact ih m hm nodes[j]! k1 r1 s1 sF (by rw [getElem!_pos nodes j hj]; exact Array.getElem_mem hj) (hr1.le hle) he1
  unfold Node.succ at hl
  dsimp only at hl
  split at hl
  · -- a trap
    split at hl
    · rename_i ht; exact (trap_lost hX (by rw [h.cpc]; exact ht) h.sane he).elim
    · cases hl
  · -- an instruction
    split at hl
    · rename_i i q hi hq
      split at hl
      · rename_i hn
        obtain ⟨m, s1, rfl, hs1, e1⟩ := he.goes (astep_sound (sys := sys) hX h0 hs0 hD h hi hq hn hl)
        rcases hs1 with (⟨b, hb, r1, hr1, hs1⟩ | ⟨g1, g2, g3, g4, g5⟩) | hlost
        · obtain ⟨m', k', r', s', w1, w2, w3, w4, w5, w6⟩ := go (Nat.lt_succ_self m) hb hs1 e1
          refine ⟨m', k', r', s', by omega, w2, w3, by omega, fun N hN' => ?_, w6⟩
          cases N with
          | zero => omega
          | succ N => rw [rrun, hr1]; exact w5 N (by omega)
        · refine ⟨m, k + 1, r, s, by omega, ⟨h.sane, g3, fun i hi => ?_, h.mems.size, h.mems.low, g4, ?_, h.rest⟩, by rw [← g2]; exact e1, by omega, fun N hN' => ?_, fun q hq10 hz => ?_⟩
          · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (g5 i hi)
            exact ⟨v, hv, h.mems.outv i v hi hv⟩
          · have := h.room; have := live_cu he; omega
          · cases N with
            | zero => omega
            | succ N => rw [rrun, g1]
          · unfold gives at hz
            rw [Array.all_eq_true_iff_forall_mem] at hz
            have hz := hz nd hmem
            obtain ⟨x1, x2⟩ := at_exit h hi hn g1
            simp only [x1, x2, hi, List.isEmpty_nil, decide_true, Bool.and_true, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not] at hz
            have := h.regs q hq10
            cases hv : nd.st.av q with
            | unset => exact absurd hv hz
            | any => rw [hv] at this; exact this
            | k c => rw [hv] at this; exact this.1.trans this.2.symm
        · exact (trap_lost hX hlost.1 hlost.2 e1).elim
      · cases hl
    · cases hl
  · -- looking something up in the program's data, with a register that holds nothing
    rename_i t hk
    split at hl
    · rename_i w d q off hi
      split at hl
      · rename_i hh
        obtain ⟨hm, hn, hne, ht, hq, hu, hlook, hld⟩ := hh
        obtain ⟨m, u, l1, e1, mv, ks, v, hv⟩ := looks hX h.sane ht hne (by rw [h.cpc]; exact hlook) he
        have h1 : Runs X iv s0 { nd.st.set t .unset with cpc := nd.st.cpc + 6 } k r u := h.quiet (b := { nd.st.set t .unset with cpc := nd.st.cpc + 6 }) ⟨rfl, rfl, rfl, rfl, rfl, h.cnt.1, av_size t .unset h.asz⟩ mv.sane (by rw [mv.pc, h.cpc])
          (fun e he => by
            show ((nd.st.set t .unset).av e).Is _ _
            rw [av_set h.asz ht]
            split
            · trivial
            · rename_i ne; rw [mv.regs e ne]; exact h.regs e he) (mv.regs 10 (ten_ne ht)) mv.frames (by rw [ks]; exact h.mems) (by rw [ks]; exact h.cnt.2) mv.cu ((mv.rest _).trans h.rest)
        obtain ⟨m', b, s1, hb, l2, e2, y, g1, g2⟩ := table_load hX hs0 (hD hm) h h1 rfl hi hn hq hu (mv.regs q (fun e => hne e.symm)) hld hv (z := nd.st.set t .unset) rfl rfl hl e1
        obtain ⟨m2, k', r', s', w1, w2, w3, w4, w5, w6⟩ := go (by omega : m' < n) hb g2 e2
        refine ⟨m2, k', r', s', by omega, w2, w3, by omega, fun N hN' => ?_, w6⟩
        cases N with
        | zero => omega
        | succ N => rw [rrun, g1]; exact w5 N (by omega)
      · cases hl
    · cases hl
  · -- ... and with one put aside
    rename_i t hk
    split at hl
    · rename_i w d q off b1 o1 c1 o2 hi i1 i2
      split at hl
      · rename_i hh
        obtain ⟨hm, hn, hne, ht, hq, hu, q2, q3, q4, q5, hlook, hld⟩ := hh
        rw [q2] at i1; rw [q3] at i2
        have p2 := hX.low; have p3 := hX.cnt; have es := stackAt_eq
        have s_lo : stackAt ≤ X.low := Nat.le_trans (Nat.le_add_right stackAt 4096) p2.1
        have big : stackAt ≤ X.tmp ∧ X.tmp < 0x300000000 :=
          ⟨Nat.le_trans s_lo p3.2.2.1, by have h2 := p3.2.2.2.1; unfold stackLen at h2; omega⟩
        have fit : rel X.tmp + MemWidth.b8.bytes.toNat ≤ stackLen := by
          rw [bytes_b8]; have h1 := p3.2.2.1; have h2 := p3.2.2.2.1; unfold rel; omega
        have ne := ten_ne ht
        obtain ⟨m1, t1, l1, e1, g1, r1, k1⟩ := run_stx hX.gap (by rw [h.cpc]; exact i1) h.sane t (o := rel X.tmp) (by rw [h.cfp]; exact at_sound q4 big) fit he
        obtain ⟨m3, u, l3, e3, mv, ks, v, hv⟩ := looks hX g1.sane ht hne (by rw [g1.pc, h.cpc]; exact hlook) e1
        obtain ⟨m4, t4, l4, e4, g4, r4, k4⟩ := run_ldx hX.gap (by rw [mv.pc, g1.pc, h.cpc]; exact i2) mv.sane (by omega) (o := rel X.tmp) (by rw [mv.regs 10 ne, g1.regs 10 ne, h.cfp]; exact at_sound q5 big) fit e3
        have mv' := (g1.trans mv).trans g4
        have back : t4.getReg t = s.getReg t := by rw [r4, ks, k1, readM_self, trunc_b8]
        have ap : rel X.cnt + 8 ≤ rel X.tmp ∨ rel X.tmp + 8 ≤ rel X.cnt := by unfold rel; omega
        have ks' : stk t4 = writeM (stk s) (rel X.tmp) .b8 (s.getReg t) := by rw [k4, ks, k1]
        have hq' : (s.getReg q) = t1.getReg q := (g1.regs q (fun e => hne e.symm)).symm
        rw [← hq'] at hv
        have h1 : Runs X iv s0 { nd.st with cpc := nd.st.cpc + 8 } k r t4 := h.quiet (b := { nd.st with cpc := nd.st.cpc + 8 }) ⟨rfl, rfl, rfl, rfl, rfl, h.cnt.1, h.asz⟩ mv'.sane (by rw [mv'.pc, h.cpc])
          (fun e he => by
            by_cases e' : e = t
            · subst e'; rw [back]; exact h.regs e he
            · rw [mv'.regs e e']; exact h.regs e he) (mv'.regs 10 ne) mv'.frames (by rw [ks']; exact h.mems.scratch hX (.inr rfl) _)
          (by rw [ks', readM_off (by rw [bytes_b8]; omega)]; exact h.cnt.2) mv'.cu ((mv'.rest _).trans h.rest)
        obtain ⟨m', b, s1, hb, l5, e5, y, z1, z2⟩ := table_load hX hs0 (hD hm) h h1 rfl hi hn hq hu (mv'.regs q (fun e => hne e.symm)) hld hv (z := nd.st) rfl rfl hl e4
        obtain ⟨m6, k', r', s', w1, w2, w3, w4, w5, w6⟩ := go (by omega : m' < n) hb z2 e5
        refine ⟨m6, k', r', s', by omega, w2, w3, by omega, fun N hN' => ?_, w6⟩
        cases N with
        | zero => omega
        | succ N => rw [rrun, z1]; exact w5 N (by omega)
      · cases hl
    · cases hl
  · -- counting, in a register that holds nothing
    rename_i q left hk
    split at hl
    · rename_i hq
      cases hl
      have hdue := h.cnt.1
      obtain ⟨m, t, w1, w2, w3, w4⟩ := counts hX h.sane h.cfp hq.1 (by rw [h.cpc]; exact hq.2.2) he
      obtain ⟨m', k', r', s', u1, u2⟩ := go w1 (List.mem_singleton.mpr rfl) (counted hX h w3 ⟨_, w4⟩ (by rw [w4, readM_self, trunc_b8, h.cnt.2]; exact due_back h.cnt.1 hq.2.1)
        (b := { nd.st.set q .unset with cpc := nd.st.cpc + 3, due := left }) ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_trans hq.2.1 hdue, av_size q .unset h.asz⟩ (by rw [w3.pc, h.cpc]) (fun d hd => by
          show ((nd.st.set q .unset).av d).Is _ _
          rw [av_set h.asz hq.1]
          split
          · trivial
          · rename_i e; rw [w3.regs d e]; exact h.regs d hd) (w3.regs 10 (ten_ne hq.1))) w2
      exact ⟨m', k', r', s', by omega, u2⟩
    · cases hl
  · -- counting, with a register put aside
    rename_i q left hk
    split at hl
    · rename_i b1 o1 c1 o2 h1 h2
      split at hl
      · rename_i hq
        obtain ⟨q1, q2, q3, q4, q5, hle, q6⟩ := hq
        cases hl
        rw [q2] at h1; rw [q3] at h2
        have p2 := hX.low; have p3 := hX.cnt; have es := stackAt_eq
        have s_lo : stackAt ≤ X.low := Nat.le_trans (Nat.le_add_right stackAt 4096) p2.1
        have big : stackAt ≤ X.tmp ∧ X.tmp < 0x300000000 :=
          ⟨Nat.le_trans s_lo p3.2.2.1, by have h2 := p3.2.2.2.1; unfold stackLen at h2; omega⟩
        have fit : rel X.tmp + MemWidth.b8.bytes.toNat ≤ stackLen := by
          rw [bytes_b8]; have h1 := p3.2.2.1; have h2 := p3.2.2.2.1; unfold rel; omega
        have ne := ten_ne q1
        obtain ⟨m1, t1, l1, e1, g1, r1, k1⟩ := run_stx hX.gap (by rw [h.cpc]; exact h1) h.sane q (o := rel X.tmp) (by rw [h.cfp]; exact at_sound q4 big) fit he
        obtain ⟨m2, t2, l2, e2, g2, k2⟩ := counts hX g1.sane (by rw [g1.regs 10 ne]; exact h.cfp) q1 (by rw [g1.pc, h.cpc]; exact q6) e1
        obtain ⟨m3, t3, l3, e3, g3, r3, k3⟩ := run_ldx hX.gap (by rw [g2.pc, g1.pc, h.cpc]; exact h2) g2.sane (by omega) (o := rel X.tmp)
          (by rw [g2.regs 10 ne, g1.regs 10 ne, h.cfp]; exact at_sound q5 big) fit e2
        have ap : rel X.cnt + 8 ≤ rel X.tmp ∨ rel X.tmp + 8 ≤ rel X.cnt := by unfold rel; omega
        have w4 : stk t3 = writeM (writeM (stk s) (rel X.tmp) .b8 (s.getReg q)) (rel X.cnt) .b8 (readM (stk s) (rel X.cnt) .b8 + (nd.st.due - left).toUInt64) := by
          rw [k3, k2, k1, readM_off (by rw [bytes_b8]; omega)]
        have back : t3.getReg q = s.getReg q := by
          rw [r3, k2, readM_off (by rw [bytes_b8]; omega), k1, readM_self, trunc_b8]
        have w3 := (g1.trans g2).trans g3
        obtain ⟨m', k', r', s', u1, u2⟩ := go (by omega : m3 < n) (List.mem_singleton.mpr rfl) (counted2 hX h w3 ⟨_, _, w4⟩ (by rw [w4, readM_self, trunc_b8, h.cnt.2]; exact due_back h.cnt.1 hle)
          (b := { nd.st with cpc := nd.st.cpc + 5, due := left }) ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_trans hle h.cnt.1, h.asz⟩ (by rw [w3.pc, h.cpc]) (fun d hd => by
            by_cases e : d = q
            · subst e; rw [back]; exact h.regs d hd
            · rw [w3.regs d e]; exact h.regs d hd) (w3.regs 10 ne)) e3
        exact ⟨m', k', r', s', by omega, u2⟩
      · cases hl
    · cases hl

theorem small_reg {d : Reg} (h : d.toNat < 10) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by
  have : d.toNat = 0 ∨ d.toNat = 1 ∨ d.toNat = 2 ∨ d.toNat = 3 ∨ d.toNat = 4 ∨ d.toNat = 5 ∨ d.toNat = 6 ∨ d.toNat = 7 ∨ d.toNat = 8 ∨ d.toNat = 9 := by omega
  rcases this with e | e | e | e | e | e | e | e | e | e
  · exact .inl (UInt8.toNat_inj.mp e)
  · exact .inr (.inl (UInt8.toNat_inj.mp e))
  · exact .inr (.inr (.inl (UInt8.toNat_inj.mp e)))
  · exact .inr (.inr (.inr (.inl (UInt8.toNat_inj.mp e))))
  · exact .inr (.inr (.inr (.inr (.inl (UInt8.toNat_inj.mp e)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (UInt8.toNat_inj.mp e))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (UInt8.toNat_inj.mp e)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UInt8.toNat_inj.mp e))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UInt8.toNat_inj.mp e)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (UInt8.toNat_inj.mp e)))))))))

/-- The re-run as it starts. -/
def begun (c : CallSpec) (rv : Array UInt64) : RSt :=
  { pc := c.entry, regs := #[0, rv.getD 0 0, rv.getD 1 0, rv.getD 2 0, rv.getD 3 0, rv.getD 4 0, 0, 0, 0, 0, c.r10], frames := #[], own := {}, out := Array.replicate c.outs.size none }

/-- A run that reached its exit at count endCount cannot have
reached it on a smaller allowance. -/
private theorem too_short {P : Prog} {c : CallSpec} {endCount : Nat} {t : RSt} :
    ∀ (fuel budget k : Nat) (r : RSt), rrun P c iv budget k r = some (endCount, t) →
      k + fuel < endCount → rrun P c iv fuel k r = none := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    rintro (_ | budget) k r run lt
    · cases run
    rw [rrun] at run ⊢
    cases e : rstep P c iv r with
    | none => rfl
    | some next =>
      rw [e] at run
      cases next with
      | inl r' => exact ih budget (k + 1) r' run (by omega)
      | inr t' => cases run; omega

/-- The counter in the copy is the admission check for bounded replay.
The returned register suffix uses precisely the live registers of the copy. -/
structure ReplayResult (X : Site) (nodes : Array Node) (rv iv : Array UInt64)
    (k : Nat) (r : RSt) (s : VmState) : Prop where
  count : (readM (stk s) (rel X.cnt) .b8).toNat = k
  exactFuel : ∀ fuel, rrun X.P X.c iv fuel 0 (begun X.c rv) =
    if k ≤ fuel then some (k, r) else none
  result : replay X.P X.c rv iv = if k ≤ replayLimit then
    some (k, r.reg 0, (r.out.map fun v => v.getD 0) ++ (X.c.rets.map r.reg).toArray) else none
  live : ∀ q : Reg, q.toNat < 10 → gives X nodes q = true → r.reg q = s.getReg q

theorem ReplayResult.admitted {nodes : Array Node} {rv : Array UInt64}
    (h : ReplayResult X nodes rv iv k r s) :
    (replay X.P X.c rv iv).isSome = true ↔ (readM (stk s) (rel X.cnt) .b8).toNat ≤ replayLimit := by
  rw [h.count, h.result]
  by_cases hk : k ≤ replayLimit <;> simp [hk]

theorem ReplayResult.live_result {nodes : Array Node} {rv : Array UInt64}
    (h : ReplayResult X nodes rv iv k r s) (limit : (readM (stk s) (rel X.cnt) .b8).toNat ≤ replayLimit)
    (zero : gives X nodes 0 = true) (rets : ∀ q ∈ X.c.rets, q.toNat < 10 ∧ gives X nodes q = true) :
    replay X.P X.c rv iv = some (k, s.getReg 0, (r.out.map fun v => v.getD 0) ++ (X.c.rets.map s.getReg).toArray) := by
  have ret : X.c.rets.map r.reg = X.c.rets.map s.getReg :=
    List.map_congr_left fun q hq => h.live q (rets q hq).1 (rets q hq).2
  rw [h.count] at limit
  rw [h.result, ite_eq_left limit, ret, h.live 0 (by decide) zero]

/-- **A copy that comes back is the callee.** `s0`: the machine has just entered it, with the values `rv` in the registers `r1 .. r5` as
the notes say, the cells `iv` in the stack, and 1 in the counter. -/
theorem callee_sound {sys : SyscallHandler} {args : List AV} {cpc : Nat} {nodes : Array Node} (hok : calleeOk X args cpc nodes = true) {rv : Array UInt64}
    (hs : Sane s0) (hpc : s0.pc = cpc) (h10 : s0.getReg 10 = X.cfp 0) (h0 : 0 < s0.frames.size) (hargs : ∀ i, i < 5 → (args.getD i .unset).Is (rv.getD i 0) (s0.getReg (i + 1).toUInt8))
    (hins : ∀ i, i < X.c.ins.size → readM (stk s0) (rel (inCells X.c)[i]!.1.toNat) (inCells X.c)[i]!.2 = iv.getD i 0) (hcnt : readM (stk s0) (rel X.cnt) .b8 = 1)
    (hD : X.mapped = true → DataAt X.P X.Q.cfg s0.mem)
    {n : Nat} {sF : VmState} (he : Ends X.Q sys n s0 sF) :
    ∃ m k' r' s', m < n ∧ Back X iv s0 k' r' s' ∧ Ends X.Q sys m (returned s' s0.frames.back!) sF ∧
      ReplayResult X nodes rv iv k' r' s' := by
  simp only [calleeOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨o1, o2, o3⟩, o4⟩, o5⟩ := hok
  have hX := Site.ok_placed o1
  rw [Array.all_eq_true_iff_forall_mem] at o5
  have regs : ∀ d : Reg, d.toNat < 10 → ((startOf X.c args cpc).av d).Is ((begun X.c rv).reg d) (s0.getReg d) := fun d hd => by
    rcases small_reg hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · exact hargs 0 (by decide)
    · exact hargs 1 (by decide)
    · exact hargs 2 (by decide)
    · exact hargs 3 (by decide)
    · exact hargs 4 (by decide)
    all_goals trivial
  have hm : Mems X iv (stk s0) [] [] (begun X.c rv) (stk s0) :=
    { high := fun _ he => absurd he List.not_mem_nil
      apart := fun _ he => absurd he List.not_mem_nil
      own := fun _ he => absurd he List.not_mem_nil
      size := by simp [begun]
      outv := fun i v hi hv => by
        have : (begun X.c rv).out.getD i none = none := by
          show (Array.replicate X.c.outs.size (none : Option UInt64)).getD i none = none
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hi]
        rw [this] at hv; cases hv
      outs := fun _ he => absurd he List.not_mem_nil
      ins := fun i hi _ => hins i hi
      low := fun _ _ _ _ => rfl }
  have start : Runs X iv s0 (startOf X.c args cpc) 0 (begun X.c rv) s0 :=
    { sane := hs, asz := rfl, pc := rfl, cpc := hpc, rsz := rfl, regs := regs, fp := rfl, cfp := h10, depth := rfl, frames := rfl, mems := hm, cnt := ⟨Nat.le_refl _, hcnt⟩
      room := by have := s0.cu.toInt_lt; simpa using this
      rest := rfl }
  obtain ⟨m, k', r', s', w1, w2, w3, w4, w5, w6⟩ := list_sound (sys := sys) hX h0 hs.base hD (fun nd hnd => o5 nd hnd) n nodes[0]! 0 (begun X.c rv) s0 sF (by rw [getElem!_pos nodes 0 o3]; exact Array.getElem_mem o3) (start.le o4) he
  have run : ∀ fuel, rrun X.P X.c iv fuel 0 (begun X.c rv) =
      if k' ≤ fuel then some (k', r') else none := by
    intro fuel
    split
    · exact w5 fuel (by omega)
    · exact too_short fuel k' 0 _ (w5 k' (by omega)) (by omega)
  refine ⟨m, k', r', s', w1, w2, by rw [← w2.frames]; exact w3, ?_, run, ?_, w6⟩
  · rw [w2.cnt]
    exact UInt64.toNat_ofNat_of_lt' (by have := w2.small; unfold UInt64.size; omega)
  · have eq : replay X.P X.c rv iv = (rrun X.P X.c iv replayLimit 0 (begun X.c rv)).map fun (k, s) =>
        (k, s.regs[0]!, (s.out.map fun v => v.getD 0) ++ (X.c.rets.map s.reg).toArray) := rfl
    rw [eq, run]
    split <;> rfl

namespace ReturnExample

def code : VerifiedProgram := {
  version := .v0, cfg := { enableStackFrameGaps := false }, entryPc := 0, numSlots := 2
  insns := #[some .exit, some .exit], isLeader := #[true, true], blocks := #[], pcToBlock := #[] }
def site : Site := {
  P := ⟨code, .empty, 0⟩, Q := code, low := 0x200001000, fp0 := 0x200002000
  cnt := 0x200001000, tmp := 0x200001008
  c := { prog := 0, entry := 0, regs := #[0], r10 := 0x200002000, ownLo := 0x200002000
         ins := #[], outs := #[], rets := [1] } }
def args : List AV := [.any, .unset, .unset, .unset, .unset]
def nodes : Array Node := #[⟨startOf site.c args 0, .run, []⟩]
def base : VmState := {
  regs := #[99, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0x200002000], pc := 0, cu := 3
  frames := #[⟨0, 0, 0, 0, 0x200001000, 1⟩]
  mem := { (default : GuestMem) with stack := ⟨0x200000000, ⟨Array.replicate stackLen 0⟩, true⟩ } }
def start := stored base (rel site.cnt) .b8 1 0
def finish := { returned start start.frames.back! with cu := 0 }

/-- A real two-exit run, with r1 live and a deliberately different dead r0. -/
theorem callee_sound_nonvacuous :
    calleeOk site args 0 nodes = true ∧ gives site nodes 1 = true ∧ gives site nodes 0 = false ∧
    Ends code defaultSyscallHandler 2 start finish ∧
    replay site.P site.c #[37] #[] = some (1, 0, #[37]) ∧ finish.getReg 0 = 99 ∧
    ∃ k r s, Back site #[] start k r s ∧ ReplayResult site nodes #[37] #[] k r s ∧ r.reg 1 = s.getReg 1 := by
  have h : Sane base := ⟨Nat.le_refl 11, rfl, by change (Array.replicate stackLen (0 : UInt8)).size = _; simp, rfl⟩
  have hc : calleeOk site args 0 nodes = true := by
    have empty : cellsOf site.c = [] := by simp [cellsOf, inCells, site]
    have own : ownLe (startOf site.c args 0).own nodes[0]!.st.own = true := by
      change ownLe [] [] = true
      simp [ownLe, ownSorted, ownLeGo]
    unfold calleeOk Site.ok ASt.le
    rw [empty, own]
    decide +kernel
  have he : Ends code defaultSyscallHandler 2 start finish := by rfl
  have cnt : readM (stk start) (rel site.cnt) .b8 = 1 := by
    unfold start
    rw [stored_stk h (by unfold rel stackAt stackLen; decide), readM_self]; rfl
  have live : gives site nodes 1 = true := by decide +kernel
  refine ⟨hc, live, by decide +kernel, he, ?_, by rfl, ?_⟩
  · unfold replay
    rw [show replayLimit = 23999 + 1 from rfl, rrun]
    have hs : rstep site.P site.c #[] (begun site.c #[37]) = some (.inr (begun site.c #[37])) := by
      have out : (begun site.c #[37]).out.all Option.isSome = true := by
        rw [Array.all_eq_true_iff_forall_mem]
        simp [begun, site]
      change rexec site.P site.c #[] (begun site.c #[37]) .exit = _
      rw [rexec, ite_eq_right (by decide), ite_eq_left out]
    unfold begun at hs
    rw [hs]
    simp [begun, site, RSt.reg]
  obtain ⟨_, k, r, s, _, back, _, result⟩ := callee_sound (s0 := start) (iv := #[]) (rv := #[37])
    hc (stored_sane h) rfl rfl (by decide) (fun i hi => by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
      · exact rfl
      all_goals trivial)
    (fun i hi => absurd hi (Nat.not_lt_zero i)) cnt (fun bad => by cases bad) he
  exact ⟨k, r, s, back, result, result.live 1 (by decide) live⟩

end ReturnExample

#trjitt_verify_axioms ReplayResult.admitted
#trjitt_verify_axioms ReplayResult.live_result
#trjitt_verify_axioms ReturnExample.callee_sound_nonvacuous
#trjitt_verify_axioms callee_sound
end
end Trjitt.Decompile.TapeCode
