-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeNotes
import Trjitt.Decompile.TapeDerive

/-!
# Calls in the code of paths

`callStep_sound`: a call of a callee's copy, with the look at its counter. `deriveStep_sound`: a call of the system for an address.
Both give the values of their nodes, or the run ends with 0.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert SvmSyscalls

/-- Every frame below returns to an exit. -/
def Rets (Q : VerifiedProgram) (fr : Array CallFrame) : Prop := ∀ f ∈ fr, Q.insns[f.returnPc]! = some .exit

theorem leave {Q : VerifiedProgram} {sys : SyscallHandler} : ∀ (k : Nat) {n : Nat} {s sF : VmState}, s.frames.size = k → Sane s → Rets Q s.frames → Q.insns[s.pc]! = some .exit → Ends Q sys n s sF →
    sF.getReg 0 = s.getReg 0 ∧ stk sF = stk s
  | 0, n, s, sF, hk, _, _, hi, he => by rw [ends_exit he hi hk]; exact ⟨rfl, rfl⟩
  | k + 1, n, s, sF, hk, hs, hr, hi, he => by
    obtain ⟨m, t, -, rfl, e⟩ := he.goes (goes_return (P := fun t => t = _) hi (by omega) rfl)
    have hb : s.frames.back! ∈ s.frames := by
      have : s.frames.back! = s.frames[s.frames.size - 1]! := rfl
      rw [this, getElem!_pos _ _ (by omega)]; exact Array.getElem_mem _
    obtain ⟨h1, h2⟩ := leave k (s := returned s s.frames.back!) (by show s.frames.pop.size = k; simp [hk]) (returned_sane hs) (fun f hf => hr f (by rw [Array.mem_def] at hf ⊢; rw [show (returned s s.frames.back!).frames = s.frames.pop from rfl, Array.toList_pop] at hf; exact List.dropLast_subset _ hf)) (hr _ hb) e
    refine ⟨h1.trans ?_, h2⟩
    rw [returned_reg hs]; rfl

section
variable {G : Ground} {Ps : Array Prog} {Q : VerifiedProgram} {D : Dag} {C : PathCode} {M : Mem} {T : Nat → UInt64} {sys : SyscallHandler} {σ σ' : SSt} {s : VmState}

/-- What the code of paths is: a program without gaps in its stack, with a place to give up, and with copies that were checked. -/
structure Sound (Ps : Array Prog) (Q : VerifiedProgram) (C : PathCode) (G : Ground) : Prop where
  ver  : Q.version = .v0
  gap  : Q.cfg.enableStackFrameGaps = false
  fsz  : Q.cfg.stackFrameSize = 4096
  fail : endsWith Q C.fail 0 = true
  base : C.base = G.base ∧ G.base ≤ 32768
  cw   : C.cw < 1024 ∧ C.tw < 1024
  copy : ∀ K ∈ C.copies, copyOk Ps Q C K = true
  rets : Rets Q G.fr
  /-- The data of the program that the copies are of, if they read any. -/
  data : ∀ p P, C.data = some p → Ps[p]? = some P → DataAt P Q.cfg G.m0
  m0   : G.m0.stack.vaddr = 0x200000000 ∧ G.m0.stack.data.size = stackLen

theorem ends_with (hS : Sound Ps Q C G) {pc : Nat} {v : Int32} (h : endsWith Q pc v = true) (hs : Sane s) (hpc : s.pc = pc) (hf : s.frames = G.fr) {n : Nat} {sF : VmState} (he : Ends Q sys n s sF) :
    sF.getReg 0 = sext32To64 v ∧ stk sF = stk s := by
  simp only [endsWith, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨m, t, -, rfl, e⟩ := he.goes (goes_alu64Imm (P := fun t => t = wrote s 0 (sext32To64 v) (s.pc + 1)) hS.ver (by rw [hpc]; exact h.1) fun x hx => by cases hx; rfl)
  obtain ⟨h1, h2⟩ := leave _ rfl (wrote_sane hs) (by show Rets Q s.frames; rw [hf]; exact hS.rets) (by show Q.insns[s.pc + 1]! = _; rw [hpc]; exact h.2) e
  exact ⟨h1.trans (wrote_self hs (by decide)), h2⟩

/-- The run gave up. -/
theorem gave_up (hS : Sound Ps Q C G) (hs : Sane s) (hpc : s.pc = C.fail) (hf : s.frames = G.fr) {n : Nat} {sF : VmState} (he : Ends Q sys n s sF) : sF.getReg 0 = 0 :=
  (ends_with hS hS.fail hs hpc hf he).1

theorem jump_goes (h : Holds G M T σ s) {q : Insn} (hi : Q.insns[s.pc]! = some q) {c : JmpCond} {x y : Sx} {to : Nat} (hj : jumpAt σ s.pc q = some (c, x, y, to)) :
    Goes Q sys s fun s' => Holds G M T σ s' ∧ s'.pc = if evalJcc64 c (x.eval M T) (y.eval M T) then to else s.pc + 1 := by
  cases q <;> simp only [jumpAt, reduceCtorEq] at hj
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hj
    obtain ⟨x', hx, rfl, rfl, rfl, rfl⟩ := hj
    refine goes_jcc64Imm hi ⟨h.jump _, ?_⟩
    rw [h.regs _ _ hx]; rfl
  · split at hj
    · rename_i x' y' hx hy
      simp only [Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hj
      refine goes_jcc64Reg hi ⟨h.jump _, ?_⟩
      rw [h.regs _ _ hx, h.regs _ _ hy]; rfl
    · cases hj

/-! ## Callees -/

theorem argsOk_sound (hV : Values Ps D M T) (h : Holds G M T σ s) {regs : Array Nat} {args : List AV} (ha : argsOk D σ regs args = true) (h5 : regs.size = 5) {i : Nat} (hi : i < 5) :
    (args.getD i .unset).Is ((regs.map T).getD i 0) (s.getReg (i + 1).toUInt8) := by
  unfold argsOk at ha
  rw [List.all_eq_true] at ha
  have := ha i (by simpa using hi)
  have e : (regs.map T).getD i 0 = T (regs.getD i 0) := by
    have : i < regs.size := by omega
    simp [Array.getD_eq_getD_getElem?, this]
  rw [e]
  split at this
  · rename_i e; rw [e]; trivial
  · rename_i e; rw [e]
    split at this
    · rename_i x hx; exact ((h.regs _ _ hx).trans (isRef_sound hV this)).symm
    · cases this
  · rename_i c e; rw [e]
    rw [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨(isRef_sound hV this.2).symm, h.regs _ _ this.1⟩

theorem setNone (h : Holds G M T σ s) {r : Reg} (hr : r.toNat < 10) : Holds G M T (σ.set r none) s := h.rename hr fun y hy => by cases hy

theorem resultsAre_get {i n : Nat} {rs : List Nat} (h : resultsAre D i rs n = true) {k : Nat} (hk : k < n) : rs.getD k 0 < D.nds.size ∧ D.nds[rs.getD k 0]! = .res k i := by
  unfold resultsAre at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  simpa using h.2 k (by simpa using hk)

/-- The values around a call that was made. -/
theorem res_val (hV : Values Ps D M T) {i j k : Nat} (hj : j < D.nds.size) (hn : D.nds[j]! = .res k i) {c : CallSpec} (hc : D.nds[i]! = .call c) {r : Nat × UInt64 × Array UInt64} (hr : callVal Ps T c = some r) :
    T (D.nc + j) = if k < c.nres then r.2.2.getD k 0 else r.1.toUInt64 := by
  rw [hV.node j hj, hn]; simp only [ndVal, hc, hr]

theorem call_val (hV : Values Ps D M T) {i : Nat} (hi : i < D.nds.size) {c : CallSpec} (hc : D.nds[i]! = .call c) {r : Nat × UInt64 × Array UInt64} (hr : callVal Ps T c = some r) : T (D.nc + i) = r.2.1 := by
  rw [hV.node i hi, hc]; simp only [ndVal, hr]

/-- The callee's values are the caller's: registers and cells are asked for by number. -/
theorem callVal_replay {c : CallSpec} (hd : c.derive = none) {P : Prog} (hP : Ps[c.prog]? = some P) : callVal Ps T c = replay P (renamed #[] c) (c.regs.map T) (c.ins.map fun q => T q.2.2) := by
  unfold callVal CallSpec.eval
  rw [hd, replay_renamed]; simp only [hP, Option.bind_some]

theorem low_words {X : Site} (hX : Placed X) {base : Nat} (hl : stackAt + base + 4096 ≤ X.low) {S S0 : Mem}
    (h : ∀ j, j < rel X.low → ¬ (rel X.cnt ≤ j ∧ j < rel X.cnt + 8) → ¬ (rel X.tmp ≤ j ∧ j < rel X.tmp + 8) → S j = S0 j) {j : Nat} (hj : j < 512) :
    readM S (base + 8 * j) .b8 = readM S0 (base + 8 * j) .b8 :=
  WordIs.eq (WordIs.trans_bytes (readM_is S _ .b8) fun i hi => by
    rw [bytes_b8] at hi
    have p2 := hX.low; have p3 := hX.cnt
    have e1 : base + 4096 ≤ rel X.low := by unfold rel; omega
    have e2 : rel X.low ≤ rel X.cnt ∧ rel X.low ≤ rel X.tmp := by unfold rel; omega
    exact h _ (by omega) (by omega) (by omega)) (readM_is S0 _ .b8)

theorem setSix {σ : SSt} (h : σ.regs.size = 10) (x : Option Sx) {q : Reg} : (σ.returned x).reg q =
    if q = 5 then none else if q = 4 then none else if q = 3 then none else if q = 2 then none else if q = 1 then none else if q = 0 then x else σ.reg q := by
  have z : ∀ (σ : SSt) (r : Reg) (x : Option Sx), σ.regs.size = 10 → (σ.set r x).regs.size = 10 := fun σ r x h => by simp [SSt.set, h]
  unfold SSt.returned
  have z1 := z _ 0 x h; have z2 := z _ 1 none z1; have z3 := z _ 2 none z2; have z4 := z _ 3 none z3; have z5 := z _ 4 none z4
  rw [sreg_set z5 (by decide), sreg_set z4 (by decide), sreg_set z3 (by decide), sreg_set z2 (by decide), sreg_set z1 (by decide), sreg_set h (by decide)]

theorem arg_ne {i : Nat} (h : i < 5) : (i + 1).toUInt8 ≠ 10 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> decide

theorem cells_sound (hV : Values Ps D M T) (h : Holds G M T σ s) {ins : Array (UInt64 × MemWidth × Nat)} (hc : cellsHold D σ ins = true) {q : UInt64 × MemWidth × Nat} (hq : q ∈ ins) :
    readM (stk s) (rel q.1.toNat) q.2.1 = T q.2.2 := by
  unfold cellsHold at hc
  rw [List.all_eq_true] at hc
  have := hc q (by simpa using hq)
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨e, he, ⟨h1, h2⟩, h3⟩ := this
  have hr : rel q.1.toNat = e.1 := by unfold rel; omega
  rw [hr, ← h2, (h.cells e he).2.2]
  exact isRef_sound hV h3

/-- What `callStep` has looked at. -/
structure CallNotes (Ps : Array Prog) (Q : VerifiedProgram) (D : Dag) (C : PathCode) (pc : Nat) (σ : SSt) (i : Nat) (r : Reg) (st : Nat) (rs : List Nat) (c : CallSpec) (P : Prog) (K : Copy) : Prop where
  node : i < D.nds.size ∧ D.nds[i]! = .call c
  prog : Ps[K.c.prog]? = some P
  same : renamed #[] c = K.c
  five : c.regs.size = 5
  code : Q.insns[pc]! = some (.callImm K.pc) ∧ Q.insns[pc + 1]! = some (.lddw r K.cnt.toUInt64) ∧ Q.insns[pc + 3]! = some (.ldx .b8 r r 0) ∧
    ∃ off m, Q.insns[pc + 4]! = some (.jcc64Imm .gt r off m) ∧ jumpTargetPc (pc + 4) off = C.fail ∧ sext32To64 m = replayLimit.toUInt64
  small : r.toNat < 10
  args : argsOk D σ c.regs K.args = true
  ins  : cellsHold D σ c.ins = true
  took : st < D.nds.size ∧ D.nds[st]! = .res c.nres i
  outs : resultsAre D i rs c.nres = true
  rets : ∀ q ∈ c.rets, (1 ≤ q.toNat ∧ q.toNat ≤ 5 ∧ q ≠ r) ∧ gives (siteOf P Q C K) K.nodes q = true
  copy : K ∈ C.copies

theorem callStep_notes {pc i n : Nat} {r : Reg} {st : Nat} {rs : List Nat} (hc : callStep Ps Q D C pc σ i n r st rs = some σ') :
    ∃ c P K, CallNotes Ps Q D C pc σ i r st rs c P K ∧ σ' = afterCall D C σ i r st rs c (gives (siteOf P Q C K) K.nodes 0) := by
  unfold callStep at hc
  dsimp only at hc
  split at hc
  · rename_i c prog t a ca b d e off lim hn hP hi1 hi2 hi3 hi4
    split at hc
    · rename_i hh
      obtain ⟨c1, c2, c3, c5, c4, ca1, cb, cd, ce, c7, cca, c9, c10, c12, c13, c14, c15, c16, c17⟩ := hh
      have c17 : ∀ q ∈ c.rets, (1 ≤ q.toNat ∧ q.toNat ≤ 5 ∧ q ≠ r) ∧ gives (siteOf prog Q C (C.copies.getD n default)) (C.copies.getD n default).nodes q = true := fun q hq => by
        have := List.all_eq_true.mp c17 q hq
        rwa [Bool.and_eq_true, decide_eq_true_eq] at this
      have hK : C.copies.getD n default = C.copies[n] := by simp [Array.getD_eq_getD_getElem?, c2]
      have hm : C.copies.getD n default ∈ C.copies := by rw [hK]; exact Array.getElem_mem c2
      rw [c4] at hi1; rw [ca1, cca] at hi2; rw [cb, cd] at hi3; rw [ce] at hi4
      exact ⟨c, prog, C.copies.getD n default, ⟨⟨c1, hn⟩, hP, c3, c5, ⟨hi1, hi2, hi3, off, lim, hi4, c9, c10⟩, c7, c12, c13, ⟨c14, c15⟩, c16, c17, hm⟩, (Option.some.inj hc).symm⟩
    · nomatch hc
  · nomatch hc

/-- A copy's site, by what it is asked for. -/
structure SiteIs (X : Site) (P : Prog) (Q : VerifiedProgram) (C : PathCode) (G : Ground) (K : Copy) : Prop where
  c : X.c = K.c
  P : X.P = P
  Q : X.Q = Q
  low : stackAt + G.base + 4096 ≤ X.low
  cnt : X.cnt = K.cnt
  tmp : X.tmp = K.tmp
  cfp : X.cfp 0 = 0x200000000 + (G.base + 8192 + 4096 * K.nest).toUInt64
  mapped : X.mapped = true → C.data = some K.c.prog

theorem site_is (hS : Sound Ps Q C G) (P : Prog) (K : Copy) (hkn : C.nest + K.nest ≤ 36) : SiteIs (siteOf P Q C K) P Q C G K := by
  obtain ⟨hb, hb2⟩ := hS.base
  have es := stackAt_eq
  refine ⟨rfl, rfl, rfl, by unfold siteOf; rw [hb]; dsimp only; omega, rfl, rfl, ?_, fun h => of_decide_eq_true h⟩
  apply UInt64.toNat.inj
  have e : (0x200000000 : UInt64).toNat = 0x200000000 := rfl
  have hbn : G.base + 8192 + 4096 * K.nest < 0x100000000 := by
    have : C.base = 4096 * C.nest := rfl
    omega
  unfold Site.cfp siteOf
  dsimp only
  rw [hb, nat_word (by omega), UInt64.toNat_add, nat_word (by omega), e]
  omega

theorem low_ret {v : VmState} (hv : Sane v) (f : CallFrame) {q : Reg} (hq : q.toNat < 6) : (returned v f).getReg q = v.getReg q := by
  rw [returned_reg hv]; unfold pick
  rw [ite_eq_right (fun e => by subst e; exact absurd hq (by decide)),
      ite_eq_right (fun e => by subst e; exact absurd hq (by decide)),
      ite_eq_right (fun e => by subst e; exact absurd hq (by decide)),
      ite_eq_right (fun e => by subst e; exact absurd hq (by decide)),
      ite_eq_right (fun e => by subst e; exact absurd hq (by decide))]

theorem high_ret {v w : VmState} (hv : Sane v) (hw : Sane w) (f : CallFrame) {q : Reg} (h1 : 6 ≤ q.toNat) (h2 : q.toNat ≤ 10) :
    (returned v f).getReg q = (returned w f).getReg q := by
  rw [returned_reg hv, returned_reg hw]; unfold pick
  rcases (by omega : q.toNat = 6 ∨ q.toNat = 7 ∨ q.toNat = 8 ∨ q.toNat = 9 ∨ q.toNat = 10) with e | e | e | e | e
  · rw [show q = 6 from UInt8.toNat_inj.mp e]; rfl
  · rw [show q = 7 from UInt8.toNat_inj.mp e]; rfl
  · rw [show q = 8 from UInt8.toNat_inj.mp e]; rfl
  · rw [show q = 9 from UInt8.toNat_inj.mp e]; rfl
  · rw [show q = 10 from UInt8.toNat_inj.mp e]; rfl

theorem tramp_around (hver : Q.version = .v0) (hgap : Q.cfg.enableStackFrameGaps = false) (hfsz : Q.cfg.stackFrameSize = 4096) {Goal : VmState → Prop} :
    ∀ (k : Nat) {pc b m : Nat} {u sF : VmState},
      nestOk Q k pc = true → u.pc = pc → Sane u → 0 < u.frames.size →
      u.getReg 10 = 0x200000000 + b.toUInt64 → b + 4096 * k < 0x100000000 →
      (∀ (m0 : Nat) (u1 : VmState), m0 ≤ m → Ends Q sys m0 u1 sF →
        u1.pc = pc + 2 * k → Sane u1 → 0 < u1.frames.size →
        u1.getReg 10 = 0x200000000 + (b + 4096 * k).toUInt64 →
        u1.mem = u.mem → (∀ q : Reg, q ≠ 10 → u1.getReg q = u.getReg q) →
        ∃ m1 s', m1 < m0 ∧ Sane s' ∧ s'.frames = u1.frames ∧ Ends Q sys m1 (returned s' u1.frames.back!) sF ∧ Goal s') →
      Ends Q sys m u sF →
      ∃ m2 s' t, m2 < m ∧ Sane s' ∧ Sane t ∧ Ends Q sys m2 t sF ∧ Goal s' ∧
        t.pc = u.frames.back!.returnPc ∧ t.frames = u.frames.pop ∧ t.mem = s'.mem ∧
        (∀ q : Reg, q.toNat < 6 → t.getReg q = s'.getReg q) ∧
        (∀ q : Reg, 6 ≤ q.toNat → q.toNat ≤ 10 → t.getReg q = (returned s' u.frames.back!).getReg q)
  | 0, pc, b, m, u, sF, _, hpc, hs, h0, h10, _, body, he => by
    obtain ⟨m1, s', l1, hs', hfr, e1, hg⟩ := body m u (Nat.le_refl _) he (by simpa using hpc) hs h0 (by simpa using h10) rfl (fun _ _ => rfl)
    refine ⟨m1, s', returned s' u.frames.back!, l1, hs', returned_sane hs', e1, hg, rfl, by show s'.frames.pop = _; rw [hfr], rfl,
      fun q hq => low_ret hs' _ hq, fun _ _ _ => rfl⟩
  | k + 1, pc, b, m, u, sF, hn, hpc, hs, h0, h10, hb, body, he => by
    simp only [nestOk, Bool.and_eq_true, decide_eq_true_eq] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    obtain ⟨m', u', rfl, rfl, e1⟩ := he.goes (goes_call (P := fun t => t = _) (by rw [hpc]; exact h1) rfl)
    have hbump : callFrameBump Q.version Q.cfg = 4096 := by unfold callFrameBump; rw [hver, hgap, hfsz]; decide
    rw [hbump] at e1
    have r10' : (called u 4096 (pc + 2)).getReg 10 = 0x200000000 + (b + 4096).toUInt64 := by
      have : (called u 4096 (pc + 2)).getReg 10 = u.getReg 10 + 4096 :=
        vmState_getReg_setReg_self _ _ _ (by have := hs.regs; unfold RegsWf at this; exact this)
      have eb : b.toUInt64 + 4096 = (b + 4096).toUInt64 := by
        have e4 : (4096 : UInt64) = (4096 : Nat).toUInt64 := rfl
        rw [e4, Nat.toUInt64_eq, Nat.toUInt64_eq, Nat.toUInt64_eq, ← UInt64.ofNat_add]
      rw [this, h10, UInt64.add_assoc, eb]
    obtain ⟨m2, s', t1, l2, hs', ht1, et1, hg, tpc, tfr, tmem, tlo, _⟩ :=
      tramp_around hver hgap hfsz k h3 rfl (called_sane hs) (by show 0 < (u.frames.push _).size; simp) r10' (by omega)
        (fun m0 u1 hm0 he0 upc usane ufr0 ur10 umem uregs =>
          body m0 u1 (Nat.le_trans hm0 (Nat.le_succ m')) he0 (by omega) usane ufr0
            (by have eb : b + 4096 + 4096 * k = b + 4096 * (k + 1) := by omega
                rw [← eb]; exact ur10) umem (fun q hq => (uregs q hq).trans (vmState_getReg_setReg_ne _ _ _ _ hq))) e1
    have back_pc : (called u 4096 (pc + 2)).frames.back!.returnPc = pc + 1 := by
      have : (called u 4096 (pc + 2)).frames.back! = frameOf u (u.pc + 1) := by show (u.frames.push _).back! = _; simp [Array.back!]
      rw [this, hpc]; rfl
    have pop_fr : (called u 4096 (pc + 2)).frames.pop = u.frames := by show (u.frames.push _).pop = _; simp
    rw [back_pc] at tpc; rw [pop_fr] at tfr
    obtain ⟨m3, t, rfl, rfl, e3⟩ := et1.goes (goes_return (P := fun t => t = _) (by rw [tpc]; exact h2) (by rw [tfr]; exact h0) rfl)
    rw [tfr] at e3
    refine ⟨m3, s', returned t1 u.frames.back!, by omega, hs', returned_sane ht1, e3, hg, rfl,
      by show t1.frames.pop = _; rw [tfr], tmem, fun q hq => (low_ret ht1 _ hq).trans (tlo q hq),
      fun q hq1 hq2 => high_ret ht1 hs' _ hq1 hq2⟩

/-- The machine behind the copy's return: `k'` instructions later by the callee's count. -/
structure CameBack (Ps : Array Prog) (D : Dag) (T : Nat → UInt64) (C : PathCode) (G : Ground) (K : Copy) (c : CallSpec) (g : Reg → Bool) (s t : VmState) (k' : Nat) (r : Nat × UInt64 × Array UInt64) : Prop where
  sane : Sane t
  pc : t.pc = s.pc + 1
  regs : ∀ q : Reg, 6 ≤ q.toNat → q.toNat ≤ 10 → t.getReg q = s.getReg q
  frames : t.frames = s.frames
  cnt : readM (stk t) (rel K.cnt) .b8 = k'.toUInt64 ∧ stackAt ≤ K.cnt ∧ rel K.cnt + 8 ≤ stackLen
  small : k' < 2 ^ 63
  words : ∀ j, j < 512 → readM (stk t) (G.base + 8 * j) .b8 = readM (stk s) (G.base + 8 * j) .b8
  rest : ∀ g : MemRegion, { t.mem with stack := g } = { s.mem with stack := g }
  val : k' ≤ replayLimit → callVal Ps T c = some r
  took : r.1 = k'
  outs : ∀ i, i < c.outs.size → readM (stk t) (rel c.outs[i]!.1.toNat) c.outs[i]!.2 = r.2.2.getD i 0 ∧ G.base + 4096 ≤ rel c.outs[i]!.1.toNat ∧ rel c.outs[i]!.1.toNat + c.outs[i]!.2.bytes.toNat ≤ stackLen
  r0 : g 0 = true → t.getReg 0 = r.2.1
  rets : ∀ j, j < c.rets.length → 1 ≤ (c.rets.getD j 0).toNat → (c.rets.getD j 0).toNat ≤ 5 → g (c.rets.getD j 0) = true → t.getReg (c.rets.getD j 0) = r.2.2.getD (c.outs.size + j) 0

private theorem stored_pc (u : VmState) (o : Nat) (w : MemWidth) (v : UInt64) (pc : Nat) : (stored u o w v pc).pc = pc := rfl
private theorem stored_reg (u : VmState) (o : Nat) (w : MemWidth) (v : UInt64) (pc : Nat) (q : Reg) : (stored u o w v pc).getReg q = u.getReg q := rfl
private theorem stored_frames (u : VmState) (o : Nat) (w : MemWidth) (v : UInt64) (pc : Nat) : (stored u o w v pc).frames = u.frames := rfl
private theorem stored_rest (u : VmState) (o : Nat) (w : MemWidth) (v : UInt64) (pc : Nat) (g : MemRegion) :
    { (stored u o w v pc).mem with stack := g } = { u.mem with stack := g } := rfl

theorem copy_back (hS : Sound Ps Q C G) (hV : Values Ps D M T) (h : Holds G M T σ s) {i : Nat} {r : Reg} {st : Nat} {rs : List Nat} {c : CallSpec} {P : Prog} {K : Copy}
    (N : CallNotes Ps Q D C s.pc σ i r st rs c P K) {m : Nat} {sF : VmState} (he : Ends Q sys m s sF) :
    ∃ m' t k' x, m' < m ∧ Ends Q sys m' t sF ∧ CameBack Ps D T C G K c (gives (siteOf P Q C K) K.nodes) s t k' x := by
  have hcp := hS.copy K N.copy
  unfold copyOk at hcp
  rw [N.prog] at hcp
  dsimp only at hcp
  split at hcp
  case h_2 => cases hcp
  rename_i P' cntOff _ hP' hst
  cases hP'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
  obtain ⟨⟨⟨hkn, hnk⟩, hat⟩, hok⟩ := hcp
  have XI := site_is hS P K hkn
  generalize siteOf P Q C K = X at *
  have hX := Site.ok_placed (X := X) (by simp only [calleeOk, Bool.and_eq_true] at hok; exact hok.1.1.1)
  have hd : c.derive = none := by
    have h2 : X.ok = true := by simp only [calleeOk, Bool.and_eq_true] at hok; exact hok.1.1.1
    simp only [Site.ok, Bool.and_eq_true, decide_eq_true_eq] at h2
    have := h2.1.1.1.1.2.2.2.2
    rw [XI.c, ← N.same] at this
    exact this
  have hprog : Ps[c.prog]? = some P := by have : K.c.prog = c.prog := by rw [← N.same]; rfl
                                          rw [← this]; exact N.prog
  obtain ⟨m1, s1, rfl, rfl, e1⟩ := he.goes (goes_call (P := fun t => t = _) N.code.1 rfl)
  have hbump : callFrameBump Q.version Q.cfg = 4096 := by unfold callFrameBump; rw [hS.ver, hS.gap, hS.fsz]; decide
  rw [hbump] at e1
  have hb := hS.base
  have hbn : G.base + 8192 + 4096 * K.nest < 0x100000000 := by
    have : C.base = 4096 * C.nest := rfl
    omega
  have r10_0 : (called s 4096 K.pc).getReg 10 = 0x200000000 + (G.base + 8192).toUInt64 := by
    have : (called s 4096 K.pc).getReg 10 = s.getReg 10 + 4096 :=
      vmState_getReg_setReg_self _ _ _ (by have := h.sane.regs; unfold RegsWf at this; exact this)
    have eb : (G.base + 4096).toUInt64 + 4096 = (G.base + 8192).toUInt64 := by
      have e4 : (4096 : UInt64) = (4096 : Nat).toUInt64 := rfl
      rw [e4, Nat.toUInt64_eq, Nat.toUInt64_eq, Nat.toUInt64_eq, ← UInt64.ofNat_add, Nat.add_assoc]
    rw [this, h.r10]; unfold Ground.fp; rw [UInt64.add_assoc, eb]
  have s_lo : stackAt ≤ X.low := Nat.le_trans (Nat.le_add_right stackAt 4096) hX.low.1
  have cnt_fit : rel X.cnt + MemWidth.b8.bytes.toNat ≤ stackLen := by
    have h1 := hX.cnt.1; have h2 := hX.cnt.2.1
    rw [bytes_b8]; unfold rel; omega
  have cnt_big : stackAt ≤ X.cnt ∧ X.cnt < 0x300000000 :=
    ⟨Nat.le_trans s_lo hX.cnt.1, by have h2 := hX.cnt.2.1; have es := stackAt_eq; unfold stackLen at h2; omega⟩
  obtain ⟨m2, s', t, l2, hs', ht, et, ⟨k', r', w_cnt, w_small, w_words, w_rest, w_outs, w_size, w4, w5⟩, tpc, tfr, tmem, tlo, thi⟩ :=
    tramp_around hS.ver hS.gap hS.fsz (Goal := fun s' => ∃ (k' : Nat) (r' : RSt),
        readM (stk s') (rel X.cnt) .b8 = k'.toUInt64 ∧
        k' < 2 ^ 63 ∧
        (∀ j, j < 512 → readM (stk s') (G.base + 8 * j) .b8 = readM (stk s) (G.base + 8 * j) .b8) ∧
        (∀ g : MemRegion, { s'.mem with stack := g } = { s.mem with stack := g }) ∧
        (∀ i, i < X.c.outs.size → ∃ v, r'.out.getD i none = some v ∧ readM (stk s') (rel X.c.outs[i]!.1.toNat) X.c.outs[i]!.2 = v) ∧
        r'.out.size = X.c.outs.size ∧
        (k' ≤ replayLimit → replay X.P X.c (c.regs.map T) (c.ins.map fun q => T q.2.2) = some (k', r'.reg 0, (r'.out.map fun v => v.getD 0) ++ (X.c.rets.map r'.reg).toArray)) ∧
        (∀ q : Reg, q.toNat < 10 → gives X K.nodes q = true → r'.reg q = s'.getReg q))
      K.nest hnk rfl (called_sane h.sane) (by show 0 < (s.frames.push _).size; simp) r10_0 hbn
      (fun m0 u1 _ he0 upc usane ufr0 ur10 umem uregs => by
        obtain ⟨ms0, s0, rfl, hs0_eq, es0⟩ := he0.goes (goes_stImm (P := fun t => t = _) hS.gap (by rw [upc]; exact hst) usane (o := rel X.cnt)
          (by rw [ur10, ← XI.cfp]; exact at_sound hat cnt_big) cnt_fit rfl)
        have s0_sane : Sane s0 := by rw [hs0_eq]; exact stored_sane usane
        have s0_stk : stk s0 = writeM (stk s) (rel X.cnt) .b8 1 := by
          have : stk u1 = stk s := by unfold stk; rw [umem]; rfl
          rw [hs0_eq, stored_stk usane cnt_fit, this]; rfl
        have s0_pc : s0.pc = K.pc + 2 * K.nest + 1 := by
          rw [hs0_eq, stored_pc, upc]
        have s0_regs : ∀ q : Reg, s0.getReg q = u1.getReg q := fun q => by rw [hs0_eq, stored_reg]
        have s0_fr : s0.frames = u1.frames := by rw [hs0_eq, stored_frames]
        have s0_rest : ∀ g : MemRegion, { s0.mem with stack := g } = { u1.mem with stack := g } := fun g => by rw [hs0_eq, stored_rest]
        rw [← XI.Q] at es0
        obtain ⟨mc, k', r', s', wc1, wc2, wc3, replayed⟩ := callee_sound (sys := sys) (s0 := s0) (rv := c.regs.map T) (iv := c.ins.map fun q => T q.2.2)
          hok s0_sane s0_pc (by rw [s0_regs 10, ur10, XI.cfp]) (by rw [s0_fr]; exact ufr0)
          (fun i hi => by
            have : s0.getReg (i + 1).toUInt8 = s.getReg (i + 1).toUInt8 :=
              (s0_regs _).trans ((uregs _ (arg_ne hi)).trans (vmState_getReg_setReg_ne _ _ _ _ (arg_ne hi)))
            rw [this]; exact argsOk_sound hV h N.args N.five hi)
          (fun i hi => by
            rw [s0_stk]
            have hmem_in : (inCells X.c)[i]! ∈ cellsOf X.c := mem_ins hi
            have hc_in := hX.cell _ hmem_in
            have ha_in := hX.apart _ hmem_in
            unfold Site.scratchApart at ha_in; rw [decide_eq_true_eq] at ha_in
            rw [readM_off (by rw [bytes_b8]; unfold rel; omega)]
            rw [XI.c] at hi ⊢
            have hi' : i < c.ins.size := by have : K.c.ins.size = c.ins.size := by rw [← N.same]; simp [renamed]
                                            rw [← this]; exact hi
            have hq : (inCells K.c)[i]! = (c.ins[i].1, c.ins[i].2.1) := by
              have : i < (inCells K.c).size := by simpa [inCells] using hi
              rw [getElem!_pos (inCells K.c) i this]; simp only [← N.same, inCells, renamed, Array.getElem_map]
            have hv : (c.ins.map fun q => T q.2.2).getD i 0 = T c.ins[i].2.2 := by simp [Array.getD_eq_getD_getElem?, hi']
            rw [hq, hv]
            exact cells_sound hV h N.ins (Array.getElem_mem hi'))
          (by rw [s0_stk, readM_self]; rfl)
          (fun hm => by
            rw [XI.P, XI.Q]
            have hd' := hS.data _ _ (XI.mapped hm) N.prog
            intro w va v v' h1 h2
            have lo := roWord_low h1
            have s0_u1 : { s0.mem with stack := u1.mem.stack } = u1.mem := (s0_rest u1.mem.stack).trans (by cases u1.mem; rfl)
            rw [load_beside hS.gap (low_misses s0_sane.base lo) (low_misses usane.base lo), s0_u1,
                umem, show (called s 4096 K.pc).mem = s.mem from rfl,
                load_beside hS.gap (low_misses h.sane.base lo) (low_misses hS.m0.1 lo), h.rest] at h2
            exact hd' w va v v' h1 h2) es0
        rw [XI.Q, s0_fr] at wc3
        exact ⟨mc, s', Nat.lt_succ_of_lt wc1, wc2.sane, wc2.frames.trans s0_fr, wc3, k', r',
          wc2.cnt, wc2.small,
          (fun j hj => by
            rw [low_words hX XI.low wc2.low hj, s0_stk]
            have p2 := hX.low; have p3 := hX.cnt
            exact readM_off (.inl (by rw [bytes_b8]; have := XI.low; unfold rel; omega))),
          (fun g => by
            have r2 := congrArg (fun m : GuestMem => { m with stack := g }) wc2.rest
            dsimp only at r2
            exact (r2.trans (s0_rest g)).trans (by show { u1.mem with stack := g } = { s.mem with stack := g }; rw [umem]; rfl)),
          wc2.outs, wc2.size, (fun hk => replayed.result.trans (ite_eq_left hk)), replayed.live⟩) e1
  have back : (called s 4096 K.pc).frames.back! = frameOf s (s.pc + 1) := by show (s.frames.push _).back! = _; simp [Array.back!]
  have pop_s : (called s 4096 K.pc).frames.pop = s.frames := by show (s.frames.push _).pop = _; simp
  rw [back] at tpc thi; rw [pop_s] at tfr
  have oc : X.c.outs = c.outs := by rw [XI.c, ← N.same]; rfl
  have orets : X.c.rets = c.rets := by rw [XI.c, ← N.same]; rfl
  rw [orets] at w4
  have tstk : stk t = stk s' := by unfold stk; rw [tmem]
  refine ⟨m2, t, k', (k', r'.reg 0, (r'.out.map fun v => v.getD 0) ++ (c.rets.map r'.reg).toArray), by omega, et, ht, tpc, fun q h1 h2 => ?_, tfr,
    ⟨by rw [tstk, ← XI.cnt]; exact w_cnt, by rw [← XI.cnt]; exact cnt_big.1, by rw [← XI.cnt, ← bytes_b8]; exact cnt_fit⟩,
    w_small, fun j hj => ?_, fun g => ?_, fun hk => ?_, rfl, fun j hj => ?_, fun hg => ?_, fun j hj h1 h2 hg => ?_⟩
  · rw [thi q h1 h2, returned_reg hs']
    rcases (by omega : q.toNat = 6 ∨ q.toNat = 7 ∨ q.toNat = 8 ∨ q.toNat = 9 ∨ q.toNat = 10) with e | e | e | e | e
    · rw [show q = 6 from UInt8.toNat_inj.mp e]; rfl
    · rw [show q = 7 from UInt8.toNat_inj.mp e]; rfl
    · rw [show q = 8 from UInt8.toNat_inj.mp e]; rfl
    · rw [show q = 9 from UInt8.toNat_inj.mp e]; rfl
    · rw [show q = 10 from UInt8.toNat_inj.mp e]; rfl
  · rw [tstk]; exact w_words j hj
  · rw [tmem]; exact w_rest g
  · rw [callVal_replay hd hprog, N.same, ← XI.c, ← XI.P]; exact w4 hk
  · obtain ⟨v, hv, hr⟩ := w_outs j (by rw [oc]; exact hj)
    rw [oc] at hr
    have hc := hX.cell _ (mem_outs (X := X) (i := j) (by rw [oc]; exact hj))
    rw [oc] at hc
    have hlo := XI.low
    have ho := hX.own.2
    refine ⟨?_, by unfold rel; omega, by unfold rel; omega⟩
    have : ((r'.out.map fun v => v.getD 0) ++ (c.rets.map r'.reg).toArray).getD j 0 = v := by
      have hs : j < r'.out.size := by rw [w_size, oc]; exact hj
      rw [results_cell _ _ hs, getElem!_pos r'.out j hs]
      simp only [Array.getD_eq_getD_getElem?, hs, Array.getElem?_eq_getElem, Option.getD_some] at hv
      rw [hv]; rfl
    rw [tstk, this]; exact hr
  · rw [tlo 0 (by decide)]; exact (w5 0 (by decide) hg).symm
  · have hs : r'.out.size = c.outs.size := by rw [w_size, oc]
    show _ = ((r'.out.map fun v => v.getD 0) ++ (c.rets.map r'.reg).toArray).getD (c.outs.size + j) 0
    rw [← hs, results_reg]
    have e : (c.rets.map r'.reg).getD j 0 = r'.reg (c.rets.getD j 0) := by simp [List.getD_eq_getElem?_getD, hj]
    rw [e]
    generalize c.rets.getD j 0 = q at *
    rw [tlo q (by omega), w5 q (by omega) hg]


theorem reg_regs {σ τ : SSt} (h : σ.regs = τ.regs) {q : Reg} : σ.reg q = τ.reg q := by unfold SSt.reg; rw [h]
theorem word_frame {σ τ : SSt} (h : σ.frame = τ.frame) {j : Nat} : σ.word j = τ.word j := by unfold SSt.word; rw [h]

/-- What `setRets` says of the registers is so when the machine has the results there. -/
theorem setRets_holds {V : Reg → UInt64} {rs : List Nat} : ∀ (l : List Reg) (k : Nat) (σ : SSt), σ.regs.size = 10 → (∀ q ∈ l, q.toNat < 10) →
    (∀ j, j < l.length → V (l.getD j 0) = T (D.nc + rs.getD (k + j) 0)) → (∀ q y, σ.reg q = some y → V q = y.eval M T) →
    (setRets D rs k l σ).regs.size = 10 ∧ ∀ q y, (setRets D rs k l σ).reg q = some y → V q = y.eval M T
  | [], _, _, h, _, _, hv => ⟨h, hv⟩
  | r :: l, k, σ, h, hl, hr, hv => by
    refine setRets_holds l (k + 1) _ (by simp [SSt.set, h]) (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (fun j hj => ?_) fun q y hy => ?_
    · have := hr (j + 1) (by simpa using hj)
      rw [show k + 1 + j = k + (j + 1) by omega]; simpa using this
    · rw [sreg_set h (hl r (List.mem_cons_self ..))] at hy
      split at hy
      · rename_i e; subst e; cases hy
        show V _ = T _
        have := hr 0 (by simp)
        simpa using this
      · exact hv q y hy

theorem behind_size {σ : SSt} (h : σ.regs.size = 10) {i st : Nat} {r : Reg} {g : Bool} : (σ.behind D i r st g).regs.size = 10 := by
  simp [SSt.behind, SSt.returned, SSt.set, h]
theorem setRets_size {rs : List Nat} : ∀ (l : List Reg) (k : Nat) (σ : SSt), σ.regs.size = 10 → (setRets D rs k l σ).regs.size = 10
  | [], _, _, h => h
  | _ :: l, k, σ, h => setRets_size l (k + 1) _ (by simp [SSt.set, h])

theorem after_size {σ : SSt} (h : σ.regs.size = 10) {c : CallSpec} {i st : Nat} {r : Reg} {rs : List Nat} {g : Bool} : (afterCall D C σ i r st rs c g).regs.size = 10 := by
  unfold afterCall; exact setRets_size _ _ _ (behind_size h)
theorem after_word {c : CallSpec} {i st : Nat} {r : Reg} {rs : List Nat} {g : Bool} {j : Nat} : (afterCall D C σ i r st rs c g).word j = σ.word j :=
  word_frame (by unfold afterCall; with_reducible rfl)
theorem after_cells {c : CallSpec} {i st : Nat} {r : Reg} {rs : List Nat} {g : Bool} : (afterCall D C σ i r st rs c g).cells = outCells D c rs := by unfold afterCall; with_reducible rfl

theorem after_registers {c : CallSpec} {i st : Nat} {r : Reg} {rs : List Nat} {g : Bool} :
    (afterCall D C σ i r st rs c g).regs = (setRets D rs c.outs.size c.rets (σ.behind D i r st g)).regs := by unfold afterCall; with_reducible rfl

theorem behind_regs {σ : SSt} (h : σ.regs.size = 10) {i st : Nat} {r : Reg} (hr : r.toNat < 10) {g : Bool} {q : Reg} :
    (σ.behind D i r st g).reg q = if q = r then some (.v (D.nc + st)) else if q = 5 then none else if q = 4 then none else if q = 3 then none else if q = 2 then none else if q = 1 then none else
      if q = 0 then (if g then some (.v (D.nc + i)) else none) else σ.reg q := by
  have z : (σ.returned (if g then some (.v (D.nc + i)) else none)).regs.size = 10 := by simp [SSt.returned, SSt.set, h]
  unfold SSt.behind
  rw [sreg_set z hr, setSix h]

/-- **A call of a copy.** The run gives up, or goes on behind the call with the values of its nodes. -/
theorem callStep_sound (hS : Sound Ps Q C G) (hV : Values Ps D M T) (h : Holds G M T σ s) {i n : Nat} {r : Reg} {st : Nat} {rs : List Nat} (hc : callStep Ps Q D C s.pc σ i n r st rs = some σ')
    {m : Nat} {sF : VmState} (he : Ends Q sys m s sF) :
    sF.getReg 0 = 0 ∨ ∃ m' t, m' < m ∧ Ends Q sys m' t sF ∧ t.pc = s.pc + 5 ∧ Holds G M T σ' t ∧ (Fact.called i).Holds Ps D T := by
  obtain ⟨c, P, K, N, rfl⟩ := callStep_notes hc
  obtain ⟨m1, t1, k', x, l1, e1, B⟩ := copy_back hS hV h N he
  have hrets := N.rets
  generalize gives (siteOf P Q C K) K.nodes = g at *
  have hroom := h.room
  obtain ⟨hi1, hi_lddw, hi2, off, lim, hi3, c9, c10⟩ := N.code
  have r10 : t1.getReg 10 = s.getReg 10 := B.regs 10 (by decide) (by decide)
  obtain ⟨m_w, tw, rfl, rfl, ew⟩ := e1.goes (goes_lddw (P := fun t => t = _) (by rw [B.pc]; exact hi_lddw) rfl)
  let t1w := wrote t1 r K.cnt.toUInt64 (t1.pc + 2)
  have tw_sane : Sane t1w := wrote_sane B.sane
  have tw_r : (t1w.getReg r + offU 0).toNat = stackAt + rel K.cnt := by
    have hr_val : t1w.getReg r = K.cnt.toUInt64 := wrote_self B.sane (by have := N.small; omega)
    have h0 : offU 0 = 0 := by decide
    have hcnt_lt : K.cnt < 0x300000000 := by
      have h1 := B.cnt.2.1; have h2 := B.cnt.2.2; have es := stackAt_eq
      unfold rel stackLen at h2; omega
    rw [hr_val, h0, UInt64.add_zero, nat_word hcnt_lt]
    have := B.cnt.2.1; unfold rel; omega
  obtain ⟨m2, t2, l2, e2, g2, r2, k2⟩ := run_ldx hS.gap (s := t1w) (by show Q.insns[t1.pc + 2]! = _; rw [B.pc]; exact hi2) tw_sane
    (by have := N.small; omega) (o := rel K.cnt) tw_r (by rw [bytes_b8]; exact B.cnt.2.2) ew
  have k2' : stk t2 = stk t1 := k2
  rw [show stk t1w = stk t1 from rfl, B.cnt.1] at r2
  obtain ⟨m3, t3, rfl, rfl, e3⟩ := e2.goes (goes_jcc64Imm (P := fun t => t = _) (by rw [g2.pc]; show Q.insns[t1.pc + 2 + 1]! = _; rw [B.pc]; exact hi3) rfl)
  have small : k'.toUInt64.toNat = k' := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans B.small (by unfold UInt64.size; omega))
  have lim_nat : (sext32To64 lim).toNat = replayLimit := by rw [c10]; exact nat_word (by unfold replayLimit; omega)
  have hev : evalJcc64 .gt (t2.getReg r) (sext32To64 lim) = decide (replayLimit < k') := by
    rw [r2]
    show decide (sext32To64 lim < k'.toUInt64) = _
    exact decide_eq_decide.mpr (by rw [UInt64.lt_iff_toNat_lt, small, lim_nat])
  rw [hev] at e3
  have fr2 : t2.frames = G.fr := by rw [g2.frames]; show t1.frames = _; rw [B.frames]; exact h.frames
  by_cases hlim : replayLimit < k'
  · left
    rw [decide_eq_true hlim, ite_eq_left rfl] at e3
    refine gave_up hS (jumped_sane g2.sane) ?_ fr2 e3
    show jumpTargetPc t2.pc off = _
    rw [g2.pc]; show jumpTargetPc (t1.pc + 2 + 1) off = _; rw [B.pc]; exact c9
  · right
    rw [decide_eq_false hlim, ite_eq_right (by decide)] at e3
    have hval := B.val (by omega)
    have hi := N.node.1; have hn := N.node.2
    refine ⟨m3, _, by omega, e3, by show t2.pc + 1 = _; rw [g2.pc]; show t1.pc + 2 + 1 + 1 = _; rw [B.pc], ?_, c, x, hn, hval⟩
    have k3 : stk (jumped t2 (t2.pc + 1)) = stk t1 := k2'
    have regs : ∀ q : Reg, q ≠ r → (jumped t2 (t2.pc + 1)).getReg q = t1.getReg q := fun q hq => (g2.regs q hq).trans (wrote_ne hq)
    have base : ∀ q y, (σ.behind D i r st (g 0)).reg q = some y → (jumped t2 (t2.pc + 1)).getReg q = y.eval M T := fun q y hy => by
      have hq := reg_lt hy
      rw [behind_regs h.sregs N.small] at hy
      split at hy
      · rename_i e; subst e
        cases hy
        show t2.getReg q = T (D.nc + st)
        rw [r2, res_val hV N.took.1 N.took.2 hn hval, ite_eq_right (Nat.lt_irrefl _), B.took]
      · rename_i e
        rw [regs q e]
        split at hy; · cases hy
        split at hy; · cases hy
        split at hy; · cases hy
        split at hy; · cases hy
        split at hy; · cases hy
        split at hy
        · rename_i e0; subst e0
          split at hy
          · rename_i hg; cases hy
            show _ = T (D.nc + i)
            rw [call_val hV hi hn hval]; exact B.r0 hg
          · cases hy
        · rename_i e5 e4 e3 e2 e1 e0
          rw [B.regs q ?_ (by omega)]
          · exact h.regs q y hy
          · have z : ∀ k : Reg, q ≠ k → q.toNat ≠ k.toNat := fun k h e => h (UInt8.toNat_inj.mp e)
            have a0 := z 0 e0; have a1 := z 1 e1; have a2 := z 2 e2; have a3 := z 3 e3; have a4 := z 4 e4; have a5 := z 5 e5
            simp at a0 a1 a2 a3 a4 a5; omega
    have retv : ∀ j, j < c.rets.length → (jumped t2 (t2.pc + 1)).getReg (c.rets.getD j 0) = T (D.nc + rs.getD (c.outs.size + j) 0) := fun j hj => by
      have hmem : c.rets.getD j 0 ∈ c.rets := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
      obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hrets _ hmem
      have hk : c.outs.size + j < c.nres := Nat.add_lt_add_left hj _
      obtain ⟨z1, z2⟩ := resultsAre_get N.outs hk
      rw [regs _ a3, B.rets j hj a1 a2 a4, res_val hV z1 z2 hn hval, ite_eq_left hk]
    refine ⟨jumped_sane g2.sane, h.room, ?_, fun q y hy => ?_, ?_, fr2, fun j y hy => ?_, fun e he => ?_, ?_⟩
    · exact after_size h.sregs
    · have e := reg_regs (q := q) (after_registers (D := D) (C := C) (σ := σ) (c := c) (i := i) (st := st) (r := r) (rs := rs) (g := g 0))
      rw [e] at hy
      exact (setRets_holds (V := fun q => (jumped t2 (t2.pc + 1)).getReg q) c.rets c.outs.size _ (behind_size h.sregs) (fun q hq => by have := (hrets q hq).1; omega) retv base).2 q y hy
    · rw [regs 10 (ten_ne N.small), r10]; exact h.r10
    · rw [after_word] at hy
      rw [k3]
      obtain ⟨q1, q2⟩ := h.frame j y hy
      exact ⟨q1, (B.words j q1).trans q2⟩
    · rw [after_cells] at he
      unfold outCells at he
      rw [List.mem_map] at he
      obtain ⟨k, hk, rfl⟩ := he
      rw [List.mem_range] at hk
      obtain ⟨b1, b2, b3⟩ := B.outs k hk
      have er : ∀ a, a - stackAt = rel a := fun a => rfl
      dsimp only
      rw [er, k3]
      refine ⟨b2, b3, ?_⟩
      have hk' : k < c.nres := Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
      obtain ⟨z1, z2⟩ := resultsAre_get N.outs hk'
      rw [b1]
      show _ = T (D.nc + rs.getD k 0)
      rw [res_val hV z1 z2 hn hval, ite_eq_left hk']
    · exact ((g2.rest G.m0.stack).trans ((show { t1w.mem with stack := G.m0.stack } = { t1.mem with stack := G.m0.stack } from rfl).trans (B.rest G.m0.stack))).trans h.rest

#trjitt_verify_axioms callStep_sound

end
end Trjitt.Decompile.TapeCode
