-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedDiv64Core
import Trjitt.Backend.X64FundedMulti3Guards
import Trjitt.Decompile.Udiv128Den

/-!
# The guards of a shared division stub

A failed guard goes to the end of the stub with nothing changed but RAX and the flags. Behind them the
stub is at the code for `n < d` or at that for `2 d ≤ n`.
-/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedDiv64
open ZellicX86 Trjitt.Sbpf Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Decompile.Udiv128
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64RunKit Trjitt.Backend.X64OpSimLatch Trjitt.Backend.X64Adequacy Trjitt.Backend.X64OpSimAlu32
open Trjitt.Backend.X64FundedMulti3.Native (Here Scratch guardJcc)

/-! ## What the guards say of the operands -/

theorem holds_half {ρ : Nat → UInt64} (hd : ρ 4 ≠ 0) (h : 2 * (ρ 4).toNat ≤ (ρ 2).toNat) : Holds ρ half := by
  have hdn : (ρ 4).toNat ≠ 0 := fun e => hd (UInt64.toNat_inj.mp e)
  have hn : ρ 2 ≠ 0 := by intro e; rw [e] at h; change 2 * _ ≤ 0 at h; omega
  obtain ⟨n1, n2, -⟩ := clzF_spec (ρ 2)
  obtain ⟨d1, -, d3⟩ := clzF_spec (ρ 4)
  obtain ⟨d4, d5⟩ := d3 hd
  have hlt : (clzF (ρ 2)).toNat < (clzF (ρ 4)).toNat := by
    refine Nat.lt_of_not_le fun hle => ?_
    have e : 2 ^ (64 - (clzF (ρ 2)).toNat) ≤ (2 : Nat) ^ (63 - (clzF (ρ 4)).toNat + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at e
    omega
  have z (i : Nat) : (T.den ρ (zeros (.var i))).toNat = (clzF (ρ i)).toNat + 64 := by
    have := (clzF_spec (ρ i)).1
    change (1 * clzF (ρ i) + 64).toNat = _
    rw [UInt64.one_mul, UInt64.toNat_add, show (64 : UInt64).toNat = 64 from rfl]
    omega
  have zl : T.den ρ (zeros N) < T.den ρ (zeros D) := UInt64.lt_iff_toNat_lt.mpr (by rw [z 2, z 4]; omega)
  intro x hx
  simp only [half, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · rw [eqz_den]; exact decide_eq_false hn
  · rw [eqz_den]; exact decide_eq_false hd
  · rw [ltu_den]; exact decide_eq_false (by change ¬(ρ 2 < ρ 4); rw [UInt64.lt_iff_toNat_lt]; omega)
  · rw [ltu_den]; exact decide_eq_true zl
  · rw [ltu_den]; exact decide_eq_false (by rw [UInt64.lt_iff_toNat_lt] at zl ⊢; omega)

theorem holds_less {ρ : Nat → UInt64} (hn : ρ 2 ≠ 0) (h : ρ 2 < ρ 4) : Holds ρ less := by
  have h' := UInt64.lt_iff_toNat_lt.mp h
  have hd : ρ 4 ≠ 0 := by intro e; rw [e] at h'; exact absurd h' (Nat.not_lt_zero _)
  obtain ⟨n1, -, n3⟩ := clzF_spec (ρ 2)
  obtain ⟨n4, n5⟩ := n3 hn
  obtain ⟨d1, d2, -⟩ := clzF_spec (ρ 4)
  have hle : (clzF (ρ 4)).toNat ≤ (clzF (ρ 2)).toNat := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have e : 2 ^ (64 - (clzF (ρ 4)).toNat) ≤ (2 : Nat) ^ (63 - (clzF (ρ 2)).toNat) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have z (i : Nat) : (T.den ρ (zeros (.var i))).toNat = (clzF (ρ i)).toNat + 64 := by
    have := (clzF_spec (ρ i)).1
    change (1 * clzF (ρ i) + 64).toNat = _
    rw [UInt64.one_mul, UInt64.toNat_add, show (64 : UInt64).toNat = 64 from rfl]
    omega
  intro x hx
  simp only [less, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [eqz_den]; exact decide_eq_false hn
  · rw [eqz_den]; exact decide_eq_false hd
  · rw [ltu_den]; exact decide_eq_true h
  · rw [ltu_den]; exact decide_eq_false (by rw [UInt64.lt_iff_toNat_lt, z 2, z 4]; omega)

#trjitt_verify_axioms holds_half
#trjitt_verify_axioms holds_less

/-! ## The code -/

variable {p : Profile} {s t u : State} {endIp ip : Addr} {g g' : Gprs} {xs ys : List Byte}

/-- The operands as numbers. -/
def nOf (q : Plan) (g : Gprs) : UInt64 := UInt64.ofBitVec (g.get (nReg q.byReg))
def dOf (q : Plan) (g : Gprs) : UInt64 := UInt64.ofBitVec (g.get (dReg q.byReg))

structure Passed (q : Plan) (g : Gprs) (depth : Nat) (fp : UInt64) (d : Int32) : Prop where
  cu : (q.bound : Int) ≤ g.r15.toInt
  depth : depth < 61
  ptr : q.byReg = false → g.rdi = fp.toBitVec + d.toBitVec.signExtend 64
  nHigh : g.get (nHigh q.byReg) = 0
  dHigh : g.get (dHigh q.byReg) = 0
  n : nOf q g ≠ 0
  d : dOf q g ≠ 0

theorem _root_.Trjitt.Backend.X64FundedMulti3.Native.Here.insn (i : RegInsn p) (hi : i.pre g) (h : Here p s t endIp g (i.bs ++ ys)) :
    ExecReach p t fun v => Here p s v endIp (i.upd g) ys := by
  refine (ExecReach.of_steps (i.step t h.kept.tf_false (by rw [h.kept.gprs_eq]; exact hi) h.code.append_left)).mono ?_
  intro v hv
  rw [h.kept.gprs_eq] at hv
  exact h.drop hv

theorem addr_cancel {a b : Addr} {n : Nat} (h : a.add n = b.add n) : a = b := by
  unfold Addr.add at h
  have := congrArg (fun x => x - BitVec.ofNat 64 n) h
  simpa only [BitVec.add_sub_cancel] using this

/-- From `t` on to `v`, with the code that `t` has where `v` is. -/
theorem here_at {ip0 : Addr} {g0 : Gprs} {v : State} (h0 : StateAt s t ip0 g0) (h : StateAt t v ip g) (code : BytesAt p.feat t ip ys)
    (he : ip.add ys.length = endIp) (hc : Addr.canonical p.feat.la57 endIp = true) (hs : ys.length < 2 ^ 31) : Here p s v endIp g ys := by
  have e := h.rip_eq
  exact ⟨by rw [e]; exact h0.trans h, by rw [e]; exact h.bytesAt code, by rw [e]; exact he, hc, hs⟩

theorem _root_.Trjitt.Backend.X64FundedMulti3.Native.Here.rip (h : Here p s t endIp g ys) (he : ip.add ys.length = endIp) : t.cpu.rip = ip :=
  addr_cancel (h.dest.trans he.symm)

/-- A test that skips `xs` and goes on at `ys`. -/
theorem fork {test : List Byte} {cc : X64Cond} {bad : Bool}
    (h : Here p s t endIp g (test ++ (guardJcc cc xs.length ++ (xs ++ ys))))
    (can : ∀ a : Addr, a.add ys.length = endIp → Addr.canonical p.feat.la57 a = true) (f : FlagInsn p test g cc bad) :
    ExecReach p t fun v => (bad = true ∧ Here p s v endIp g ys) ∨ (bad = false ∧ Here p s v endIp g (xs ++ ys)) := by
  have hsm := h.small
  have hd := h.dest
  have hc := h.code
  simp only [List.length_append] at hsm
  let front := test ++ guardJcc cc xs.length
  have ef : test ++ (guardJcc cc xs.length ++ (xs ++ ys)) = front ++ (xs ++ ys) := (List.append_assoc ..).symm
  rw [ef] at hc hd
  have eL : (t.cpu.rip.add (front ++ xs).length).add ys.length = endIp := by
    rw [addr_add_add, ← hd]; congr 1; simp only [List.length_append]; omega
  have base : StateAt t t t.cpu.rip g := ⟨rfl, rfl, rfl, h.kept.tf_false, h.kept.gprs_eq, rfl, rfl, rfl⟩
  have h1 : Here p t t (t.cpu.rip.add (front ++ xs).length) g (test ++ (guardJcc cc xs.length ++ xs)) :=
    ⟨base, by
      rw [← List.append_assoc] at hc
      rw [← List.append_assoc]
      exact hc.append_left, by rw [← List.append_assoc], can _ eL, by simp only [List.length_append]; omega⟩
  have tail := hc.append_right
  have eT : (t.cpu.rip.add front.length).add (xs ++ ys).length = endIp := by
    rw [addr_add_add, ← hd]; congr 1; simp only [List.length_append]
  refine (Here.branch h1 f).mono ?_
  rintro v (⟨hb, hv⟩ | ⟨hb, hv⟩)
  · have cy := tail.append_right
    rw [addr_add_add, ← List.length_append] at cy
    exact .inl ⟨hb, here_at h.kept hv cy eL h.canon (by omega)⟩
  · have hr : v.cpu.rip = t.cpu.rip.add front.length := by
      refine hv.rip ?_
      rw [addr_add_add]; congr 1; simp only [List.length_append]
    have k := hv.kept
    rw [hr] at k
    exact .inr ⟨hb, here_at h.kept k tail eT h.canon (by rw [List.length_append]; omega)⟩

theorem get_rax_ne (g : Gprs) (x : BitVec 64) {r : X64Reg} (h : r ≠ rax) : (g.set rax x).get r = g.get r :=
  gprs_get_set_ne g (Ne.symm h) x

theorem nReg_ne (b : Bool) : nReg b ≠ rax := by cases b <;> decide
theorem dReg_ne (b : Bool) : dReg b ≠ rax := by cases b <;> decide
theorem nHigh_ne (b : Bool) : nHigh b ≠ rax := by cases b <;> decide
theorem dHigh_ne (b : Bool) : dHigh b ≠ rax := by cases b <;> decide

theorem set_twice (g : Gprs) (x y : BitVec 64) : (g.set rax x).set rax y = g.set rax y := rfl

/-- One register is compared with zero. -/
theorem zero_test {x : BitVec 64} {r : X64Reg} (hr : r ≠ rax) (c : JmpCond) (hc : c = .ne ∨ c = .eq)
    (h : Here p s t endIp (s.cpu.gpr.set rax x) (guarded (alu64ri32 .cmp r 0) (if c = .ne then .ne else .e) ys)) :
    ExecReach p t fun v => Scratch s v endIp ∨
      ((c = .ne ↔ s.cpu.gpr.get r = 0) ∧ Here p s v endIp (s.cpu.gpr.set rax x) ys) := by
  unfold guarded at h
  have z : sext32To64 0 = 0 := rfl
  rcases hc with rfl | rfl
  · refine (h.branch (flag_cmp64ri p .ne (by decide) 0 (x := UInt64.ofBitVec (s.cpu.gpr.get r)) (get_rax_ne _ _ hr))).mono ?_
    rintro v (⟨_, hv⟩ | ⟨hb, hv⟩)
    · exact .inl ⟨x, hv⟩
    · refine .inr ⟨⟨fun _ => ?_, fun _ => rfl⟩, hv⟩
      have : UInt64.ofBitVec (s.cpu.gpr.get r) = sext32To64 0 := by simpa [evalJcc64] using hb
      exact congrArg UInt64.toBitVec this
  · refine (h.branch (flag_cmp64ri p .eq (by decide) 0 (x := UInt64.ofBitVec (s.cpu.gpr.get r)) (get_rax_ne _ _ hr))).mono ?_
    rintro v (⟨_, hv⟩ | ⟨hb, hv⟩)
    · exact .inl ⟨x, hv⟩
    · refine .inr ⟨⟨fun h => (by cases h), fun h => ?_⟩, hv⟩
      exfalso
      rw [h] at hb
      exact absurd hb (by decide)

/-- Whatever the guards are, the two parts are the end of the stub. -/
theorem guarded_tail {test tail rest : List Byte} (cc : X64Cond) (h : ∃ pre, rest = pre ++ tail) :
    ∃ pre, guarded test cc rest = pre ++ tail := by
  obtain ⟨pre, rfl⟩ := h
  exact ⟨test ++ (guardJcc cc (pre ++ tail).length ++ pre), by simp only [guarded, List.append_assoc]⟩

theorem front {a r tail : List Byte} (h : ∃ pre, r = pre ++ tail) : ∃ pre, a ++ r = pre ++ tail := by
  obtain ⟨pre, rfl⟩ := h; exact ⟨a ++ pre, (List.append_assoc ..).symm⟩

theorem stub_tail (q : Plan) (bias d : Int32) :
    ∃ pre, stubBytes q bias d = pre ++ (divPart q bias d ++ smallPart q bias d) := by
  have hs : ∃ pre, splitPart q bias d = pre ++ (divPart q bias d ++ smallPart q bias d) := by
    unfold splitPart
    dsimp only
    exact front (front (front (front (front (front ⟨[], rfl⟩)))))
  unfold stubBytes
  dsimp only
  refine guarded_tail _ ?_
  have ha := guarded_tail (test := alu64ri32 .cmp (nHigh q.byReg) 0) .ne (guarded_tail (test := alu64ri32 .cmp (dHigh q.byReg) 0) .ne
    (guarded_tail (test := alu64ri32 .cmp (nReg q.byReg) 0) .e (guarded_tail (test := alu64ri32 .cmp (dReg q.byReg) 0) .e hs)))
  refine front (guarded_tail _ ?_)
  split
  · exact ha
  · exact front (front (guarded_tail _ ha))

/-- **The guards.** `tl` is where the two parts begin. -/
theorem guards_exec {q : Plan} {bias d : Int32} {sp : HostSpan} {o : Nat} {fp : UInt64} {depth : Nat} {tl : Addr}
    (hb : q.bound ≤ 1000) (ht : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hr : X86SpanPerm p.feat s sp .read) (hin : o + 56 ≤ sp.len) (hea : s.cpu.gpr.get rsp = Addr.add sp.base o)
    (hx : load64 s.proc.mm.mem (Addr.add sp.base (o + 40)) = fp.toBitVec)
    (hd : load64 s.proc.mm.mem (Addr.add sp.base (o + 48)) = BitVec.ofNat 64 depth) (hdn : depth < 2 ^ 64)
    (code : BytesAt p.feat s s.cpu.rip (stubBytes q bias d)) (he : s.cpu.rip.add (stubBytes q bias d).length = endIp)
    (hc : Addr.canonical p.feat.la57 endIp = true) (hs : (stubBytes q bias d).length < 2 ^ 31)
    (te : tl.add (divPart q bias d ++ smallPart q bias d).length = endIp)
    (can : Addr.canonical p.feat.la57 (tl.add (divPart q bias d).length) = true) :
    ExecReach p s fun t => Scratch s t endIp ∨ (Passed q s.cpu.gpr depth fp d ∧ ∃ x,
      ((2 * (dOf q s.cpu.gpr).toNat ≤ (nOf q s.cpu.gpr).toNat ∧ StateAt s t tl (s.cpu.gpr.set rax x)) ∨
       (nOf q s.cpu.gpr < dOf q s.cpu.gpr ∧ StateAt s t (tl.add (divPart q bias d).length) (s.cpu.gpr.set rax x)))) := by
  have h : Here p s s endIp s.cpu.gpr (stubBytes q bias d) := ⟨⟨rfl, rfl, rfl, ht, rfl, rfl, rfl, rfl⟩, code, he, hc, hs⟩
  unfold stubBytes at h
  dsimp only at h
  refine (Here.branch h (flag_cmp64ri p .slt (by decide) _ (x := UInt64.ofBitVec s.cpu.gpr.r15) rfl)).trans ?_
  rintro t1 (⟨_, h1⟩ | ⟨hcu, h1⟩)
  · exact .refl (.inl ⟨s.cpu.gpr.rax, h1⟩)
  have cu : (q.bound : Int) ≤ s.cpu.gpr.r15.toInt := by
    have a := Int64.le_iff_toInt_le.mp (Int64.not_lt.mp (of_decide_eq_false hcu))
    have b : (Int64.ofUInt64 (sext32To64 (Int32.ofInt q.bound))).toInt = (q.bound : Int) := by
      change ((Int32.ofInt q.bound).toBitVec.signExtend 64).toInt = _
      rw [BitVec.toInt_signExtend_of_le (by decide)]
      exact Int32.toInt_ofInt_of_le (by omega) (by omega)
    rwa [b] at a
  refine (h1.load hac hr (by omega : o + 48 + 8 ≤ sp.len) (by rw [hea, ← addr_add_add]; rfl) hd).trans ?_
  intro t2 h2
  refine (Here.branch h2 (flag_cmp64ri p .ge (by decide) 61 (x := UInt64.ofNat depth) rfl)).trans ?_
  rintro t3 (⟨_, h3⟩ | ⟨hlt, h3⟩)
  · exact .refl (.inl ⟨_, h3⟩)
  have hdep : depth < 61 := by
    have a : ¬ (61 : UInt64) ≤ UInt64.ofNat depth := of_decide_eq_false hlt
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hdn] at a
    exact Nat.lt_of_not_ge a
  clear hd hdn hlt hcu h h1 h2
  -- the operands
  have args {x : BitVec 64} {v : State} (hptr : q.byReg = false → s.cpu.gpr.rdi = fp.toBitVec + d.toBitVec.signExtend 64)
      (h : Here p s v endIp (s.cpu.gpr.set rax x) (guarded (alu64ri32 .cmp (nHigh q.byReg) 0) .ne
        (guarded (alu64ri32 .cmp (dHigh q.byReg) 0) .ne (guarded (alu64ri32 .cmp (nReg q.byReg) 0) .e
        (guarded (alu64ri32 .cmp (dReg q.byReg) 0) .e (splitPart q bias d)))))) :
      ExecReach p v fun t => Scratch s t endIp ∨ (Passed q s.cpu.gpr depth fp d ∧ ∃ x,
        ((2 * (dOf q s.cpu.gpr).toNat ≤ (nOf q s.cpu.gpr).toNat ∧ StateAt s t tl (s.cpu.gpr.set rax x)) ∨
         (nOf q s.cpu.gpr < dOf q s.cpu.gpr ∧ StateAt s t (tl.add (divPart q bias d).length) (s.cpu.gpr.set rax x)))) := by
    refine (zero_test (nHigh_ne _) .ne (.inl rfl) h).trans ?_
    rintro v1 (m | ⟨a1, h⟩)
    · exact .refl (.inl m)
    refine (zero_test (dHigh_ne _) .ne (.inl rfl) h).trans ?_
    rintro v2 (m | ⟨a2, h⟩)
    · exact .refl (.inl m)
    refine (zero_test (nReg_ne _) .eq (.inr rfl) h).trans ?_
    rintro v3 (m | ⟨a3, h⟩)
    · exact .refl (.inl m)
    refine (zero_test (dReg_ne _) .eq (.inr rfl) h).trans ?_
    rintro v4 (m | ⟨a4, h⟩)
    · exact .refl (.inl m)
    have pass : Passed q s.cpu.gpr depth fp d :=
      ⟨cu, hdep, hptr, a1.mp rfl, a2.mp rfl, fun e => (by cases a3.mpr (congrArg UInt64.toBitVec e)),
        fun e => (by cases a4.mpr (congrArg UInt64.toBitVec e))⟩
    -- the split
    unfold splitPart at h
    dsimp only at h
    let big := mov64rr rax (nReg q.byReg) ++ (shift64imm .shr rax 1 ++ (alu64rr .cmp rax (dReg q.byReg) ++
      (guardJcc .b (divPart q bias d ++ smallPart q bias d).length ++ divPart q bias d)))
    have ebig : mov64rr rax (nReg q.byReg) ++ (shift64imm .shr rax 1 ++ (alu64rr .cmp rax (dReg q.byReg) ++
        (guardJcc .b (divPart q bias d ++ smallPart q bias d).length ++ (divPart q bias d ++ smallPart q bias d)))) =
        big ++ smallPart q bias d := by simp only [big, List.append_assoc]
    rw [ebig, List.length_append, Nat.add_sub_cancel] at h
    have eM : (tl.add (divPart q bias d).length).add (smallPart q bias d).length = endIp := by
      rw [addr_add_add, ← List.length_append]; exact te
    refine (fork h (fun a ha => by rw [addr_cancel (ha.trans eM.symm)]; exact can)
      (flag_cmp64rr p .lt (by decide) (x := nOf q s.cpu.gpr) (y := dOf q s.cpu.gpr)
        (get_rax_ne _ _ (nReg_ne _)) (get_rax_ne _ _ (dReg_ne _)))).trans ?_
    rintro v5 (⟨hb5, h⟩ | ⟨hb5, h⟩)
    · have hr := h.rip eM
      have k := h.kept
      rw [hr] at k
      exact .refl (.inr ⟨pass, _, .inr ⟨of_decide_eq_true hb5, k⟩⟩)
    rw [← ebig] at h
    refine (Here.insn (iMov64rr p rax (nReg q.byReg)) trivial h).trans ?_
    intro v6 h
    refine (Here.insn (iShift64imm p .shr rax 1) trivial h).trans ?_
    intro v7 h
    have hv : (iShift64imm p .shr rax 1).upd ((iMov64rr p rax (nReg q.byReg)).upd (s.cpu.gpr.set rax x)) =
        s.cpu.gpr.set rax ((nOf q s.cpu.gpr) >>> 1).toBitVec := by
      change ((s.cpu.gpr.set rax x).set rax ((s.cpu.gpr.set rax x).get (nReg q.byReg))).set rax _ = _
      rw [set_twice, set_twice]
      congr 1
      change ((s.cpu.gpr.set rax x).set rax ((s.cpu.gpr.set rax x).get (nReg q.byReg))).get rax >>> (1 % 64) = _
      rw [gprs_get_set_self, get_rax_ne _ _ (nReg_ne _)]
      rfl
    rw [hv] at h
    refine (Here.branch h (flag_cmp64rr p .lt (by decide) (x := (nOf q s.cpu.gpr) >>> 1) (y := dOf q s.cpu.gpr)
      (gprs_get_set_self _ _ _) (get_rax_ne _ _ (dReg_ne _)))).mono ?_
    rintro v8 (⟨_, h⟩ | ⟨hb8, h⟩)
    · exact .inl ⟨_, h⟩
    · have hr := h.rip te
      have k := h.kept
      rw [hr] at k
      refine .inr ⟨pass, _, .inl ⟨?_, k⟩⟩
      have := of_decide_eq_false hb8
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow] at this
      omega
  split at h3
  · rename_i hreg
    exact args (fun h => by rw [hreg] at h; cases h) h3
  · refine (h3.load hac hr (by omega : o + 40 + 8 ≤ sp.len) (by
      change s.cpu.gpr.get rsp + _ = _
      rw [hea, ← addr_add_add]; rfl) hx).trans ?_
    intro t4 h4
    refine h4.add.trans ?_
    intro t5 h5
    refine (Here.branch h5 (flag_cmp64rr p .ne (by decide) (x := UInt64.ofBitVec (fp.toBitVec + d.toBitVec.signExtend 64))
      (y := UInt64.ofBitVec s.cpu.gpr.rdi) rfl rfl)).trans ?_
    rintro t6 (⟨_, h⟩ | ⟨hne, h⟩)
    · exact .refl (.inl ⟨_, h⟩)
    · have eq : UInt64.ofBitVec (fp.toBitVec + d.toBitVec.signExtend 64) = UInt64.ofBitVec s.cpu.gpr.rdi := by
        simpa [evalJcc64] using hne
      exact args (fun _ => congrArg UInt64.toBitVec eq.symm) h

#trjitt_verify_axioms guards_exec
#trjitt_verify_axioms stub_tail

end Trjitt.Backend.X64FundedDiv64
