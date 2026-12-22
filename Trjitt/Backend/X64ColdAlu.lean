import Trjitt.Backend.X64ColdRun
import Trjitt.Backend.X64OpSimDivMacro

/-!
# The arithmetic cases of the cold stepper

With the operands in `r12` and `r13`, the case of an ALU tag either reaches the store-back label with
the guest's result in `r12`, or a division label exactly when `evalAlu64`/`evalAlu32` has no value.
-/

namespace Trjitt.Backend.X64ColdSim

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64OpSimAlu32.RegInsn Trjitt.Backend.X64OpSimAluAll
open Trjitt.Backend.X64OpSimDivMacro
open Trjitt.Backend.X64RunKit (FlagInsn)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- The registers a case may use besides its operands. -/
abbrev caseRegs : List X64Reg := [rax, rcx, rdx, r12]

def caseMask : UInt32 := 0x1007

theorem in_r12 : ((FrameSpec.regBit r12.val &&& caseMask) == FrameSpec.regBit r12.val) = true := by decide
theorem in_rax : ((FrameSpec.regBit rax.val &&& caseMask) == FrameSpec.regBit rax.val) = true := by decide
theorem in_rcx : ((FrameSpec.regBit rcx.val &&& caseMask) == FrameSpec.regBit rcx.val) = true := by decide
theorem in_rdx : ((FrameSpec.regBit rdx.val &&& caseMask) == FrameSpec.regBit rdx.val) = true := by decide
theorem in_ad : (((FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val) &&& caseMask) ==
    (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val)) = true := by decide

theorem caseMask_spares : ∀ r : X64Reg, r ∉ caseRegs → ((caseMask &&& FrameSpec.regBit r.val) == 0) = true := by
  decide

section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi : Nat} {c : Bool} {s0 s : State}
  {k : Nat} {g : Gprs} {F : List Fact} {off : UInt32 → Nat}

/-- Where a computing case ends: at `done` with the value in `r12`, or at one of the two traps. -/
def Out (a : X64Abi) (lo hi : Nat) (c : Bool) (s0 : State) (off : UInt32 → Nat) (done z v : UInt32) (g : Gprs)
    (F : List Fact) (r : Option UInt64) (s' : State) : Prop :=
  match r with
  | some u => ∃ g', CS a lo hi c s0 (off done) g' F s' ∧ g'.get r12 = u.toBitVec ∧ Keep caseRegs g g'
  | none => ∃ g', (CS a lo hi c s0 (off z) g' F s' ∨ CS a lo hi c s0 (off v) g' F s') ∧ Keep caseRegs g g'

theorem seq_out (z : RunIn prof a img hi s0) {done dz dv : UInt32} (h : CS a lo hi c s0 k g F s)
    (is : List (RegInsn prof)) {ys : List Item} (hys : ys = insItems is) (hp : Pre is g) (hw : Within caseMask is)
    {u : UInt64} (hv : (run is g).get r12 = u.toBitVec) (hc : ItemsAt img off k (ys ++ [jm done]))
    (ht : off done < img.size) : ExecReach prof s (Out a lo hi c s0 off done dz dv g F (some u)) := by
  subst hys
  obtain ⟨c1, c2⟩ := itemsAt_append.mp hc
  refine ExecReach.trans (h.insns z is hp c1) fun s1 h1 => ?_
  exact ExecReach.of_steps ((h1.goto z ht c2).mono fun s2 h2 =>
    ⟨_, h2, hv, fun r hr => run_frame is hw g r (caseMask_spares r hr)⟩)

theorem divBody_in (w32 sg q : Bool) (S : X64Reg) : Within caseMask (divBody prof w32 sg q r12 S []) := by
  cases w32 <;> cases sg <;> cases q <;> exact ⟨in_rax, in_rdx, in_ad, in_r12, trivial⟩

/-- An unsigned division: the zero test, then the dividing sequence. -/
theorem udiv_out (z : RunIn prof a img hi s0) {done dz dv : UInt32} (h : CS a lo hi c s0 k g F s) (w32 q : Bool)
    (S : X64Reg) (hS : S = r13 ∨ S = r14) {x y : UInt64} (hx : g.get r12 = x.toBitVec) (hy : g.get S = y.toBitVec)
    (hc : ItemsAt img off k ((.ins (testBytes w32 S) :: jc .e dz :: insItems (divBody prof w32 false q r12 S [])) ++ [jm done]))
    (ht : off done < img.size) (hz : off dz < img.size) :
    ExecReach prof s (Out a lo hi c s0 off done dz dv g F
      (if isZero w32 y then none else some (divVal w32 false q x y))) := by
  rw [show (.ins (testBytes w32 S) :: jc .e dz :: insItems (divBody prof w32 false q r12 S [])) ++ [jm done] =
    [.ins (testBytes w32 S), jc .e dz] ++ (insItems (divBody prof w32 false q r12 S []) ++ [jm done]) by simp] at hc
  obtain ⟨c1, c2⟩ := itemsAt_append.mp hc
  refine ExecReach.trans (ExecReach.of_steps (h.testJcc z (flag_test prof w32 hy) hz c1)) fun s1 h1 => ?_
  cases h0 : isZero w32 y with
  | true =>
    rw [h0] at h1
    exact ExecReach.refl ⟨g, Or.inl h1, Keep.refl _ _⟩
  | false =>
    rw [h0] at h1
    obtain ⟨p1, p2⟩ := divBody_spec prof w32 false q (D := r12) (S := S) (mid := []) (g := g) (x := x) (y := y) hx
      (fun g' hk => ⟨trivial, by rw [run_nil, hk S (by rcases hS with rfl | rfl <;> decide)
        (by rcases hS with rfl | rfl <;> decide)]; exact hy, rfl, rfl⟩) h0 rfl
    have hl : itemsLen [.ins (testBytes w32 S), jc .e dz] = (testBytes w32 S).length + 6 := by
      simp [itemsLen, Item.len]
    rw [hl, ← Nat.add_assoc] at c2
    refine seq_out z h1 _ rfl p1 ?_ p2 c2 ht
    exact divBody_in w32 false q S

/-! ## Tables -/

/-- The register sequence of a 64-bit operation that cannot trap. -/
def seq64 (prof : Profile) : AluOp → List (RegInsn prof)
  | .lsh => [iMov32rr prof rcx r13, iShift64cl prof .shl r12]
  | .rsh => [iMov32rr prof rcx r13, iShift64cl prof .shr r12]
  | .arsh => [iMov32rr prof rcx r13, iShift64cl prof .sar r12]
  | op => alu64RegSeq prof op r12 r13

theorem low8 (w : BitVec 64) : ((w.setWidth 32).setWidth 64).setWidth 8 = w.setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

/-- The count of a shift is in the low byte, so either move of it works. -/
theorem shift_seq (op : X64ShiftOp) (g : Gprs) :
    (run [iMov32rr prof rcx r13, iShift64cl prof op r12] g).get r12 =
      (run [iMov64rr prof rcx r13, iShift64cl prof op r12] g).get r12 := by
  simp only [run_cons, run_nil, iMov32rr, iMov64rr, iShift64cl, set1, gprs_get_set_self,
    gprs_get_set_ne _ (show (rcx : X64Reg) ≠ r12 by decide), low8]

theorem seq64_val (ver : Version) {op : AluOp} (hok : IsPureAlu64Reg op) (x y v : UInt64)
    (hv : evalAlu64 ver op false x y = some v) (g : Gprs) (hx : g.get r12 = x.toBitVec) (hy : g.get r13 = y.toBitVec) :
    (run (seq64 prof op) g).get r12 = v.toBitVec := by
  have h := alu64Reg_val prof ver hok (7 : Fin 10) (S := r13) (fun _ => by decide) x y v hv g hx hy
  cases op <;> first
    | exact h
    | exact (shift_seq _ g).trans h

theorem seq64_pre (op : AluOp) (g : Gprs) : Pre (seq64 prof op) g := by
  cases op <;> simp only [seq64, alu64RegSeq] <;> first
    | trivial
    | exact ⟨trivial, trivial⟩
    | exact ⟨trivial, trivial, trivial⟩
    | exact ⟨trivial, trivial, trivial, trivial⟩

theorem seq64_in (op : AluOp) : Within caseMask (seq64 prof op) := by
  cases op <;> simp only [seq64, alu64RegSeq] <;> first
    | trivial
    | exact ⟨in_r12, trivial⟩
    | exact ⟨in_rcx, in_r12, trivial⟩
    | exact ⟨in_rax, in_ad, in_r12, trivial⟩

/-! ## Signed division -/

theorem flag_min32 {x : UInt64} (hx : g.get r12 = x.toBitVec) :
    FlagInsn prof (alu32ri32 .cmp r12 (Int32.ofUInt32 0x80000000)) g .e (isMin true x) := by
  intro s htf hG hb
  refine (step_cmp32ri32 prof s r12 _ htf hb).mono fun s' h => ⟨h.base, ?_⟩
  rw [h.flags]
  show (Rflags.arith _ _ _ _ _).cond 4 = _
  rw [rflags_cond_e_sub, hG, hx, ← UInt64.toBitVec_toUInt32]
  unfold isMin
  rw [ite_eq_left rfl, ← u32_beq_bv]
  rfl

/-- The dividing half of a signed case. -/
def sdivTailItems (prof : Profile) (w32 m : Bool) (done : UInt32) : List Item :=
  insItems (divBody prof w32 true (!m) r12 r13 []) ++ [jm done]

def sdivTests (w32 : Bool) (z v idv : UInt32) : List Item :=
  [.ins (testBytes w32 r13), jc .e z, .ins (cmpM1Bytes w32 r13), jc .ne idv] ++
    (if w32 then [.ins (alu32ri32 .cmp r12 (Int32.ofUInt32 0x80000000))]
     else [.ins (mov64ri rax 0x8000000000000000), .ins (alu64rr .cmp r12 rax)]) ++ [jc .e v]

theorem tests_len (w32 : Bool) (z v idv : UInt32) : itemsLen (sdivTests w32 z v idv) =
    (testBytes w32 r13).length + 6 + (cmpM1Bytes w32 r13).length + 6 +
      (if w32 then (alu32ri32 .cmp r12 (Int32.ofUInt32 0x80000000)).length
        else (mov64ri rax 0x8000000000000000).length + (alu64rr .cmp r12 rax).length) + 6 := by
  cases w32 <;>
    simp only [sdivTests, itemsLen, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Item.len, List.length_cons, List.length_nil, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem sdivL_split (prof : Profile) (n m : Nat) (tag : UInt8) (w32 md : Bool) (z v done : UInt32) :
    sdivL n m tag w32 md z v done =
      [.al, .al] ++ [Item.ins (alu32ri32 .cmp rax (Int32.ofInt tag.toNat)), jc .ne (lid n m)].map L.i ++
        (sdivTests w32 z v (lid n (m + 1))).map L.i ++ [.lab (m + 1)] ++ (sdivTailItems prof w32 md done).map L.i ++
        [.lab m] := by
  cases w32 <;> cases md <;> rfl

theorem sdiv_run (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {n m : Nat} {t tag : UInt8}
    {w32 md : Bool} {dz dv done : UInt32} (hg : g.get rax = BitVec.ofNat 64 t.toNat)
    (hc : LAt img off n k (sdivL n m tag w32 md dz dv done))
    (hend : k + codeLen (sdivL n m tag w32 md dz dv done) < img.size) (ht : off done < img.size)
    (hz : off dz < img.size) (hv : off dv < img.size) {x y : UInt64} (hx : g.get r12 = x.toBitVec)
    (hy : g.get r13 = y.toBitVec) :
    ExecReach prof s (fun s' => if t = tag then Out a lo hi c s0 off done dz dv g F
        (if isZero w32 y || (isMin w32 x && isM1 w32 y) then none else some (divVal w32 true (!md) x y)) s'
      else CS a lo hi c s0 (k + codeLen (sdivL n m tag w32 md dz dv done)) g F s') := by
  have hsplit := sdivL_split prof n m tag w32 md dz dv done
  have hlen := congrArg codeLen hsplit
  rw [hsplit] at hc
  obtain ⟨hc, l2⟩ := lat_append.mp hc
  obtain ⟨hc, c4⟩ := lat_append.mp hc
  obtain ⟨hc, l1⟩ := lat_append.mp hc
  obtain ⟨hc, c2⟩ := lat_append.mp hc
  obtain ⟨-, c1⟩ := lat_append.mp hc
  rw [lat_items] at c1 c2 c4
  have hl2 : off (lid n m) = _ := l2.1
  have hl1 : off (lid n (m + 1)) = _ := l1.1
  have e0 : codeLen ([L.al, L.al] : List L) = 0 := rfl
  have el : ∀ j, codeLen [L.lab j] = 0 := fun _ => rfl
  simp only [codeLen_append, el, e0, Nat.add_zero, Nat.zero_add] at c1 c2 c4 hl1 hl2 hlen
  rw [hlen] at hend ⊢
  refine ExecReach.trans (ExecReach.of_steps (h.testJcc z (flag_tag hg) (by rw [hl2]; exact hend) c1)) fun s1 h1 => ?_
  have hcl : ∀ is : List Item, codeLen (is.map L.i) = itemsLen is := fun is => by rw [codeLen, code_items]
  simp only [hcl] at c2 c4 hl1 hl2 hend ⊢
  by_cases htt : t = tag
  rotate_left
  · have : (t != tag) = true := by simpa using htt
    simp only [this, ↓reduceIte, hl2, htt] at h1 ⊢
    exact ExecReach.refl h1
  have : (t != tag) = false := by simpa using htt
  subst htt
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
  have e6 : ∀ (bs : List Byte) (cc : X64Cond) (tt : UInt32), itemsLen [.ins bs, jc cc tt] = bs.length + 6 := by
    intro bs cc tt; simp [itemsLen, Item.len]
  rw [e6] at c2 c4 hl1 hl2 hend
  rw [← Nat.add_assoc] at c2
  generalize hk1 : k + (alu32ri32 .cmp rax (Int32.ofInt t.toNat)).length + 6 = k1 at h1 c2
  -- the zero test
  unfold sdivTests at c2
  obtain ⟨c2, c3⟩ := itemsAt_append.mp c2
  obtain ⟨c2, cmin⟩ := itemsAt_append.mp c2
  have c2' := c2
  rw [show [Item.ins (testBytes w32 r13), jc .e dz, .ins (cmpM1Bytes w32 r13), jc .ne (lid n (m + 1))] =
    [Item.ins (testBytes w32 r13), jc .e dz] ++ [.ins (cmpM1Bytes w32 r13), jc .ne (lid n (m + 1))] from rfl] at c2'
  obtain ⟨t1, t2⟩ := itemsAt_append.mp c2'
  have f0 := flag_test prof w32 hy
  cases h0 : isZero w32 y with
  | true =>
    rw [h0] at f0
    exact ExecReach.of_steps ((h1.testT z f0 hz t1).mono fun s2 h2 => ⟨g, Or.inl h2, Keep.refl _ _⟩)
  | false =>
  rw [h0] at f0
  refine ExecReach.trans (ExecReach.of_steps (h1.testF z f0 hz t1)) fun s2 h2 => ?_
  rw [e6, ← Nat.add_assoc] at t2
  -- the dividing half, from its label
  have hin : off (lid n (m + 1)) < img.size := by omega
  have divide : ∀ (g1 : Gprs) (s3 : State), CS a lo hi c s0 (off (lid n (m + 1))) g1 F s3 → Keep caseRegs g g1 →
      g1.get r12 = x.toBitVec → g1.get r13 = y.toBitVec → (true && isMin w32 x && isM1 w32 y) = false →
      ExecReach prof s3 (Out a lo hi c s0 off done dz dv g F (some (divVal w32 true (!md) x y))) := by
    intro g1 s3 h3 hk hx1 hy1 hov
    obtain ⟨p1, p2⟩ := divBody_spec prof w32 true (!md) (D := r12) (S := r13) (mid := []) (g := g1) (x := x) (y := y) hx1
      (fun g' hk => ⟨trivial, by rw [run_nil, hk r13 (by decide) (by decide)]; exact hy1, rfl, rfl⟩) h0 hov
    rw [hl1] at h3
    refine ExecReach.mono (seq_out (dz := dz) (dv := dv) z h3 _ rfl p1 (divBody_in w32 true (!md) r13) p2 (by
      unfold sdivTailItems at c4
      have : k + ((alu32ri32 .cmp rax (Int32.ofInt t.toNat)).length + 6 +
        itemsLen (sdivTests w32 dz dv (lid n (m + 1)))) = k + ((alu32ri32 .cmp rax (Int32.ofInt t.toNat)).length + 6) +
          itemsLen (sdivTests w32 dz dv (lid n (m + 1))) := by omega
      first | exact c4 | (rw [this]; exact c4) | (rw [← this]; exact c4)) ht) ?_
    rintro s4 ⟨g4, r1, r2, r3⟩
    exact ⟨g4, r1, r2, fun r hr => (r3 r hr).trans (hk r hr)⟩
  have f1 := flag_cmpM1 prof w32 hy
  cases hm1 : isM1 w32 y with
  | false =>
    rw [hm1] at f1
    refine ExecReach.trans (ExecReach.of_steps (h2.testT z f1 hin t2)) fun s3 h3 => ?_
    simp only [Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    exact divide g s3 h3 (Keep.refl _ _) hx hy (by simp [hm1])
  | true =>
  rw [hm1] at f1
  refine ExecReach.trans (ExecReach.of_steps (h2.testF z f1 hin t2)) fun s3 h3 => ?_
  simp only [Bool.false_or, Bool.and_true]
  have hminLen : itemsLen [Item.ins (testBytes w32 r13), jc .e dz, .ins (cmpM1Bytes w32 r13), jc .ne (lid n (m + 1))] =
      (testBytes w32 r13).length + 6 + ((cmpM1Bytes w32 r13).length + 6) := by simp [itemsLen, Item.len]; omega
  rw [hminLen, show ∀ p q r : Nat, p + (q + 6 + (r + 6)) = p + q + 6 + r + 6 by omega] at cmin
  -- the overflow test, whatever it leaves in `rax`
  have hov : ExecReach prof s3 (fun s4 => ∃ g1, Keep caseRegs g g1 ∧ g1.get r12 = x.toBitVec ∧ g1.get r13 = y.toBitVec ∧
      CS a lo hi c s0 (if isMin w32 x then off dv else off (lid n (m + 1))) g1 F s4) := by
    cases w32 with
    | true =>
      simp only [↓reduceIte] at cmin c3 h3 hl1 ⊢
      have cc := itemsAt_append.mpr ⟨cmin, by
        have := c3
        rw [itemsLen_append, hminLen] at this
        rw [show ∀ p q r l : Nat, p + (q + 6 + (r + 6) + l) = p + q + 6 + r + 6 + l by omega] at this
        exact this⟩
      refine ExecReach.of_steps ((h3.testJcc z (flag_min32 hx) hv cc).mono fun s4 h4 => ⟨g, Keep.refl _ _, hx, hy, h4.cast ?_ rfl fun _ hf => hf⟩)
      split
      · rfl
      · rw [hl1, tests_len, ite_eq_left rfl]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at cmin c3 h3 hl1 ⊢
      have hr12 : (g.set rax (0x8000000000000000 : UInt64).toBitVec).get r12 = x.toBitVec := by
        rw [gprs_get_set_ne _ (by decide)]; exact hx
      refine ExecReach.trans (ExecReach.of_steps (h3.insn z (iMov64ri prof rax 0x8000000000000000) trivial cmin.1)) fun s4 h4 => ?_
      have cc := itemsAt_append.mpr ⟨cmin.2, by
        have := c3
        rw [itemsLen_append, hminLen] at this
        have e : itemsLen [Item.ins (mov64ri rax 0x8000000000000000), .ins (alu64rr .cmp r12 rax)] =
            (mov64ri rax 0x8000000000000000).length + (alu64rr .cmp r12 rax).length := by simp [itemsLen, Item.len]
        rw [e, show ∀ p q r l l' : Nat, p + (q + 6 + (r + 6) + (l + l')) = p + q + 6 + r + 6 + l + l' by omega] at this
        exact this⟩
      refine ExecReach.of_steps ((h4.testJcc z (flag_cmpMin prof false (D := r12) hr12 (show (g.set rax _).get rax = _ from gprs_get_set_self _ _ _)) hv cc).mono
        fun s5 h5 => ⟨_, ?_, hr12, ?_, h5.cast ?_ rfl fun _ hf => hf⟩)
      · intro r hr
        exact gprs_get_set_ne _ (fun e => hr (by rw [← e]; decide)) _
      · exact (gprs_get_set_ne _ (by decide) _).trans hy
      split
      · rfl
      · rw [hl1, tests_len, ite_eq_right (by decide)]
        have e1 : (iMov64ri prof rax 0x8000000000000000).bs.length = (mov64ri rax 0x8000000000000000).length := rfl
        have e2 : (cmpMinBytes false r12).length = (alu64rr .cmp r12 rax).length := rfl
        omega
  refine ExecReach.trans hov ?_
  rintro s4 ⟨g1, hk, hx1, hy1, h4⟩
  cases hmn : isMin w32 x with
  | true => rw [hmn] at h4; exact ExecReach.refl ⟨g1, Or.inr h4, hk⟩
  | false =>
    rw [hmn] at h4
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact divide g1 s4 h4 hk hx1 hy1 (by simp [hmn])

#trjitt_verify_axioms sdiv_run
#trjitt_verify_axioms udiv_out
#trjitt_verify_axioms seq64_val

end

end Trjitt.Backend.X64ColdSim
