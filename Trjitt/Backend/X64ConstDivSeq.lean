import Trjitt.Backend.X64OpSimAlu32

/-!
# Constant unsigned division and remainder as instruction sequences

`constDiv64Seq` and `constDiv32Seq` are the instructions `emitX64ConstUdiv64Plan`,
`emitX64ConstUmod64Plan`, `emitX64ConstUdiv32Plan` and `emitX64ConstUmod32Plan` append, for every
plan of `chooseUdiv64Magic` and `chooseUdiv32Magic`. The remainder is `x - (x / d) * d`, or a
mask when `d` is a power of two.
-/

namespace Trjitt.Backend.X64ConstDivSeq

open ZellicX86
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Emit.ConstDiv
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64OpSimAlu32

/-! ## Every non-zero divisor has a multiply plan -/

theorem ceilDiv_bounds (P d : Nat) (hd : 0 < d) :
    P ≤ d * ((P + d - 1) / d) ∧ d * ((P + d - 1) / d) < P + d := by
  have h1 := Nat.div_add_mod (P + d - 1) d
  have h2 := Nat.mod_lt (P + d - 1) hd
  omega

/-- `chooseUdiv64Magic` finds a plan for every non-zero divisor. -/
theorem chooseUdiv64Magic_isSome (d : UInt64) (hd : d ≠ 0) :
    ∃ pl, chooseUdiv64Magic d = some pl := by
  have hn0 : d.toNat ≠ 0 := fun h => hd (UInt64.toNat_inj.mp h)
  have hlt : d.toNat < 2 ^ 64 := d.toBitVec.isLt
  unfold chooseUdiv64Magic
  generalize d.toNat = n at hn0 hlt ⊢
  dsimp only
  rw [ite_eq_right (by simpa using hn0)]
  split
  · exact ⟨_, rfl⟩
  · rename_i h1
    have h1' : n ≠ 1 := by simpa using h1
    split
    · exact ⟨_, rfl⟩
    · rename_i hpow
      split
      · exact ⟨_, rfl⟩
      · have hlo : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn0
        have hhi : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
        have hk64 : Nat.log2 n < 64 := (Nat.log2_lt hn0).mpr hlt
        generalize Nat.log2 n = k at hpow hlo hhi hk64 ⊢
        have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · subst h
            simp at hhi
            omega
          · exact h
        have hne : n ≠ 2 ^ k := fun h => hpow (by simp [← h, hk1, hk64])
        have hgt : 2 ^ k + 1 ≤ n := by omega
        have hP : 2 ^ (64 + (k + 1)) = 2 ^ 64 * 2 ^ (k + 1) := Nat.pow_add 2 64 (k + 1)
        have hP' : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        have hkle : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
        obtain ⟨c1, c2⟩ := ceilDiv_bounds (2 ^ (64 + (k + 1))) n (by omega)
        generalize (2 ^ (64 + (k + 1)) + n - 1) / n = m at c1 c2 ⊢
        have hmlo : 2 ^ 64 ≤ m := by
          refine Nat.le_of_not_lt (fun hc => ?_)
          have h3 : n * m ≤ n * (2 ^ 64 - 1) := Nat.mul_le_mul_left n (by omega)
          have h4 : n * (2 ^ 64 - 1) < 2 ^ 64 * 2 ^ (k + 1) := by
            rw [Nat.mul_comm]
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hhi))
              (Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _))
          omega
        have hmhi : m < 2 ^ 65 := by
          refine Nat.lt_of_not_le (fun hc => ?_)
          have h3 : n * 2 ^ 65 ≤ n * m := Nat.mul_le_mul_left n hc
          have h4 : (2 ^ k + 1) * 2 ^ 65 ≤ n * 2 ^ 65 := Nat.mul_le_mul_right _ hgt
          omega
        have hsum : 2 ^ 64 + (m - 2 ^ 64) = m := by omega
        have hchk : checkUdiv64MagicAdd n (m - 2 ^ 64) (k + 1) = true := by
          unfold checkUdiv64MagicAdd
          rw [hsum]
          refine decide_eq_true ⟨by omega, by omega, by omega, by omega, c1, ?_⟩
          have he : n * m - 2 ^ (64 + (k + 1)) < 2 ^ (k + 1) := by omega
          have h5 : (2 ^ 64 - 1) * (n * m - 2 ^ (64 + (k + 1))) ≤ (2 ^ 64 - 1) * 2 ^ (k + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_of_lt he)
          have h6 : (2 ^ 64 - 1) * 2 ^ (k + 1) < 2 ^ 64 * 2 ^ (k + 1) :=
            Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
          omega
        rw [ite_eq_left hchk]
        exact ⟨_, rfl⟩

/-- `chooseUdiv32Magic` finds a plan for every non-zero divisor. -/
theorem chooseUdiv32Magic_isSome (d : UInt32) (hd : d ≠ 0) :
    ∃ pl, chooseUdiv32Magic d = some pl := by
  have hn0 : d.toNat ≠ 0 := fun h => hd (UInt32.toNat_inj.mp h)
  have hlt : d.toNat < 2 ^ 32 := d.toBitVec.isLt
  unfold chooseUdiv32Magic
  generalize d.toNat = n at hn0 hlt ⊢
  dsimp only
  rw [ite_eq_right (by simpa using hn0)]
  split
  · exact ⟨_, rfl⟩
  · rename_i h1
    have h1' : n ≠ 1 := by simpa using h1
    split
    · exact ⟨_, rfl⟩
    · obtain ⟨c1, c2⟩ := ceilDiv_bounds (2 ^ 64) n (by omega)
      generalize (2 ^ 64 + n - 1) / n = m at c1 c2 ⊢
      have hm : m < 2 ^ 64 := by
        refine Nat.lt_of_not_le (fun hc => ?_)
        have h3 : 2 * 2 ^ 64 ≤ n * m := Nat.mul_le_mul (by omega) hc
        omega
      have hchk : checkUdiv32Magic n m = true := by
        unfold checkUdiv32Magic
        refine decide_eq_true ?_
        refine ⟨by omega, by omega, hm, c1, ?_⟩
        have h5 : (2 ^ 32 - 1) * (n * m - 2 ^ 64) ≤ (2 ^ 32 - 1) * 2 ^ 32 :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      rw [ite_eq_left hchk]
      exact ⟨_, rfl⟩

/-! ## Instructions -/

section Insns

variable (prof : Profile)

def iImul64rr (dst src : X64Reg) : RegInsn prof :=
  .set1 (imul64rr dst src) dst (fun g => g.get dst * g.get src)
    (fun s htf hb => step_imul64rr prof s dst src htf hb)

def iImul64rri (dst src : X64Reg) (imm : Int32) : RegInsn prof :=
  .set1 (imul64rri32 dst src imm) dst (fun g => g.get src * imm.toBitVec.signExtend 64)
    (fun s htf hb => step_imul64rri32 prof s dst src imm htf hb)

def iMovzx8 (dst src : X64Reg) : RegInsn prof :=
  .set1 (movzx8_64 dst src) dst (fun g => ((g.get src).setWidth 8).setWidth 64)
    (fun s htf hb => (step_movzx8_64 prof s dst src htf hb).mono (fun _ h => h.base))

def iMovzx16 (dst src : X64Reg) : RegInsn prof :=
  .set1 (movzx16_64 dst src) dst (fun g => ((g.get src).setWidth 16).setWidth 64)
    (fun s htf hb => (step_movzx16_64 prof s dst src htf hb).mono (fun _ h => h.base))

def iAlu64ri (op : X64AluOp) (hop : op ≠ .cmp) (dst : X64Reg) (imm : Int32) : RegInsn prof :=
  .set1 (alu64ri32 op dst imm) dst
    (fun g => evalX64Alu op (g.get dst) (imm.toBitVec.signExtend 64))
    (fun s htf hb => step_alu64ri32 prof s op hop dst imm htf hb)

def iMovabs (dst : X64Reg) (imm : UInt64) : RegInsn prof :=
  .set1 (mov64ri dst imm) dst (fun _ => imm.toBitVec)
    (fun s htf hb => step_mov64ri prof s dst imm htf hb)

variable (b : CodeBuf)

theorem emits_imul64rr (dst src : X64Reg) :
    Emits b (emitImul64rr b dst src) [iImul64rr prof dst src] :=
  .one _ (emitImul64rr_bytes b dst src) rfl

theorem emits_imul64rri (dst src : X64Reg) (imm : Int32) :
    Emits b (emitImul64rri32 b dst src imm) [iImul64rri prof dst src imm] :=
  .one _ (emitImul64rri32_bytes b dst src imm) (by unfold emitImul64rri32; x64_fix)

theorem emits_movzx8 (dst src : X64Reg) :
    Emits b (emitMovzx8_64 b dst src) [iMovzx8 prof dst src] :=
  .one _ (emitMovzx8_64_bytes b dst src) rfl

theorem emits_movzx16 (dst src : X64Reg) :
    Emits b (emitMovzx16_64 b dst src) [iMovzx16 prof dst src] :=
  .one _ (emitMovzx16_64_bytes b dst src) rfl

theorem emits_alu64ri (op : X64AluOp) (hop : op ≠ .cmp) (dst : X64Reg) (imm : Int32) :
    Emits b (emitAlu64ri32 b op dst imm) [iAlu64ri prof op hop dst imm] :=
  .one _ (emitAlu64ri32_bytes b op dst imm) rfl

theorem small_bv (v : UInt64) (hlt : v < 0x100000000) :
    (v.toBitVec.setWidth 32).setWidth 64 = v.toBitVec := by
  have h : v.toNat < 2 ^ 32 := UInt64.lt_iff_toNat_lt.mp hlt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  show v.toNat % 2 ^ 32 % 2 ^ 64 = v.toNat
  omega

theorem neg_bv (v : UInt64) (hge : v ≥ 0xFFFFFFFF80000000) :
    (Int32.ofUInt32 v.toUInt32).toBitVec.signExtend 64 = v.toBitVec := by
  have h : 0xFFFFFFFF80000000 ≤ v.toNat := UInt64.le_iff_toNat_le.mp hge
  have hlt : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  have e : (Int32.ofUInt32 v.toUInt32).toBitVec = v.toBitVec.setWidth 32 := UInt64.toBitVec_toUInt32 v
  have hn : (v.toBitVec.setWidth 32).toNat = v.toNat % 2 ^ 32 := BitVec.toNat_setWidth _ _
  have hm : (v.toBitVec.setWidth 32).msb = true := by
    rw [BitVec.msb_eq_decide, hn]
    exact decide_eq_true (by omega)
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, hm, BitVec.toNat_setWidth, hn]
  show v.toNat % 2 ^ 32 % 2 ^ 64 + (2 ^ 64 - 2 ^ 32) = v.toNat
  omega

/-- The one instruction `emitImm64Compact` picks for a constant. -/
def imm64Seq (D : X64Reg) (v : UInt64) : List (RegInsn prof) :=
  if v == 0 then [iAlu32rr prof .xor (by decide) D D]
  else if v < 0x100000000 then [iMov32ri prof D v.toUInt32]
  else if v ≥ 0xFFFFFFFF80000000 then [iMov64ri32 prof D (Int32.ofUInt32 v.toUInt32)]
  else [iMovabs prof D v]

theorem emits_imm64 (D : X64Reg) (v : UInt64) :
    Emits b (emitImm64Compact b D v) (imm64Seq prof D v) := by
  unfold emitImm64Compact imm64Seq
  split
  · exact emits_alu32rr prof b .xor (by decide) D D
  · split
    · exact emits_mov32ri prof b D _
    · split
      · exact .one _ (emitMov64ri32_bytes b D _) rfl
      · exact .one _ (emitMov64ri_bytes b D v) rfl

/-- `emitImm64Compact` leaves the constant in its register and nothing else changed. -/
theorem imm64_run (D : X64Reg) (v : UInt64) (g : Gprs) :
    RegInsn.run (imm64Seq prof D v) g = g.set D v.toBitVec := by
  unfold imm64Seq
  split
  · rename_i h0
    rw [beq_iff_eq.mp h0]
    show g.set D (((g.get D).setWidth 32 ^^^ (g.get D).setWidth 32).setWidth 64) = _
    rw [BitVec.xor_self]
    rfl
  · split
    · rename_i hlt
      show g.set D (v.toUInt32.toBitVec.setWidth 64) = _
      rw [UInt64.toBitVec_toUInt32, small_bv v hlt]
    · split
      · rename_i hge
        show g.set D ((Int32.ofUInt32 v.toUInt32).toBitVec.signExtend 64) = _
        rw [neg_bv v hge]
      · rfl

theorem imm64_within {m : UInt32} (D : X64Reg) (v : UInt64)
    (h : ((FrameSpec.regBit D.val &&& m) == FrameSpec.regBit D.val) = true) :
    RegInsn.Within m (imm64Seq prof D v) := by
  unfold imm64Seq
  repeat' split
  all_goals exact ⟨h, trivial⟩

theorem imm64_pre (D : X64Reg) (v : UInt64) (g : Gprs) : RegInsn.Pre (imm64Seq prof D v) g := by
  unfold imm64Seq
  repeat' split
  all_goals exact ⟨trivial, trivial⟩

/-- A right shift that is left out when its count is zero. -/
def shrSeq (skip : Bool) (D : X64Reg) (c : Nat) : List (RegInsn prof) :=
  if skip then [] else [iShift64imm prof .shr D c.toUInt8]

theorem emits_shr (skip : Bool) (D : X64Reg) (c : Nat) :
    Emits b (if skip then b else emitShift64imm b .shr D c.toUInt8) (shrSeq prof skip D c) := by
  unfold shrSeq
  split
  · exact Emits.nil b
  · exact emits_shift64imm prof b .shr D _

theorem shr_run (skip : Bool) (D : X64Reg) {c : Nat} (hc : c < 64) (hs : skip = true → c = 0)
    (g : Gprs) (r : X64Reg) : (RegInsn.run (shrSeq prof skip D c) g).get r =
      if D = r then BitVec.ofNat 64 ((g.get D).toNat / 2 ^ c) else g.get r := by
  have hcm : c.toUInt8.toNat % 64 = c := by
    simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show c < 256 by omega),
      Nat.mod_eq_of_lt hc]
  unfold shrSeq
  split
  · rename_i h
    rw [hs h]
    show g.get r = _
    split
    · rename_i hr
      subst hr
      simp
    · rfl
  · show (g.set D (evalX64Shift .shr (g.get D) (c.toUInt8.toNat % 64))).get r = _
    split
    · rename_i hr
      subst hr
      rw [gprs_get_set_self, hcm]
      apply BitVec.eq_of_toNat_eq
      show ((g.get D) >>> c).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (g.get D).isLt)).symm
    · rename_i hr
      exact gprs_get_set_ne _ hr _

theorem shr_within {m : UInt32} (skip : Bool) (D : X64Reg) (c : Nat)
    (h : ((FrameSpec.regBit D.val &&& m) == FrameSpec.regBit D.val) = true) :
    RegInsn.Within m (shrSeq prof skip D c) := by
  unfold shrSeq
  split
  · trivial
  · exact ⟨h, trivial⟩

theorem shr_pre (skip : Bool) (D : X64Reg) (c : Nat) (g : Gprs) :
    RegInsn.Pre (shrSeq prof skip D c) g := by
  unfold shrSeq
  split
  · trivial
  · exact ⟨trivial, trivial⟩

/-- `R := R * d`, through `T` when `d` does not fit a signed 32-bit immediate. -/
def mulDSeq (R T : X64Reg) (d : UInt64) : List (RegInsn prof) :=
  if d < 0x80000000 then [iImul64rri prof R R (Int32.ofInt d.toNat)]
  else imm64Seq prof T d ++ [iImul64rr prof R T]

theorem emits_mulD (R T : X64Reg) (d : UInt64) :
    Emits b (if d < 0x80000000 then emitImul64rri32 b R R (Int32.ofInt d.toNat)
      else emitImul64rr (emitImm64Compact b T d) R T) (mulDSeq prof R T d) := by
  unfold mulDSeq
  split
  · exact emits_imul64rri prof b R R _
  · exact (emits_imm64 prof b T d).append (emits_imul64rr prof _ R T)

theorem mulD_run {R T : X64Reg} (hRT : T ≠ R) (d : UInt64) (g : Gprs) :
    (RegInsn.run (mulDSeq prof R T d) g).get R = g.get R * d.toBitVec ∧
      ∀ r, R ≠ r → T ≠ r → (RegInsn.run (mulDSeq prof R T d) g).get r = g.get r := by
  unfold mulDSeq
  split
  · rename_i hlt
    have hd : d.toNat < 2 ^ 31 := UInt64.lt_iff_toNat_lt.mp hlt
    have hs : (Int32.ofInt d.toNat).toBitVec.signExtend 64 = d.toBitVec := by
      rw [int32_ofNat_lt31_sext64 d.toNat hd]
      exact BitVec.ofNat_toNat _ d.toBitVec ▸ by simp
    refine ⟨?_, fun r h1 _ => gprs_get_set_ne _ h1 _⟩
    show (g.set R (g.get R * (Int32.ofInt d.toNat).toBitVec.signExtend 64)).get R = _
    rw [gprs_get_set_self, hs]
  · rw [RegInsn.run_append, imm64_run]
    refine ⟨?_, fun r h1 h2 => ?_⟩
    · show (Gprs.set _ R (Gprs.get _ R * Gprs.get _ T)).get R = _
      rw [gprs_get_set_self, gprs_get_set_self, gprs_get_set_ne _ hRT]
    · show (Gprs.set _ R _).get r = _
      rw [gprs_get_set_ne _ h1, gprs_get_set_ne _ h2]

theorem mulD_within {m : UInt32} (R T : X64Reg) (d : UInt64)
    (hR : ((FrameSpec.regBit R.val &&& m) == FrameSpec.regBit R.val) = true)
    (hT : ((FrameSpec.regBit T.val &&& m) == FrameSpec.regBit T.val) = true) :
    RegInsn.Within m (mulDSeq prof R T d) := by
  unfold mulDSeq
  split
  · exact ⟨hR, trivial⟩
  · exact RegInsn.within_append _ _ (imm64_within prof T d hT) ⟨hR, trivial⟩

theorem mulD_pre (R T : X64Reg) (d : UInt64) (g : Gprs) :
    RegInsn.Pre (mulDSeq prof R T d) g := by
  unfold mulDSeq
  split
  · exact ⟨trivial, trivial⟩
  · exact RegInsn.pre_append _ _ _ (imm64_pre prof T d g) ⟨trivial, trivial⟩

end Insns

/-! ## 64-bit plans -/

/-- Whether a plan writes `rdx`. -/
def plan64Clob : Udiv64Magic → Bool
  | .one | .pow2 _ => false
  | _ => true

/-- The instructions of a 64-bit plan: the quotient when `q`, the remainder otherwise. -/
def constDiv64Seq (prof : Profile) (q : Bool) (D : X64Reg) (d : UInt64) :
    Udiv64Magic → List (RegInsn prof)
  | .one => if q then [] else [iAlu32rr prof .xor (by decide) D D]
  | .pow2 k =>
    if q then [iShift64imm prof .shr D k.toUInt8]
    else if k == 8 then [iMovzx8 prof D D]
    else if k == 16 then [iMovzx16 prof D D]
    else if k == 32 then [iMov32rr prof D D]
    else if k < 31 then [iAlu64ri prof .and (by decide) D (Int32.ofInt ((1 <<< k) - 1))]
    else imm64Seq prof rax (((1 : UInt64) <<< k.toUInt64) - 1) ++
      [iAlu64rr prof .and (by decide) D rax]
  | .mulShift m sh =>
    imm64Seq prof rax m ++ iMul64 prof D ::
      (if q then iMov64rr prof D rdx :: shrSeq prof (sh == 0) D sh
       else shrSeq prof (sh == 0) rdx sh ++ (mulDSeq prof rdx rax d ++
        [iAlu64rr prof .sub (by decide) D rdx]))
  | .mulAddShift mLow sh =>
    imm64Seq prof rax mLow ++ iMul64 prof D ::
      (if q then iAlu64rr prof .sub (by decide) D rdx :: iShift64imm prof .shr D 1 ::
          iAlu64rr prof .add (by decide) D rdx :: shrSeq prof (decide (sh ≤ 1)) D (sh - 1)
       else iMov64rr prof rax D :: iAlu64rr prof .sub (by decide) rax rdx ::
          iShift64imm prof .shr rax 1 :: iAlu64rr prof .add (by decide) rax rdx ::
          (shrSeq prof (decide (sh ≤ 1)) rax (sh - 1) ++ (mulDSeq prof rax rdx d ++
            [iAlu64rr prof .sub (by decide) D rax])))

theorem emits_constDiv64 (prof : Profile) (q : Bool) (b : CodeBuf) (D : X64Reg) (d : UInt64)
    (pl : Udiv64Magic) :
    Emits b (if q then emitX64ConstUdiv64Plan b D pl else emitX64ConstUmod64Plan b D d pl)
      (constDiv64Seq prof q D d pl) := by
  cases pl with
  | one =>
    cases q
    · exact emits_alu32rr prof b .xor (by decide) D D
    · exact Emits.nil b
  | pow2 k =>
    cases q
    · simp only [emitX64ConstUmod64Plan, constDiv64Seq, Bool.false_eq_true, ↓reduceIte]
      repeat' split
      · exact emits_movzx8 prof b D D
      · exact emits_movzx16 prof b D D
      · exact emits_mov32rr prof b D D
      · exact emits_alu64ri prof b .and (by decide) D _
      · exact (emits_imm64 prof b rax _).append (emits_alu64rr prof _ .and (by decide) D rax)
    · exact emits_shift64imm prof b .shr D _
  | mulShift m sh =>
    cases q
    · refine (emits_imm64 prof b rax m).append ((emits_mul64 prof _ D).cons ?_)
      have h1 := emits_shr prof (emitMul64 (emitImm64Compact b rax m) D) (sh == 0) rdx sh
      exact h1.append ((emits_mulD prof _ rdx rax d).append
        (emits_alu64rr prof _ .sub (by decide) D rdx))
    · refine (emits_imm64 prof b rax m).append ((emits_mul64 prof _ D).cons
        ((emits_mov64rr prof _ D rdx).cons ?_))
      exact emits_shr prof _ (sh == 0) D sh
  | mulAddShift m sh =>
    have hs : ∀ b' D', (if decide (sh ≤ 1) = true then b'
        else emitShift64imm b' .shr D' (sh - 1).toUInt8) =
        (if sh ≤ 1 then b' else emitShift64imm b' .shr D' (sh - 1).toUInt8) := by
      intro b' D'
      by_cases h : sh ≤ 1 <;> simp [h]
    cases q
    · refine (emits_imm64 prof b rax m).append ((emits_mul64 prof _ D).cons
        ((emits_mov64rr prof _ rax D).cons ((emits_alu64rr prof _ .sub (by decide) rax rdx).cons
        ((emits_shift64imm prof _ .shr rax 1).cons
        ((emits_alu64rr prof _ .add (by decide) rax rdx).cons ?_)))))
      have h1 := emits_shr prof (emitAlu64rr (emitShift64imm (emitAlu64rr (emitMov64rr
        (emitMul64 (emitImm64Compact b rax m) D) rax D) .sub rax rdx) .shr rax 1) .add rax rdx)
        (decide (sh ≤ 1)) rax (sh - 1)
      rw [hs] at h1
      exact h1.append ((emits_mulD prof _ rax rdx d).append
        (emits_alu64rr prof _ .sub (by decide) D rax))
    · refine (emits_imm64 prof b rax m).append ((emits_mul64 prof _ D).cons
        ((emits_alu64rr prof _ .sub (by decide) D rdx).cons
        ((emits_shift64imm prof _ .shr D 1).cons
        ((emits_alu64rr prof _ .add (by decide) D rdx).cons ?_))))
      have h1 := emits_shr prof (emitAlu64rr (emitShift64imm (emitAlu64rr
        (emitMul64 (emitImm64Compact b rax m) D) .sub D rdx) .shr D 1) .add D rdx)
        (decide (sh ≤ 1)) D (sh - 1)
      rw [hs] at h1
      exact h1

theorem u64_ofNat_bv {n : Nat} {v : UInt64} (h : n = v.toNat) : BitVec.ofNat 64 n = v.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, h]
  exact Nat.mod_eq_of_lt v.toBitVec.isLt

/-- The remainder from the quotient, in wrapping 64-bit arithmetic. -/
theorem umod_of_div (x d : UInt64) :
    x.toBitVec - BitVec.ofNat 64 (x.toNat / d.toNat) * d.toBitVec = (x % d).toBitVec := by
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have h1 := Nat.div_add_mod x.toNat d.toNat
  have hq : x.toNat / d.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
  show (2 ^ 64 - x.toNat / d.toNat * d.toNat % 2 ^ 64 + x.toNat) % 2 ^ 64 = (x % d).toNat
  rw [UInt64.toNat_mod, Nat.mul_comm (x.toNat / d.toNat)]
  generalize d.toNat * (x.toNat / d.toNat) = p at h1 ⊢
  generalize x.toNat % d.toNat = r at h1 ⊢
  omega

/-- The registers after loading the multiplier and multiplying: `rdx` holds the high half. -/
theorem mulHi_run (prof : Profile) {D : X64Reg} (hD0 : D ≠ rax) (m : UInt64) (g : Gprs)
    {x : UInt64} (hg : g.get D = x.toBitVec) :
    let H := (iMul64 prof D).upd (RegInsn.run (imm64Seq prof rax m) g)
    (H.get rdx).toNat = x.toNat * m.toNat / 2 ^ 64 ∧
      ∀ r, r ≠ rax → r ≠ rdx → H.get r = g.get r := by
  dsimp only
  rw [imm64_run]
  refine ⟨?_, fun r h0 h2 => ?_⟩
  · simp only [iMul64, RegInsn.set2, gprs_get_set_self, gprs_get_set_ne _ hD0.symm, hg]
    rw [bv_mul64_hi_toNat, Nat.mul_comm]
    rfl
  · show Gprs.get (Gprs.set (Gprs.set _ rax _) rdx _) r = _
    rw [gprs_get_set_ne _ h2.symm, gprs_get_set_ne _ h0.symm, gprs_get_set_ne _ h0.symm]

theorem and_mask_bv (x : UInt64) {k : Nat} {M : BitVec 64}
    (hM : M.toNat = 2 ^ k - 1) {d : UInt64} (hd : d.toNat = 2 ^ k) :
    x.toBitVec &&& M = (x % d).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  show (x.toBitVec &&& M).toNat = (x % d).toNat
  rw [BitVec.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_mod, hd]
  rfl

theorem zext_mod (x : UInt64) {w : Nat} (hw : w ≤ 64) {d : UInt64} (hd : d.toNat = 2 ^ w) :
    (x.toBitVec.setWidth w).setWidth 64 = (x % d).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  show _ = (x % d).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, UInt64.toNat_mod, hd]
  have h1 : x.toBitVec.toNat % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have h2 : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hw
  exact Nat.mod_eq_of_lt (by omega)

theorem mask_imm32 {k : Nat} (hk : k < 32) :
    (Int32.ofInt ((1 <<< k : Nat) - 1 : Int)).toBitVec.toNat = 2 ^ k - 1 := by
  revert k; decide

theorem mask_imm64 {k : Nat} (hk : k < 31) :
    ((Int32.ofInt ((1 <<< k : Nat) - 1 : Int)).toBitVec.signExtend 64).toNat = 2 ^ k - 1 := by
  revert k; decide

theorem mask_u64 {k : Nat} (hk : k < 64) :
    (((1 : UInt64) <<< k.toUInt64) - 1).toBitVec.toNat = 2 ^ k - 1 := by
  revert k; decide

/-- **Every 64-bit plan computes the quotient or the remainder** of the destination by the
    divisor the plan is valid for. -/
theorem constDiv64_val (prof : Profile) (q : Bool) {D : X64Reg} (hD0 : D ≠ rax) (hD2 : D ≠ rdx)
    {d : UInt64} {pl : Udiv64Magic} (hv : Udiv64MagicValid d pl) (g : Gprs) {x : UInt64}
    (hg : g.get D = x.toBitVec) :
    (RegInsn.run (constDiv64Seq prof q D d pl) g).get D =
      (if q then x / d else x % d).toBitVec := by
  have h20 : (rdx : X64Reg) ≠ rax := by decide
  cases pl with
  | one =>
    have hd : d = 1 := hv
    subst hd
    cases q
    · show (g.set D (((g.get D).setWidth 32 ^^^ (g.get D).setWidth 32).setWidth 64)).get D = _
      rw [gprs_get_set_self, BitVec.xor_self]
      refine Eq.trans ?_ (u64_ofNat_bv (n := 0) (v := x % 1) ?_)
      · rfl
      rw [UInt64.toNat_mod]
      exact (Nat.mod_one _).symm
    · show g.get D = (x / 1).toBitVec
      rw [hg]
      refine congrArg UInt64.toBitVec (UInt64.toNat_inj.mp ?_)
      rw [UInt64.toNat_div]
      exact (Nat.div_one _).symm
  | pow2 k =>
    obtain ⟨_, hk, hdk⟩ := hv
    cases q
    · simp only [constDiv64Seq, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i h
        have hk8 : k = 8 := beq_iff_eq.mp h
        subst hk8
        show (g.set D (((g.get D).setWidth 8).setWidth 64)).get D = _
        rw [gprs_get_set_self, hg]
        exact zext_mod x (by decide) hdk
      · split
        · rename_i h
          have hk16 : k = 16 := beq_iff_eq.mp h
          subst hk16
          show (g.set D (((g.get D).setWidth 16).setWidth 64)).get D = _
          rw [gprs_get_set_self, hg]
          exact zext_mod x (by decide) hdk
        · split
          · rename_i h
            have hk32 : k = 32 := beq_iff_eq.mp h
            subst hk32
            show (g.set D (((g.get D).setWidth 32).setWidth 64)).get D = _
            rw [gprs_get_set_self, hg]
            exact zext_mod x (by decide) hdk
          · split
            · rename_i h
              show (g.set D (g.get D &&& _)).get D = _
              rw [gprs_get_set_self, hg]
              exact and_mask_bv x (mask_imm64 h) hdk
            · rw [RegInsn.run_append, imm64_run]
              show (Gprs.set _ D (Gprs.get _ D &&& Gprs.get _ rax)).get D = _
              rw [gprs_get_set_self, gprs_get_set_self, gprs_get_set_ne _ hD0.symm, hg]
              exact and_mask_bv x (mask_u64 hk) hdk
    · have h := shr_run prof false D hk (by simp) g D
      rw [ite_eq_left rfl, hg] at h
      refine h.trans (u64_ofNat_bv ?_)
      show x.toNat / 2 ^ k = (x / d).toNat
      rw [UInt64.toNat_div, hdk]
  | mulShift m sh =>
    have hchk : checkUdiv64Magic d.toNat m.toNat sh = true := hv
    have hsh : sh < 64 := by
      unfold checkUdiv64Magic at hchk
      exact (of_decide_eq_true hchk).2.2.1
    have hsound := checkUdiv64Magic_sound d.toNat m.toNat sh x hchk
    obtain ⟨hhi, hkeep⟩ := mulHi_run prof hD0 m g hg
    simp only [constDiv64Seq]
    rw [RegInsn.run_append, RegInsn.run_cons]
    generalize (iMul64 prof D).upd (RegInsn.run (imm64Seq prof rax m) g) = H at hhi hkeep ⊢
    cases q
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [RegInsn.run_append, RegInsn.run_append]
      have hs := shr_run prof (sh == 0) rdx hsh (fun h => beq_iff_eq.mp h) H
      generalize RegInsn.run (shrSeq prof (sh == 0) rdx sh) H = H2 at hs ⊢
      obtain ⟨m1, m2⟩ := mulD_run prof (R := rdx) (T := rax) (by decide) d H2
      generalize RegInsn.run (mulDSeq prof rdx rax d) H2 = H3 at m1 m2 ⊢
      show (H3.set D (H3.get D - H3.get rdx)).get D = _
      have e1 := hs rdx
      have e2 := hs D
      rw [ite_eq_left rfl, hhi, hsound] at e1
      rw [ite_eq_right (fun h => hD2 h.symm)] at e2
      rw [gprs_get_set_self, m1, m2 D hD2.symm hD0.symm, e1, e2, hkeep D hD0 hD2, hg]
      exact umod_of_div x d
    · simp only [↓reduceIte]
      rw [RegInsn.run_cons]
      refine (shr_run prof (sh == 0) D hsh (fun h => beq_iff_eq.mp h) _ D).trans ?_
      rw [ite_eq_left rfl]
      show BitVec.ofNat 64 (((H.set D (H.get rdx)).get D).toNat / 2 ^ sh) = _
      rw [gprs_get_set_self, hhi, hsound]
      exact u64_ofNat_bv (UInt64.toNat_div x d).symm
  | mulAddShift m sh =>
    have hchk : checkUdiv64MagicAdd d.toNat m.toNat sh = true := hv
    have hsh : 1 ≤ sh ∧ sh ≤ 64 := by
      unfold checkUdiv64MagicAdd at hchk
      have h := of_decide_eq_true hchk
      exact ⟨h.2.2.1, h.2.2.2.1⟩
    have hsound := checkUdiv64MagicAdd_sound d.toNat m.toNat sh x hchk
    dsimp only at hsound
    have htle := umulh_le_self x.toNat m.toNat m.toBitVec.isLt
    have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
    obtain ⟨hhi, hkeep⟩ := mulHi_run prof hD0 m g hg
    -- the averaged quotient estimate
    have havg : ∀ t : BitVec 64, t.toNat = x.toNat * m.toNat / 2 ^ 64 →
        (((x.toBitVec - t) >>> 1) + t).toNat =
          x.toNat * m.toNat / 2 ^ 64 + (x.toNat - x.toNat * m.toNat / 2 ^ 64) / 2 := by
      intro t ht
      rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_sub, ht]
      show (((2 ^ 64 - x.toNat * m.toNat / 2 ^ 64 + x.toNat) % 2 ^ 64) >>> 1 +
        x.toNat * m.toNat / 2 ^ 64) % 2 ^ 64 = _
      rw [Nat.shiftRight_eq_div_pow]
      generalize x.toNat * m.toNat / 2 ^ 64 = u at htle ⊢
      omega
    simp only [constDiv64Seq]
    rw [RegInsn.run_append, RegInsn.run_cons]
    generalize (iMul64 prof D).upd (RegInsn.run (imm64Seq prof rax m) g) = H at hhi hkeep ⊢
    have hc : sh - 1 < 64 := by omega
    have hskip : decide (sh ≤ 1) = true → sh - 1 = 0 := fun h => by
      have := of_decide_eq_true h
      omega
    cases q
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [RegInsn.run_cons, RegInsn.run_cons, RegInsn.run_cons, RegInsn.run_cons]
      have hA : ∀ r, r ≠ rax → ((iAlu64rr prof .add (by decide) rax rdx).upd
          ((iShift64imm prof .shr rax 1).upd ((iAlu64rr prof .sub (by decide) rax rdx).upd
            ((iMov64rr prof rax D).upd H)))).get r = H.get r := by
        intro r hr
        show Gprs.get (Gprs.set (Gprs.set (Gprs.set (Gprs.set _ rax _) rax _) rax _) rax _) r = _
        simp only [gprs_get_set_ne _ hr.symm]
      have hB : ((iAlu64rr prof .add (by decide) rax rdx).upd
          ((iShift64imm prof .shr rax 1).upd ((iAlu64rr prof .sub (by decide) rax rdx).upd
            ((iMov64rr prof rax D).upd H)))).get rax =
          ((x.toBitVec - H.get rdx) >>> 1) + H.get rdx := by
        simp only [iAlu64rr, iShift64imm, iMov64rr, RegInsn.set1, gprs_get_set_self,
          gprs_get_set_ne _ h20.symm, evalX64Alu, evalX64Shift,
          hkeep D hD0 hD2, hg]
        rfl
      generalize (iAlu64rr prof .add (by decide) rax rdx).upd _ = H1 at hA hB ⊢
      rw [RegInsn.run_append, RegInsn.run_append]
      have hs := shr_run prof (decide (sh ≤ 1)) rax hc hskip H1
      generalize RegInsn.run (shrSeq prof (decide (sh ≤ 1)) rax (sh - 1)) H1 = H2 at hs ⊢
      obtain ⟨m1, m2⟩ := mulD_run prof (R := rax) (T := rdx) (by decide) d H2
      generalize RegInsn.run (mulDSeq prof rax rdx d) H2 = H3 at m1 m2 ⊢
      show (H3.set D (H3.get D - H3.get rax)).get D = _
      have e1 := hs rax
      have e2 := hs D
      rw [ite_eq_left rfl, hB, havg _ hhi, hsound] at e1
      rw [ite_eq_right (fun h => hD0 h.symm)] at e2
      rw [gprs_get_set_self, m1, m2 D hD0.symm hD2.symm, e1, e2, hA D hD0, hkeep D hD0 hD2, hg]
      exact umod_of_div x d
    · simp only [↓reduceIte]
      rw [RegInsn.run_cons, RegInsn.run_cons, RegInsn.run_cons]
      refine (shr_run prof (decide (sh ≤ 1)) D hc hskip _ D).trans ?_
      rw [ite_eq_left rfl]
      have hB : ((iAlu64rr prof .add (by decide) D rdx).upd ((iShift64imm prof .shr D 1).upd
          ((iAlu64rr prof .sub (by decide) D rdx).upd H))).get D =
          ((x.toBitVec - H.get rdx) >>> 1) + H.get rdx := by
        simp only [iAlu64rr, iShift64imm, RegInsn.set1, gprs_get_set_self,
          gprs_get_set_ne _ hD2, evalX64Alu, evalX64Shift,
          hkeep D hD0 hD2, hg]
        rfl
      rw [hB, havg _ hhi, hsound]
      exact u64_ofNat_bv (UInt64.toNat_div x d).symm

theorem constDiv64_pre (prof : Profile) (q : Bool) (D : X64Reg) (d : UInt64) (pl : Udiv64Magic)
    (g : Gprs) : RegInsn.Pre (constDiv64Seq prof q D d pl) g := by
  cases pl with
  | one => cases q <;> first | trivial | exact ⟨trivial, trivial⟩
  | pow2 k =>
    cases q
    · simp only [constDiv64Seq, Bool.false_eq_true, ↓reduceIte]
      repeat' split
      all_goals first
        | exact ⟨trivial, trivial⟩
        | exact RegInsn.pre_append _ _ _ (imm64_pre prof _ _ _) ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
  | mulShift m sh =>
    refine RegInsn.pre_append _ _ _ (imm64_pre prof _ _ _) ⟨trivial, ?_⟩
    cases q
    · exact RegInsn.pre_append _ _ _ (shr_pre prof _ _ _ _)
        (RegInsn.pre_append _ _ _ (mulD_pre prof _ _ _ _) ⟨trivial, trivial⟩)
    · exact ⟨trivial, shr_pre prof _ _ _ _⟩
  | mulAddShift m sh =>
    refine RegInsn.pre_append _ _ _ (imm64_pre prof _ _ _) ⟨trivial, ?_⟩
    cases q
    · exact ⟨trivial, trivial, trivial, trivial, RegInsn.pre_append _ _ _ (shr_pre prof _ _ _ _)
        (RegInsn.pre_append _ _ _ (mulD_pre prof _ _ _ _) ⟨trivial, trivial⟩)⟩
    · exact ⟨trivial, trivial, trivial, shr_pre prof _ _ _ _⟩

/-- A mask that contains the registers a plan writes. -/
theorem constDiv64_within (prof : Profile) (q : Bool) {D : X64Reg} (d : UInt64) (pl : Udiv64Magic)
    {m : UInt32} (hD : ((FrameSpec.regBit D.val &&& m) == FrameSpec.regBit D.val) = true)
    (h0 : ((FrameSpec.regBit rax.val &&& m) == FrameSpec.regBit rax.val) = true)
    (h2 : plan64Clob pl = true →
      ((FrameSpec.regBit rdx.val &&& m) == FrameSpec.regBit rdx.val) = true ∧
      (((FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val) &&& m) ==
        (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val)) = true) :
    RegInsn.Within m (constDiv64Seq prof q D d pl) := by
  cases pl with
  | one => cases q <;> first | trivial | exact ⟨hD, trivial⟩
  | pow2 k =>
    cases q
    · simp only [constDiv64Seq, Bool.false_eq_true, ↓reduceIte]
      repeat' split
      all_goals first
        | exact ⟨hD, trivial⟩
        | exact RegInsn.within_append _ _ (imm64_within prof _ _ h0) ⟨hD, trivial⟩
    · exact ⟨hD, trivial⟩
  | mulShift m sh =>
    obtain ⟨hr2, hr02⟩ := h2 rfl
    refine RegInsn.within_append _ _ (imm64_within prof _ _ h0) ⟨hr02, ?_⟩
    cases q
    · exact RegInsn.within_append _ _ (shr_within prof _ _ _ hr2)
        (RegInsn.within_append _ _ (mulD_within prof _ _ _ hr2 h0) ⟨hD, trivial⟩)
    · exact ⟨hD, shr_within prof _ _ _ hD⟩
  | mulAddShift m sh =>
    obtain ⟨hr2, hr02⟩ := h2 rfl
    refine RegInsn.within_append _ _ (imm64_within prof _ _ h0) ⟨hr02, ?_⟩
    cases q
    · exact ⟨h0, h0, h0, h0, RegInsn.within_append _ _ (shr_within prof _ _ _ h0)
        (RegInsn.within_append _ _ (mulD_within prof _ _ _ h0 hr2) ⟨hD, trivial⟩)⟩
    · exact ⟨hD, hD, hD, shr_within prof _ _ _ hD⟩

/-! ## 32-bit plans -/

def plan32Clob : Udiv32Magic → Bool
  | .one | .pow2 _ => false
  | _ => true

/-- `edx := edx * d`, through `rax` when `d` does not fit a signed 32-bit immediate. -/
def mulD32Seq (prof : Profile) (d : UInt32) : List (RegInsn prof) :=
  if d < 0x80000000 then [iImul32rri prof rdx rdx (Int32.ofInt d.toNat)]
  else [iMov32ri prof rax d, iImul32rr prof rdx rax]

/-- The instructions of a 32-bit plan: the quotient when `q`, the remainder otherwise. -/
def constDiv32Seq (prof : Profile) (q : Bool) (D : X64Reg) (d : UInt32) :
    Udiv32Magic → List (RegInsn prof)
  | .one => if q then [iMov32rr prof D D] else [iAlu32rr prof .xor (by decide) D D]
  | .pow2 k =>
    if q then [iShift32imm prof .shr D k.toUInt8]
    else if k == 8 then [iMovzx8 prof D D]
    else if k == 16 then [iMovzx16 prof D D]
    else [iAlu32ri prof .and (by decide) D (Int32.ofInt ((1 <<< k) - 1))]
  | .umulh m =>
    iMov32rr prof rax D :: (imm64Seq prof rdx m ++ iMul64 prof rdx ::
      (if q then [iMov64rr prof D rdx]
       else mulD32Seq prof d ++ [iAlu32rr prof .sub (by decide) D rdx]))

theorem emits_constDiv32 (prof : Profile) (q : Bool) (b : CodeBuf) (D : X64Reg) (d : UInt32)
    (pl : Udiv32Magic) :
    Emits b (if q then emitX64ConstUdiv32Plan b D pl else emitX64ConstUmod32Plan b D d pl)
      (constDiv32Seq prof q D d pl) := by
  cases pl with
  | one =>
    cases q
    · exact emits_alu32rr prof b .xor (by decide) D D
    · exact emits_mov32rr prof b D D
  | pow2 k =>
    cases q
    · simp only [emitX64ConstUmod32Plan, constDiv32Seq, Bool.false_eq_true, ↓reduceIte]
      repeat' split
      · exact emits_movzx8 prof b D D
      · exact emits_movzx16 prof b D D
      · exact emits_alu32ri prof b .and (by decide) D _
    · exact emits_shift32imm prof b .shr D _
  | umulh m =>
    cases q
    · refine (emits_mov32rr prof b rax D).cons ((emits_imm64 prof _ rdx m).append
        ((emits_mul64 prof _ rdx).cons (Emits.append (b1 := (if d < 0x80000000 then
          emitImul32rri32 (emitMul64 (emitImm64Compact (emitMov32rr b rax D) rdx m) rdx) rdx rdx
            (Int32.ofInt d.toNat)
          else emitImul32rr (emitMov32ri (emitMul64 (emitImm64Compact (emitMov32rr b rax D) rdx m)
            rdx) rax d) rdx rax)) ?_ (emits_alu32rr prof _ .sub (by decide) D rdx))))
      unfold mulD32Seq
      split
      · exact emits_imul32rri prof _ rdx rdx _
      · exact (emits_mov32ri prof _ rax d).cons (emits_imul32rr prof _ rdx rax)
    · exact (emits_mov32rr prof b rax D).cons ((emits_imm64 prof _ rdx m).append
        ((emits_mul64 prof _ rdx).cons (emits_mov64rr prof _ D rdx)))

theorem u32_ofNat_bv {n : Nat} {v : UInt32} (h : n = v.toNat) : BitVec.ofNat 32 n = v.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, h]
  exact Nat.mod_eq_of_lt v.toBitVec.isLt

theorem umod32_of_div (x d : UInt32) :
    x.toBitVec - BitVec.ofNat 32 (x.toNat / d.toNat) * d.toBitVec = (x % d).toBitVec := by
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have h1 := Nat.div_add_mod x.toNat d.toNat
  have hq : x.toNat / d.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
  show (2 ^ 32 - x.toNat / d.toNat * d.toNat % 2 ^ 32 + x.toNat) % 2 ^ 32 = (x % d).toNat
  rw [UInt32.toNat_mod, Nat.mul_comm (x.toNat / d.toNat)]
  generalize d.toNat * (x.toNat / d.toNat) = p at h1 ⊢
  generalize x.toNat % d.toNat = r at h1 ⊢
  omega

theorem mulD32_run (prof : Profile) (d : UInt32) (g : Gprs) :
    (RegInsn.run (mulD32Seq prof d) g).get rdx =
        ((g.get rdx).setWidth 32 * d.toBitVec).setWidth 64 ∧
      ∀ r, r ≠ rax → r ≠ rdx → (RegInsn.run (mulD32Seq prof d) g).get r = g.get r := by
  unfold mulD32Seq
  split
  · rename_i hlt
    have hd : d.toNat < 2 ^ 31 := UInt32.lt_iff_toNat_lt.mp hlt
    have hs : (Int32.ofInt d.toNat).toBitVec = d.toBitVec := by
      show BitVec.ofInt 32 (d.toNat : Int) = _
      rw [BitVec.ofInt_natCast]
      exact u32_ofNat_bv rfl
    refine ⟨?_, fun r _ h2 => gprs_get_set_ne _ h2.symm _⟩
    show (g.set rdx (((g.get rdx).setWidth 32 * (Int32.ofInt d.toNat).toBitVec).setWidth
      64)).get rdx = _
    rw [gprs_get_set_self, hs]
  · refine ⟨?_, fun r h0 h2 => ?_⟩
    · simp only [RegInsn.run_cons, RegInsn.run_nil, iMov32ri, iImul32rr, RegInsn.set1,
        gprs_get_set_self, gprs_get_set_ne _ (by decide : rax ≠ rdx), bv32_rt]
    · simp only [RegInsn.run_cons, RegInsn.run_nil, iMov32ri, iImul32rr, RegInsn.set1,
        gprs_get_set_ne _ h0.symm, gprs_get_set_ne _ h2.symm]

theorem zext_mod32 (x : UInt64) {w : Nat} (hw : w ≤ 32) {d : UInt32} (hd : d.toNat = 2 ^ w) :
    (x.toBitVec.setWidth w).setWidth 64 = (x.toUInt32 % d).toUInt64.toBitVec := by
  rw [uint32_toUInt64_toBitVec]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  show _ = (x.toUInt32 % d).toNat % 2 ^ 64
  rw [UInt32.toNat_mod, hd, UInt64.toNat_toUInt32]
  show x.toNat % 2 ^ w % 2 ^ 64 = _
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)]

/-- **Every 32-bit plan computes the zero-extended quotient or remainder** of the low half of
    the destination by the divisor the plan is valid for. -/
theorem constDiv32_val (prof : Profile) (q : Bool) {D : X64Reg} (hD0 : D ≠ rax) (hD2 : D ≠ rdx)
    {d : UInt32} {pl : Udiv32Magic} (hv : Udiv32MagicValid d pl) (g : Gprs) {x : UInt64}
    (hg : g.get D = x.toBitVec) :
    (RegInsn.run (constDiv32Seq prof q D d pl) g).get D =
      (if q then x.toUInt32 / d else x.toUInt32 % d).toUInt64.toBitVec := by
  have hlow : (g.get D).setWidth 32 = x.toUInt32.toBitVec := by rw [hg, UInt64.toBitVec_toUInt32]
  cases pl with
  | one =>
    have hd : d = 1 := hv
    subst hd
    cases q
    · show (g.set D (((g.get D).setWidth 32 ^^^ (g.get D).setWidth 32).setWidth 64)).get D = _
      rw [gprs_get_set_self, BitVec.xor_self]
      have h : x.toUInt32 % 1 = 0 := UInt32.toNat_inj.mp (by
        rw [UInt32.toNat_mod]
        exact Nat.mod_one _)
      show _ = (x.toUInt32 % 1).toUInt64.toBitVec
      rw [h]
      rfl
    · show (g.set D (((g.get D).setWidth 32).setWidth 64)).get D = (x.toUInt32 / 1).toUInt64.toBitVec
      have h : x.toUInt32 / 1 = x.toUInt32 := UInt32.toNat_inj.mp (by
        rw [UInt32.toNat_div]
        exact Nat.div_one _)
      rw [gprs_get_set_self, hlow, h, uint32_toUInt64_toBitVec]
  | pow2 k =>
    obtain ⟨_, hk, hdk⟩ := hv
    cases q
    · simp only [constDiv32Seq, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i h
        have hk8 : k = 8 := beq_iff_eq.mp h
        subst hk8
        show (g.set D (((g.get D).setWidth 8).setWidth 64)).get D = _
        rw [gprs_get_set_self, hg]
        exact zext_mod32 x (by decide) hdk
      · split
        · rename_i h
          have hk16 : k = 16 := beq_iff_eq.mp h
          subst hk16
          show (g.set D (((g.get D).setWidth 16).setWidth 64)).get D = _
          rw [gprs_get_set_self, hg]
          exact zext_mod32 x (by decide) hdk
        · show (g.set D (((g.get D).setWidth 32 &&&
            (Int32.ofInt ((1 <<< k : Nat) - 1 : Int)).toBitVec).setWidth 64)).get D = _
          rw [gprs_get_set_self, hlow, uint32_toUInt64_toBitVec]
          refine congrArg (BitVec.setWidth 64) (BitVec.eq_of_toNat_eq ?_)
          rw [BitVec.toNat_and, mask_imm32 hk, Nat.and_two_pow_sub_one_eq_mod]
          show x.toUInt32.toNat % 2 ^ k = (x.toUInt32 % d).toNat
          rw [UInt32.toNat_mod, hdk]
    · have hkm : k.toUInt8.toNat % 32 = k := by
        simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show k < 256 by omega),
          Nat.mod_eq_of_lt hk]
      show (g.set D ((((g.get D).setWidth 32) >>> (k.toUInt8.toNat % 32)).setWidth 64)).get D = _
      rw [gprs_get_set_self, hlow, hkm, uint32_toUInt64_toBitVec]
      refine congrArg (BitVec.setWidth 64) (BitVec.eq_of_toNat_eq ?_)
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      show x.toUInt32.toNat / 2 ^ k = (x.toUInt32 / d).toNat
      rw [UInt32.toNat_div, hdk]
  | umulh m =>
    have hsound := checkUdiv32Magic_sound d.toNat m.toNat x.toUInt32 hv
    have hq32 : x.toUInt32.toNat / d.toNat < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.toUInt32.toBitVec.isLt
    simp only [constDiv32Seq]
    rw [RegInsn.run_cons, RegInsn.run_append, RegInsn.run_cons, imm64_run]
    have hH : ((iMul64 prof rdx).upd (((iMov32rr prof rax D).upd g).set rdx m.toBitVec)).get rdx =
        (x.toUInt32 / d).toUInt64.toBitVec := by
      simp only [iMul64, iMov32rr, RegInsn.set1, RegInsn.set2, gprs_get_set_self,
        gprs_get_set_ne _ (by decide : rdx ≠ rax), hlow]
      rw [uint32_toUInt64_toBitVec]
      apply BitVec.eq_of_toNat_eq
      rw [bv_mul64_hi_toNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      show x.toUInt32.toNat % 2 ^ 64 * m.toNat / 2 ^ 64 = (x.toUInt32 / d).toNat % 2 ^ 64
      have h32 : x.toUInt32.toNat < 2 ^ 32 := x.toUInt32.toBitVec.isLt
      rw [Nat.mod_eq_of_lt (by omega), hsound, UInt32.toNat_div, Nat.mod_eq_of_lt (by omega)]
    have hK : ((iMul64 prof rdx).upd (((iMov32rr prof rax D).upd g).set rdx m.toBitVec)).get D =
        x.toBitVec := by
      simp only [iMul64, iMov32rr, RegInsn.set1, RegInsn.set2, gprs_get_set_ne _ hD0.symm,
        gprs_get_set_ne _ hD2.symm, hg]
    generalize (iMul64 prof rdx).upd (((iMov32rr prof rax D).upd g).set rdx m.toBitVec) = H
      at hH hK ⊢
    cases q
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [RegInsn.run_append]
      obtain ⟨m1, m2⟩ := mulD32_run prof d H
      generalize RegInsn.run (mulD32Seq prof d) H = H3 at m1 m2 ⊢
      show (H3.set D (((H3.get D).setWidth 32 - (H3.get rdx).setWidth 32).setWidth 64)).get D = _
      rw [gprs_get_set_self, m1, m2 D hD0 hD2, hK, hH, bv32_rt, uint32_toUInt64_toBitVec, bv32_rt,
        ← UInt64.toBitVec_toUInt32, uint32_toUInt64_toBitVec,
        ← u32_ofNat_bv (v := x.toUInt32 / d) (UInt32.toNat_div _ _).symm, umod32_of_div]
    · show (H.set D (H.get rdx)).get D = _
      rw [gprs_get_set_self, hH]
      rfl

theorem constDiv32_pre (prof : Profile) (q : Bool) (D : X64Reg) (d : UInt32) (pl : Udiv32Magic)
    (g : Gprs) : RegInsn.Pre (constDiv32Seq prof q D d pl) g := by
  cases pl with
  | one => cases q <;> exact ⟨trivial, trivial⟩
  | pow2 k =>
    cases q
    · simp only [constDiv32Seq, Bool.false_eq_true, ↓reduceIte]
      repeat' split
      all_goals exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
  | umulh m =>
    refine ⟨trivial, RegInsn.pre_append _ _ _ (imm64_pre prof _ _ _) ⟨trivial, ?_⟩⟩
    cases q
    · refine RegInsn.pre_append _ _ _ ?_ ⟨trivial, trivial⟩
      unfold mulD32Seq
      split
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, trivial, trivial⟩
    · exact ⟨trivial, trivial⟩

theorem constDiv32_within (prof : Profile) (q : Bool) {D : X64Reg} (d : UInt32) (pl : Udiv32Magic)
    {m : UInt32} (hD : ((FrameSpec.regBit D.val &&& m) == FrameSpec.regBit D.val) = true)
    (h0 : ((FrameSpec.regBit rax.val &&& m) == FrameSpec.regBit rax.val) = true)
    (h2 : plan32Clob pl = true →
      ((FrameSpec.regBit rdx.val &&& m) == FrameSpec.regBit rdx.val) = true ∧
      (((FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val) &&& m) ==
        (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val)) = true) :
    RegInsn.Within m (constDiv32Seq prof q D d pl) := by
  cases pl with
  | one => cases q <;> exact ⟨hD, trivial⟩
  | pow2 k =>
    cases q
    · simp only [constDiv32Seq, Bool.false_eq_true, ↓reduceIte]
      repeat' split
      all_goals exact ⟨hD, trivial⟩
    · exact ⟨hD, trivial⟩
  | umulh mm =>
    obtain ⟨hr2, hr02⟩ := h2 rfl
    refine ⟨h0, RegInsn.within_append _ _ (imm64_within prof _ _ hr2) ⟨hr02, ?_⟩⟩
    cases q
    · refine RegInsn.within_append _ _ ?_ ⟨hD, trivial⟩
      unfold mulD32Seq
      split
      · exact ⟨hr2, trivial⟩
      · exact ⟨h0, hr2, trivial⟩
    · exact ⟨hD, trivial⟩

#trjitt_verify_axioms chooseUdiv64Magic_isSome
#trjitt_verify_axioms chooseUdiv32Magic_isSome
#trjitt_verify_axioms imm64_run
#trjitt_verify_axioms emits_constDiv64
#trjitt_verify_axioms constDiv64_val
#trjitt_verify_axioms constDiv64_pre
#trjitt_verify_axioms constDiv64_within
#trjitt_verify_axioms emits_constDiv32
#trjitt_verify_axioms constDiv32_val
#trjitt_verify_axioms constDiv32_pre
#trjitt_verify_axioms constDiv32_within

end Trjitt.Backend.X64ConstDivSeq
