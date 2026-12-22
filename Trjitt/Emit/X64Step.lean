import Trjitt.Emit.X64Encoder

/-!
# Single-Instruction Execution Lemmas Over `ZellicX86.step` (`Trjitt.Emit.X64Step`)

Universally quantified (`∀ prof s dst src imm ...`) single-step forward-simulation theorems
connecting every x86-64 byte encoder in `Trjitt.Emit.X64Encoder` directly to `ZellicX86.step`
and `ZellicX86.run` (`ExecSteps prof 1 s ...`).

Every theorem holds for **all** `QuietOracle` environment choices — in particular, across **all**
nondeterministic Intel SDM / AMD APM undefined flag bits (`AND`/`OR`/`XOR`/`TEST`, `SHL`/`SHR`/`SAR`,
`MUL`/`IMUL`, `DIV`/`IDIV`) — and passes `#trjitt_verify_axioms` (`⊆ [propext, Classical.choice, Quot.sound]`).
-/

namespace Trjitt.Emit.X64Step

open ZellicX86
open ZellicX86.Decode
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder

/-! ## 1. Uniform Post-Step State Relation (`StateAt`) -/

/-- Post-instruction architectural state predicate over `ZellicX86.State`:
    preserves process virtual memory (`proc`), protection keys (`pkru`), and `rflags.tf = false`,
    fixes next `rip` and `gprs`, and leaves Intel/AMD undefined status flags completely unconstrained.
    The vector and opmask registers (`cpu.vec`), the kernel's per-thread record (`thread`, which
    holds the shadow stack) and the alignment-check flag `rflags.ac` are unchanged. -/
structure StateAt (s s' : State) (targetRip : Addr) (newGprs : Gprs) : Prop where
  proc_eq   : s'.proc = s.proc
  pkru_eq   : s'.cpu.pkru = s.cpu.pkru
  rip_eq    : s'.cpu.rip = targetRip
  tf_false  : s'.cpu.rflags.tf = false
  gprs_eq   : s'.cpu.gpr = newGprs
  vec_eq    : s'.cpu.vec = s.cpu.vec
  thread_eq : s'.thread = s.thread
  acdf_eq   : (s'.cpu.rflags.ac, s'.cpu.rflags.df) = (s.cpu.rflags.ac, s.cpu.rflags.df)

theorem StateAt.ac_eq {s s' : State} {rip : Addr} {g : Gprs} (h : StateAt s s' rip g) :
    s'.cpu.rflags.ac = s.cpu.rflags.ac := congrArg Prod.fst h.acdf_eq

theorem StateAt.df_eq {s s' : State} {rip : Addr} {g : Gprs} (h : StateAt s s' rip g) :
    s'.cpu.rflags.df = s.cpu.rflags.df := congrArg Prod.snd h.acdf_eq

theorem StateAt.bytesAt {feat : Features} {s s' : State} {targetRip base : Addr}
    {newGprs : Gprs} {bs : List Byte}
    (h : StateAt s s' targetRip newGprs) (hb : BytesAt feat s base bs) :
    BytesAt feat s' base bs :=
  hb.of_same_mem_pkru (by rw [h.proc_eq]) h.pkru_eq

theorem StateAt.trans {s s1 s2 : State} {rip1 rip2 : Addr} {g1 g2 : Gprs}
    (h1 : StateAt s s1 rip1 g1) (h2 : StateAt s1 s2 rip2 g2) :
    StateAt s s2 rip2 g2 :=
  ⟨h2.proc_eq.trans h1.proc_eq, h2.pkru_eq.trans h1.pkru_eq, h2.rip_eq, h2.tf_false, h2.gprs_eq,
    h2.vec_eq.trans h1.vec_eq, h2.thread_eq.trans h1.thread_eq, h2.acdf_eq.trans h1.acdf_eq⟩

/-- Extension of `StateAt` recording a predicate on post-instruction `Rflags` (used for `CMP`/`TEST`). -/
structure StateAtFlags (s s' : State) (targetRip : Addr) (newGprs : Gprs)
    (fPred : Rflags → Prop) : Prop where
  base  : StateAt s s' targetRip newGprs
  flags : fPred s'.cpu.rflags

/-! ## 2. Pure-Kernel Bit-Vector Arithmetic & Signed-Division Bridges -/

theorem setWidth_64_self (x : BitVec 64) : x.setWidth 64 = x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt x.isLt]

theorem readOp_reg64 (s : State) (r : X64Reg) :
    (readOp 64 (.reg ⟨64, r.val, false⟩)).run feat sl s =
      .pure (.ok (s.cpu.gpr.get r) s) := by
  simp [readOp, Prog.readReg, Prog.run, Prog.bind, Bind.bind, Pure.pure,
        regOf_val, setWidth_64_self]

theorem readOp_reg32 (s : State) (r : X64Reg) :
    (readOp 32 (.reg ⟨32, r.val, false⟩)).run feat sl s =
      .pure (.ok ((s.cpu.gpr.get r).setWidth 32) s) := by
  simp [readOp, Prog.readReg, Prog.run, Prog.bind, Bind.bind, Pure.pure, regOf_val]

theorem writeOp_reg64 (s : State) (r : X64Reg) (v : BitVec 64) :
    (writeOp (.reg ⟨64, r.val, false⟩) v).run feat sl s =
      .pure (.ok () (s.modCpu fun c => { c with gpr := c.gpr.set r v })) := by
  simp [writeOp, Prog.writeReg, Prog.run, Prog.bind, Bind.bind, Pure.pure,
        regOf_val, setWidth_64_self]

theorem writeOp_reg32 (s : State) (r : X64Reg) (v : BitVec 32) :
    (writeOp (.reg ⟨32, r.val, false⟩) v).run feat sl s =
      .pure (.ok () (s.modCpu fun c => { c with gpr := c.gpr.set r (v.setWidth 64) })) := by
  simp [writeOp, Prog.writeReg, Prog.run, Prog.bind, Bind.bind, Pure.pure, regOf_val]

theorem bitvec_add_zero_bool {w : Nat} (x y : BitVec w) :
    x + y + (BitVec.ofBool false).setWidth w = x + y := by
  simp [BitVec.ofBool]

theorem bitvec_sub_zero_bool {w : Nat} (x y : BitVec w) :
    x - y - (BitVec.ofBool false).setWidth w = x - y := by
  simp [BitVec.ofBool]

theorem bitvec_signExtend_mul_setWidth {w : Nat} (x y : BitVec w) :
    (x.signExtend (2 * w) * y.signExtend (2 * w)).setWidth w = x * y := by
  have hsext_mod : ∀ (z : BitVec w), (z.signExtend (2 * w)).toNat % 2 ^ w = z.toNat := by
    intro z
    have heq : (z.signExtend (2 * w)).setWidth w = z := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_signExtend]
      have hle : w ≤ 2 * w := by omega
      have hlt := z.isLt
      have hmod : z.toNat % 2 ^ (2 * w) = z.toNat :=
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hle))
      by_cases hm : z.msb
      · simp only [hm, ↓reduceIte, BitVec.toNat_setWidth, hmod]
        have hpow : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add]; congr 1; omega
        have hsub : 2 ^ (2 * w) - 2 ^ w = (2 ^ w - 1) * 2 ^ w := by
          rw [hpow, Nat.sub_mul, Nat.one_mul]
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, BitVec.toNat_setWidth, hmod]
        exact Nat.mod_eq_of_lt hlt
    simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat heq
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_mul]
  have hdvd : 2 ^ w ∣ 2 ^ (2 * w) := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod, hsext_mod x, hsext_mod y]

/-- Zero-extended `0 ++ lo` has `toNat = lo.toNat` (unsigned `DIV` dividend). -/
theorem zero_append_toNat {w : Nat} (lo : BitVec w) :
    (((0 : BitVec w) ++ lo).setWidth (2 * w)).toNat = lo.toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_append]
  have hzero : (0 : BitVec w).toNat = 0 := by simp
  rw [hzero, Nat.zero_shiftLeft, Nat.zero_or]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Sign-filled `hi ++ lo` (from `CQO`/`CDQ`) equals `lo.signExtend (2 * w)`. -/
theorem signFill_append_eq_signExtend {w : Nat} (lo : BitVec w) :
    ((if lo.msb then BitVec.allOnes w else 0) ++ lo).setWidth (2 * w) = lo.signExtend (2 * w) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_signExtend, hi,
             decide_true, Bool.true_and]
  by_cases hlt : i < w
  · simp [hlt]
  · have hsub : i - w < w := by omega
    simp only [hlt, decide_false, ↓reduceIte, Bool.false_eq_true]
    cases hm : lo.msb <;> simp [hm, hsub]

/-- Sign-filled `hi ++ lo` (from `CQO`/`CDQ`) has `toInt = lo.toInt` (signed `IDIV` dividend). -/
theorem signFill_append_toInt {w : Nat} (hw : 0 < w) (lo : BitVec w) :
    (((if lo.msb then BitVec.allOnes w else 0) ++ lo).setWidth (2 * w)).toInt = lo.toInt := by
  rw [signFill_append_eq_signExtend]
  have h2w : 2 * w = w + w := by omega
  have hpow : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [h2w, Nat.pow_add]
  have hpowW : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hlt := lo.isLt
  have h2le : 2 ≤ 2 ^ w := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ w); simpa using this
  have h2wGe : 2 * 2 ^ w ≤ 2 ^ (2 * w) := by
    rw [hpow]; exact Nat.mul_le_mul_right (2 ^ w) h2le
  have hmsb : lo.msb = decide (2 ^ (w - 1) ≤ lo.toNat) := by
    rw [BitVec.msb_eq_toInt, BitVec.toInt]
    by_cases h : lo.toNat < 2 ^ (w - 1)
    · have h2 : 2 * lo.toNat < 2 ^ w := by omega
      have hge : ¬ (2 ^ (w - 1) ≤ lo.toNat) := by omega
      have hnn : ¬ ((lo.toNat : Int) < 0) := by omega
      simp only [h2, hge, hnn, ↓reduceIte, decide_false]
    · have h2 : ¬ (2 * lo.toNat < 2 ^ w) := by omega
      have hge : 2 ^ (w - 1) ≤ lo.toNat := by omega
      have hneg : (lo.toNat : Int) - ((2 ^ w : Nat) : Int) < 0 := by omega
      simp only [h2, hge, hneg, ↓reduceIte, decide_true]
  have hmod : lo.toNat % 2 ^ (2 * w) = lo.toNat :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt (by omega))
  rw [BitVec.toInt, BitVec.toInt, BitVec.toNat_signExtend, BitVec.toNat_setWidth, hmod]
  cases hm : lo.msb with
  | false =>
    have hlo : lo.toNat < 2 ^ (w - 1) := by rw [hmsb] at hm; simp at hm; exact hm
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have h1 : 2 * lo.toNat < 2 ^ (2 * w) := by omega
    have h2 : 2 * lo.toNat < 2 ^ w := by omega
    simp only [h1, h2, ↓reduceIte]
  | true =>
    have hlo : 2 ^ (w - 1) ≤ lo.toNat := by rw [hmsb] at hm; simp at hm; exact hm
    simp only [↓reduceIte]
    have h1 : ¬ (2 * (lo.toNat + (2 ^ (2 * w) - 2 ^ w)) < 2 ^ (2 * w)) := by omega
    have h2 : ¬ (2 * lo.toNat < 2 ^ w) := by omega
    simp only [h1, h2, ↓reduceIte]
    omega

/-- Pure-kernel signed-division overflow-absence theorem:
    whenever `b ≠ 0` and `¬ (a = -2^(w-1) ∧ b = -1)`, `Int.tdiv a b` fits in `[-2^(w-1), 2^(w-1))`
    so x86-64 `IDIV` NEVER raises `#DE`! -/
theorem tdiv_in_signed_range {w : Nat} (hw : 0 < w) {a b : Int}
    (haL : -(2 ^ (w - 1) : Int) ≤ a) (haU : a < (2 ^ (w - 1) : Int))
    (hbL : -(2 ^ (w - 1) : Int) ≤ b) (hbU : b < (2 ^ (w - 1) : Int))
    (hb0 : b ≠ 0) (hnoOvf : ¬ (a = -(2 ^ (w - 1) : Int) ∧ b = -1)) :
    ¬ (a.tdiv b < -(2 ^ (w - 1) : Int) ∨ (2 ^ (w - 1) : Int) ≤ a.tdiv b) := by
  have hMnat : ((2 ^ (w - 1) : Nat) : Int) = (2 ^ (w - 1) : Int) := by simp
  let M : Nat := 2 ^ (w - 1)
  have hMpos : 0 < M := Nat.two_pow_pos (w - 1)
  change ¬ (a.tdiv b < -(2 ^ (w - 1) : Int) ∨ (2 ^ (w - 1) : Int) ≤ a.tdiv b)
  rw [← hMnat] at haL haU hbL hbU hnoOvf ⊢
  change -(M : Int) ≤ a at haL
  change a < (M : Int) at haU
  change -(M : Int) ≤ b at hbL
  change b < (M : Int) at hbU
  change ¬ (a = -(M : Int) ∧ b = -1) at hnoOvf
  change ¬ (a.tdiv b < -(M : Int) ∨ (M : Int) ≤ a.tdiv b)
  have hAbs : (a.tdiv b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b
  have hbAbs : 0 < b.natAbs := Int.natAbs_pos.mpr hb0
  by_cases hb1 : b = 1
  · subst hb1; rw [Int.tdiv_one]; omega
  · by_cases hbm1 : b = -1
    · subst hbm1
      have haGt : -(M : Int) < a := by
        by_cases heq : a = -(M : Int)
        · exact absurd ⟨heq, rfl⟩ hnoOvf
        · omega
      rw [Int.tdiv_neg, Int.tdiv_one]
      omega
    · have hbGe2 : 2 ≤ b.natAbs := by omega
      have haLeM : a.natAbs ≤ M := by omega
      have hbm : 2 * M ≤ b.natAbs * M := Nat.mul_le_mul_right M hbGe2
      have hqLt : a.natAbs / b.natAbs < M :=
        Nat.div_lt_of_lt_mul (by omega)
      have hAbsLt : (a.tdiv b).natAbs < M := by rw [hAbs]; exact hqLt
      omega

theorem bitvec_toInt_bounds {w : Nat} (hw : 0 < w) (x : BitVec w) :
    -(2 ^ (w - 1) : Int) ≤ x.toInt ∧ x.toInt < (2 ^ (w - 1) : Int) := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hM : ((2 ^ (w - 1) : Nat) : Int) = (2 ^ (w - 1) : Int) := by simp
  have hlt := x.isLt
  rw [← hM, BitVec.toInt]
  split <;> omega

theorem bitvec_toInt_eq_neg_pow_iff {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.toInt = -(2 ^ (w - 1) : Int) ↔ x = BitVec.ofNat w (2 ^ (w - 1)) := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hM : ((2 ^ (w - 1) : Nat) : Int) = (2 ^ (w - 1) : Int) := by simp
  have hlt := x.isLt
  have hpowLt : 2 ^ (w - 1) < 2 ^ w := by omega
  rw [← hM]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpowLt]
    rw [BitVec.toInt] at h
    split at h <;> omega
  · intro h
    subst h
    rw [BitVec.toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpowLt]
    have hnot : ¬ (2 * 2 ^ (w - 1) < 2 ^ w) := by omega
    simp only [hnot, ↓reduceIte]
    omega

theorem bitvec_toInt_eq_neg_one_iff {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.toInt = -1 ↔ x = BitVec.allOnes w := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hlt := x.isLt
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_allOnes]
    rw [BitVec.toInt] at h
    split at h <;> omega
  · intro h
    subst h
    rw [BitVec.toInt, BitVec.toNat_allOnes]
    have hnot : ¬ (2 * (2 ^ w - 1) < 2 ^ w) := by omega
    simp only [hnot, ↓reduceIte]
    have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    omega

/-! ## 3. Reusable Single-Instruction `ZellicX86.step` Theorems -/

/-- `MOV r64, r64` (`REX.W 89 /r`). -/
theorem step_mov64rr (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 3) (s.cpu.gpr.set dst (s.cpu.gpr.get src))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64rr prof.feat f dst src) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  simp [setWidth_64_self]

/-- `MOV r32, r32` (`[REX] 89 /r`, zero-extending to 64 bits). -/
theorem step_mov32rr (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov32rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add (mov32rr dst src).length)
        (s.cpu.gpr.set dst (((s.cpu.gpr.get src).setWidth 32).setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov32rr prof.feat f dst src) ?_
  trjitt_x86_req
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, htf, rfl, rfl, rfl, rfl⟩⟩

/-- `MOVABS r64, imm64` (`REX.W B8+rd io`). -/
theorem step_mov64ri (prof : Profile) (s : State) (dst : X64Reg) (imm : UInt64)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64ri dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 10) (s.cpu.gpr.set dst imm.toBitVec)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64ri prof.feat f dst imm) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  have himm : BitVec.ofNat 64 imm.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  simp [himm, setWidth_64_self]

/-- `MOV r64, sign-ext imm32` (`REX.W C7 /0 id`). -/
theorem step_mov64ri32 (prof : Profile) (s : State) (dst : X64Reg) (imm : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64ri32 dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 7) (s.cpu.gpr.set dst (imm.toBitVec.signExtend 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64ri32 prof.feat f dst imm) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  have hsext := decode_sext32_64_toNat imm.toUInt32
  have heq : imm.toUInt32.toBitVec = imm.toBitVec := rfl
  simp [hsext, heq, setWidth_64_self]

/-- `MOV r32, imm32` (`[REX] B8+rd id`, zero-extending to 64 bits). -/
theorem step_mov32ri (prof : Profile) (s : State) (dst : X64Reg) (imm : UInt32)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov32ri dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add (mov32ri dst imm).length)
        (s.cpu.gpr.set dst (imm.toBitVec.setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov32ri prof.feat f dst imm) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  have himm : BitVec.ofNat 32 imm.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  simp [himm]

/-- `MOVSXD r64, r32` (`REX.W 63 /r`). -/
theorem step_movsxd (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (movsxd dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 3)
        (s.cpu.gpr.set dst (((s.cpu.gpr.get src).setWidth 32).signExtend 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_movsxd prof.feat f dst src) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  simp [setWidth_64_self]

/-- Pure ALU result helper for `X64AluOp` (`add`/`or`/`and`/`sub`/`xor`). -/
def evalX64Alu {w : Nat} : X64AluOp → BitVec w → BitVec w → BitVec w
  | .add, x, y => x + y
  | .or,  x, y => x ||| y
  | .and, x, y => x &&& y
  | .sub, x, y => x - y
  | .xor, x, y => x ^^^ y
  | .cmp, x, _ => x

/-- `ALU64 r64, r64` (`ADD`/`OR`/`AND`/`SUB`/`XOR`). -/
theorem step_alu64rr (prof : Profile) (s : State) (op : X64AluOp) (hop : op ≠ .cmp)
    (dst src : X64Reg) (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr op dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 3)
        (s.cpu.gpr.set dst (evalX64Alu op (s.cpu.gpr.get dst) (s.cpu.gpr.get src)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64rr prof.feat f op dst src) ?_
  cases op with
  | cmp => exact absurd rfl hop
  | add | sub | and | or | xor =>
    simp only [X64AluOp.toMn, evalX64Alu]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
    simp [setWidth_64_self, bitvec_add_zero_bool, bitvec_sub_zero_bool]

/-- `ALU32 r32, r32` (`ADD`/`OR`/`AND`/`SUB`/`XOR`, zero-extending to 64 bits). -/
theorem step_alu32rr (prof : Profile) (s : State) (op : X64AluOp) (hop : op ≠ .cmp)
    (dst src : X64Reg) (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu32rr op dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add (alu32rr op dst src).length)
        (s.cpu.gpr.set dst
          ((evalX64Alu op ((s.cpu.gpr.get dst).setWidth 32) ((s.cpu.gpr.get src).setWidth 32)).setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu32rr prof.feat f op dst src) ?_
  cases op with
  | cmp => exact absurd rfl hop
  | add | sub | and | or | xor =>
    simp only [X64AluOp.toMn, evalX64Alu]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
    simp [bitvec_add_zero_bool, bitvec_sub_zero_bool]

/-- `ALU64 r64, imm32` (`ADD`/`OR`/`AND`/`SUB`/`XOR`, compact `imm8` or `imm32`). -/
theorem step_alu64ri32 (prof : Profile) (s : State) (op : X64AluOp) (hop : op ≠ .cmp)
    (dst : X64Reg) (imm : Int32) (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64ri32 op dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add (alu64ri32 op dst imm).length)
        (s.cpu.gpr.set dst (evalX64Alu op (s.cpu.gpr.get dst) (imm.toBitVec.signExtend 64)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64ri32 prof.feat f op dst imm) ?_
  have hsext := decode_sext32_64_toNat imm.toUInt32
  have heq : imm.toUInt32.toBitVec = imm.toBitVec := rfl
  cases op with
  | cmp => exact absurd rfl hop
  | add | sub | and | or | xor =>
    simp only [X64AluOp.toMn, evalX64Alu]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
    simp [hsext, heq, setWidth_64_self, bitvec_add_zero_bool, bitvec_sub_zero_bool]

/-- `ALU32 r32, imm32` (`ADD`/`OR`/`AND`/`SUB`/`XOR`, zero-extending to 64 bits). -/
theorem step_alu32ri32 (prof : Profile) (s : State) (op : X64AluOp) (hop : op ≠ .cmp)
    (dst : X64Reg) (imm : Int32) (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu32ri32 op dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add (alu32ri32 op dst imm).length)
        (s.cpu.gpr.set dst
          ((evalX64Alu op ((s.cpu.gpr.get dst).setWidth 32) imm.toBitVec).setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu32ri32 prof.feat f op dst imm) ?_
  have himm : BitVec.ofNat 32 imm.toUInt32.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have : imm.toUInt32.toNat = imm.toBitVec.toNat := rfl
    simp [BitVec.toNat_ofNat, this, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  cases op with
  | cmp => exact absurd rfl hop
  | add | sub | and | or | xor =>
    simp only [X64AluOp.toMn, evalX64Alu]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
    simp [himm, bitvec_add_zero_bool, bitvec_sub_zero_bool]

/-- `CMP r64, r64`: preserves all GPRs, sets exact subtraction flags. -/
theorem step_cmp64rr (prof : Profile) (s : State) (a b : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr .cmp a b)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 3) s.cpu.gpr (fun f' =>
        let x := s.cpu.gpr.get a
        let y := s.cpu.gpr.get b
        f' = { s.cpu.rflags with rf := false }.arith (x - y)
               (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64rr prof.feat f .cmp a b) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  simp [setWidth_64_self, bitvec_sub_zero_bool]

/-- `CMP r32, r32`: preserves all GPRs, sets exact 32-bit subtraction flags. -/
theorem step_cmp32rr (prof : Profile) (s : State) (a b : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu32rr .cmp a b)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add (alu32rr .cmp a b).length) s.cpu.gpr (fun f' =>
        let x := (s.cpu.gpr.get a).setWidth 32
        let y := (s.cpu.gpr.get b).setWidth 32
        f' = { s.cpu.rflags with rf := false }.arith (x - y)
               (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu32rr prof.feat f .cmp a b) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  simp [bitvec_sub_zero_bool]

/-- `CMP r64, sign-ext imm32`: preserves all GPRs, sets exact 64-bit subtraction flags. -/
theorem step_cmp64ri32 (prof : Profile) (s : State) (a : X64Reg) (imm : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64ri32 .cmp a imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add (alu64ri32 .cmp a imm).length) s.cpu.gpr (fun f' =>
        let x := s.cpu.gpr.get a
        let y := imm.toBitVec.signExtend 64
        f' = { s.cpu.rflags with rf := false }.arith (x - y)
               (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64ri32 prof.feat f .cmp a imm) ?_
  have hsext := decode_sext32_64_toNat imm.toUInt32
  have heq : imm.toUInt32.toBitVec = imm.toBitVec := rfl
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  simp [hsext, heq, setWidth_64_self, bitvec_sub_zero_bool]

/-- `CMP r32, imm32`: preserves all GPRs, sets exact 32-bit subtraction flags. -/
theorem step_cmp32ri32 (prof : Profile) (s : State) (a : X64Reg) (imm : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu32ri32 .cmp a imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add (alu32ri32 .cmp a imm).length) s.cpu.gpr (fun f' =>
        let x := (s.cpu.gpr.get a).setWidth 32
        let y := imm.toBitVec
        f' = { s.cpu.rflags with rf := false }.arith (x - y)
               (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu32ri32 prof.feat f .cmp a imm) ?_
  have himm : BitVec.ofNat 32 imm.toUInt32.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have : imm.toUInt32.toNat = imm.toBitVec.toNat := rfl
    simp [BitVec.toNat_ofNat, this, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  simp [himm, bitvec_sub_zero_bool]

/-- `TEST r64, r64`: preserves all GPRs, sets exact `ZF` (`x &&& y == 0`) for any undefined `AF`. -/
theorem step_test64rr (prof : Profile) (s : State) (a b : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (test64rr a b)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 3) s.cpu.gpr (fun f' =>
        ∃ af, f' = { s.cpu.rflags with rf := false }.arith
          (s.cpu.gpr.get a &&& s.cpu.gpr.get b) false false af)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_test64rr prof.feat f a b) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  exact ⟨_, by simp [setWidth_64_self]; rfl⟩

/-- `TEST r32, r32`: preserves all GPRs, sets exact 32-bit `ZF` for any undefined `AF`. -/
theorem step_test32rr (prof : Profile) (s : State) (a b : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (test32rr a b)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add (test32rr a b).length) s.cpu.gpr (fun f' =>
        ∃ af, f' = { s.cpu.rflags with rf := false }.arith
          ((s.cpu.gpr.get a).setWidth 32 &&& (s.cpu.gpr.get b).setWidth 32) false false af)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_test32rr prof.feat f a b) ?_
  trjitt_x86_req
  exact ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], rfl, rfl, rfl, rfl⟩, _, rfl⟩⟩

/-- `TEST r64, sign-ext imm32`. -/
theorem step_test64ri32 (prof : Profile) (s : State) (a : X64Reg) (imm : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (test64ri32 a imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 7) s.cpu.gpr (fun f' =>
        ∃ af, f' = { s.cpu.rflags with rf := false }.arith
          (s.cpu.gpr.get a &&& imm.toBitVec.signExtend 64) false false af)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_test64ri32 prof.feat f a imm) ?_
  have hsext := decode_sext32_64_toNat imm.toUInt32
  have heq : imm.toUInt32.toBitVec = imm.toBitVec := rfl
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  exact ⟨_, by simp [hsext, heq, setWidth_64_self]; rfl⟩

/-- `TEST r32, imm32`. -/
theorem step_test32ri32 (prof : Profile) (s : State) (a : X64Reg) (imm : UInt32)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (test32ri32 a imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add (test32ri32 a imm).length) s.cpu.gpr (fun f' =>
        ∃ af, f' = { s.cpu.rflags with rf := false }.arith
          ((s.cpu.gpr.get a).setWidth 32 &&& imm.toBitVec) false false af)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_test32ri32 prof.feat f a imm) ?_
  have himm : BitVec.ofNat 32 imm.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  exact ⟨_, by simp [himm]; rfl⟩

/-- `NEG r64`. -/
theorem step_neg64 (prof : Profile) (s : State) (dst : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (neg64 dst)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 3) (s.cpu.gpr.set dst (0 - s.cpu.gpr.get dst))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_neg64 prof.feat f dst) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
  simp [setWidth_64_self, bitvec_sub_zero_bool]

/-- `NEG r32` (zero-extending to 64 bits). -/
theorem step_neg32 (prof : Profile) (s : State) (dst : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (neg32 dst)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add (neg32 dst).length)
        (s.cpu.gpr.set dst ((0 - (s.cpu.gpr.get dst).setWidth 32).setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_neg32 prof.feat f dst) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
  simp [bitvec_sub_zero_bool]

/-- `IMUL r64, r64` (truncated 64-bit product; all 4 undefined flags universally quantified). -/
theorem step_imul64rr (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (imul64rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 4) (s.cpu.gpr.set dst (s.cpu.gpr.get dst * s.cpu.gpr.get src))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_imul64rr prof.feat f dst src) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  simpa [setWidth_64_self] using
    congrArg (s.cpu.gpr.set dst) (bitvec_signExtend_mul_setWidth (w := 64) (s.cpu.gpr.get dst) (s.cpu.gpr.get src))

/-- `IMUL r32, r32` (truncated 32-bit product, zero-extended to 64 bits). -/
theorem step_imul32rr (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (imul32rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add (imul32rr dst src).length)
        (s.cpu.gpr.set dst (((s.cpu.gpr.get dst).setWidth 32 * (s.cpu.gpr.get src).setWidth 32).setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_imul32rr prof.feat f dst src) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  simpa using
    congrArg (fun v => s.cpu.gpr.set dst (v.setWidth 64))
      (bitvec_signExtend_mul_setWidth (w := 32) ((s.cpu.gpr.get dst).setWidth 32) ((s.cpu.gpr.get src).setWidth 32))

/-- `MUL r64` (unsigned 128-bit product `rdx:rax := rax * src`). -/
theorem step_mul64 (prof : Profile) (s : State) (src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mul64 src)) :
    ExecSteps prof 1 s (fun s' =>
      let p : BitVec 128 := (s.cpu.gpr.get rax).setWidth 128 * (s.cpu.gpr.get src).setWidth 128
      StateAt s s' (s.cpu.rip.add 3)
        ((s.cpu.gpr.set rax (p.setWidth 64)).set rdx (p.extractLsb' 64 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mul64 prof.feat f src) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  simp [rax, rdx, setWidth_64_self]

/-- 1-operand signed `IMUL r64` (signed 128-bit product `rdx:rax := sext(rax) * sext(src)`). -/
theorem step_imul64Wide (prof : Profile) (s : State) (src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (imul64Wide src)) :
    ExecSteps prof 1 s (fun s' =>
      let p : BitVec 128 := (s.cpu.gpr.get rax).signExtend 128 * (s.cpu.gpr.get src).signExtend 128
      StateAt s s' (s.cpu.rip.add 3)
        ((s.cpu.gpr.set rax (p.setWidth 64)).set rdx (p.extractLsb' 64 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_imul64Wide prof.feat f src) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  simp [rax, rdx, setWidth_64_self]

/-- `CQO` (`48 99`): fills `rdx` with sign bit of `rax`. -/
theorem step_cqo (prof : Profile) (s : State)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip cqo) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 2)
        (s.cpu.gpr.set rdx (if (s.cpu.gpr.get rax).msb then BitVec.allOnes 64 else 0))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (decode_cqo prof.feat) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  simp only [rax, rdx, setWidth_64_self]; rfl

/-- `CDQ` (`99`): fills `edx` with sign bit of `eax`, zero-extending `rdx`. -/
theorem step_cdq (prof : Profile) (s : State)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip cdq) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 1)
        (s.cpu.gpr.set rdx
          ((if ((s.cpu.gpr.get rax).setWidth 32).msb then BitVec.allOnes 32 else 0).setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (decode_cdq prof.feat) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  simp only [rax, rdx]; rfl

/-- `#DE`-free `DIV r64`: under `rdx = 0` and `src ≠ 0`, proves hardware `#DE` NEVER fires
    and writes exact unsigned quotient to `rax` and remainder to `rdx` across all 6 undefined flags. -/
theorem step_div64 (prof : Profile) (s : State) (src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hrdx : s.cpu.gpr.get rdx = 0)
    (hsrc : s.cpu.gpr.get src ≠ 0)
    (hcode : BytesAt prof.feat s s.cpu.rip (div64 src)) :
    ExecSteps prof 1 s (fun s' =>
      let a := s.cpu.gpr.get rax
      let d := s.cpu.gpr.get src
      StateAt s s' (s.cpu.rip.add 3)
        ((s.cpu.gpr.set rax (BitVec.ofNat 64 (a.toNat / d.toNat))).set rdx
          (BitVec.ofNat 64 (a.toNat % d.toNat)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_div64 prof.feat f src) ?_
  have hny : s.cpu.gpr.get src ≠ 0 := hsrc
  have hdn : (((0 : BitVec 64) ++ s.cpu.gpr.get rax).setWidth 128).toNat = (s.cpu.gpr.get rax).toNat :=
    zero_append_toNat (s.cpu.gpr.get rax)
  have hnoOvf : ¬ (2 ^ 64 ≤ (s.cpu.gpr.get rax).toNat / (s.cpu.gpr.get src).toNat) := by
    have hle : (s.cpu.gpr.get rax).toNat / (s.cpu.gpr.get src).toNat ≤ (s.cpu.gpr.get rax).toNat :=
      Nat.div_le_self _ _
    have hlt := (s.cpu.gpr.get rax).isLt
    omega
  trjitt_x86_req
  simp only [show (⟨0, by omega⟩ : Reg) = rax from rfl,
             show (⟨2, by omega⟩ : Reg) = rdx from rfl,
             setWidth_64_self, hrdx, hny, ↓reduceIte, hdn, hnoOvf]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  simp only [show (0 : Reg) = rax from rfl, show (2 : Reg) = rdx from rfl,
             show (⟨0, by omega⟩ : Reg) = rax from rfl, show (⟨2, by omega⟩ : Reg) = rdx from rfl,
             setWidth_64_self, hrdx, hdn]

/-- `#DE`-free `DIV r32`: under `edx = 0` and `src32 ≠ 0`, proves hardware `#DE` NEVER fires
    and writes exact zero-extended 32-bit quotient to `rax` and remainder to `rdx`. -/
theorem step_div32 (prof : Profile) (s : State) (src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hrdx : (s.cpu.gpr.get rdx).setWidth 32 = 0)
    (hsrc : (s.cpu.gpr.get src).setWidth 32 ≠ 0)
    (hcode : BytesAt prof.feat s s.cpu.rip (div32 src)) :
    ExecSteps prof 1 s (fun s' =>
      let a := (s.cpu.gpr.get rax).setWidth 32
      let d := (s.cpu.gpr.get src).setWidth 32
      StateAt s s' (s.cpu.rip.add (div32 src).length)
        ((s.cpu.gpr.set rax ((BitVec.ofNat 32 (a.toNat / d.toNat)).setWidth 64)).set rdx
          ((BitVec.ofNat 32 (a.toNat % d.toNat)).setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_div32 prof.feat f src) ?_
  have hdn : (((0 : BitVec 32) ++ (s.cpu.gpr.get rax).setWidth 32).setWidth 64).toNat =
      ((s.cpu.gpr.get rax).setWidth 32).toNat :=
    zero_append_toNat ((s.cpu.gpr.get rax).setWidth 32)
  have hnoOvf : ¬ (2 ^ 32 ≤ ((s.cpu.gpr.get rax).setWidth 32).toNat / ((s.cpu.gpr.get src).setWidth 32).toNat) := by
    have hle := Nat.div_le_self ((s.cpu.gpr.get rax).setWidth 32).toNat ((s.cpu.gpr.get src).setWidth 32).toNat
    have hlt := ((s.cpu.gpr.get rax).setWidth 32).isLt
    omega
  trjitt_x86_req
  simp only [show (⟨0, by omega⟩ : Reg) = rax from rfl,
             show (⟨2, by omega⟩ : Reg) = rdx from rfl,
             hrdx, hsrc, ↓reduceIte, hdn, hnoOvf]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  simp only [show (0 : Reg) = rax from rfl, show (2 : Reg) = rdx from rfl,
             show (⟨0, by omega⟩ : Reg) = rax from rfl, show (⟨2, by omega⟩ : Reg) = rdx from rfl,
             hrdx, hdn]

/-- `#DE`-free `IDIV r64`: under `rdx = signFill(rax)`, `src ≠ 0`, and `¬(rax = INT64_MIN ∧ src = -1)`,
    proves hardware `#DE` NEVER fires and writes exact signed `Int.tdiv`/`Int.tmod` to `rax`/`rdx`. -/
theorem step_idiv64 (prof : Profile) (s : State) (src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hrdx : s.cpu.gpr.get rdx = if (s.cpu.gpr.get rax).msb then BitVec.allOnes 64 else 0)
    (hsrc : s.cpu.gpr.get src ≠ 0)
    (hnoOvf : ¬ (s.cpu.gpr.get rax = BitVec.ofNat 64 (2 ^ 63) ∧ s.cpu.gpr.get src = BitVec.allOnes 64))
    (hcode : BytesAt prof.feat s s.cpu.rip (idiv64 src)) :
    ExecSteps prof 1 s (fun s' =>
      let a := s.cpu.gpr.get rax
      let d := s.cpu.gpr.get src
      StateAt s s' (s.cpu.rip.add 3)
        ((s.cpu.gpr.set rax (BitVec.ofInt 64 (a.toInt.tdiv d.toInt))).set rdx
          (BitVec.ofInt 64 (a.toInt.tmod d.toInt)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_idiv64 prof.feat f src) ?_
  have hdn : (((if (s.cpu.gpr.get rax).msb then BitVec.allOnes 64 else 0) ++
               s.cpu.gpr.get rax).setWidth 128).toInt = (s.cpu.gpr.get rax).toInt :=
    signFill_append_toInt (by omega) (s.cpu.gpr.get rax)
  have hd0 : (s.cpu.gpr.get src).toInt ≠ 0 := by
    intro h0
    apply hsrc
    apply BitVec.eq_of_toInt_eq
    simpa using h0
  have hnoInt : ¬ ((s.cpu.gpr.get rax).toInt = -(2 ^ 63 : Int) ∧ (s.cpu.gpr.get src).toInt = -1) := by
    rintro ⟨ha, hd⟩
    exact hnoOvf ⟨(bitvec_toInt_eq_neg_pow_iff (by omega) _).mp ha,
                  (bitvec_toInt_eq_neg_one_iff (by omega) _).mp hd⟩
  have hrange := tdiv_in_signed_range (w := 64) (by omega)
    (bitvec_toInt_bounds (by omega) _).1 (bitvec_toInt_bounds (by omega) _).2
    (bitvec_toInt_bounds (by omega) _).1 (bitvec_toInt_bounds (by omega) _).2
    hd0 hnoInt
  trjitt_x86_req
  simp only [show (⟨0, by omega⟩ : Reg) = rax from rfl,
             show (⟨2, by omega⟩ : Reg) = rdx from rfl,
             setWidth_64_self, hrdx, hsrc, ↓reduceIte, hdn, hrange]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  simp only [show (0 : Reg) = rax from rfl, show (2 : Reg) = rdx from rfl,
             show (⟨0, by omega⟩ : Reg) = rax from rfl, show (⟨2, by omega⟩ : Reg) = rdx from rfl,
             setWidth_64_self, hrdx, hdn]

/-- `#DE`-free `IDIV r32`: under `edx = signFill(eax)`, `src32 ≠ 0`, and `¬(eax = INT32_MIN ∧ src32 = -1)`,
    proves hardware `#DE` NEVER fires and writes exact zero-extended 32-bit `Int.tdiv`/`Int.tmod`. -/
theorem step_idiv32 (prof : Profile) (s : State) (src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hrdx : (s.cpu.gpr.get rdx).setWidth 32 =
      if ((s.cpu.gpr.get rax).setWidth 32).msb then BitVec.allOnes 32 else 0)
    (hsrc : (s.cpu.gpr.get src).setWidth 32 ≠ 0)
    (hnoOvf : ¬ ((s.cpu.gpr.get rax).setWidth 32 = BitVec.ofNat 32 (2 ^ 31) ∧
                 (s.cpu.gpr.get src).setWidth 32 = BitVec.allOnes 32))
    (hcode : BytesAt prof.feat s s.cpu.rip (idiv32 src)) :
    ExecSteps prof 1 s (fun s' =>
      let a := (s.cpu.gpr.get rax).setWidth 32
      let d := (s.cpu.gpr.get src).setWidth 32
      StateAt s s' (s.cpu.rip.add (idiv32 src).length)
        ((s.cpu.gpr.set rax ((BitVec.ofInt 32 (a.toInt.tdiv d.toInt)).setWidth 64)).set rdx
          ((BitVec.ofInt 32 (a.toInt.tmod d.toInt)).setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_idiv32 prof.feat f src) ?_
  have hdn : (((if ((s.cpu.gpr.get rax).setWidth 32).msb then BitVec.allOnes 32 else 0) ++
               (s.cpu.gpr.get rax).setWidth 32).setWidth 64).toInt =
      ((s.cpu.gpr.get rax).setWidth 32).toInt :=
    signFill_append_toInt (by omega) ((s.cpu.gpr.get rax).setWidth 32)
  have hd0 : ((s.cpu.gpr.get src).setWidth 32).toInt ≠ 0 := by
    intro h0
    apply hsrc
    apply BitVec.eq_of_toInt_eq
    simpa using h0
  have hnoInt : ¬ (((s.cpu.gpr.get rax).setWidth 32).toInt = -(2 ^ 31 : Int) ∧
                   ((s.cpu.gpr.get src).setWidth 32).toInt = -1) := by
    rintro ⟨ha, hd⟩
    exact hnoOvf ⟨(bitvec_toInt_eq_neg_pow_iff (by omega) _).mp ha,
                  (bitvec_toInt_eq_neg_one_iff (by omega) _).mp hd⟩
  have hrange := tdiv_in_signed_range (w := 32) (by omega)
    (bitvec_toInt_bounds (by omega) _).1 (bitvec_toInt_bounds (by omega) _).2
    (bitvec_toInt_bounds (by omega) _).1 (bitvec_toInt_bounds (by omega) _).2
    hd0 hnoInt
  trjitt_x86_req
  simp only [show (⟨0, by omega⟩ : Reg) = rax from rfl,
             show (⟨2, by omega⟩ : Reg) = rdx from rfl,
             hrdx, hsrc, ↓reduceIte, hdn, hrange]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  simp only [show (0 : Reg) = rax from rfl, show (2 : Reg) = rdx from rfl,
             show (⟨0, by omega⟩ : Reg) = rax from rfl, show (⟨2, by omega⟩ : Reg) = rdx from rfl,
             hrdx, hdn]

/-- Pure shift evaluator for `X64ShiftOp` (`shl`/`shr`/`sar`). -/
def evalX64Shift {w : Nat} : X64ShiftOp → BitVec w → Nat → BitVec w
  | .shl, x, c => x <<< c
  | .shr, x, c => x >>> c
  | .sar, x, c => x.sshiftRight c

theorem evalX64Shift_zero {w : Nat} (op : X64ShiftOp) (x : BitVec w) :
    evalX64Shift op x 0 = x := by
  cases op <;> simp [evalX64Shift]

/-- `SHIFT64 r64, cl` (`SHL`/`SHR`/`SAR`, count masked mod 64, holds for ALL undefined flag choices). -/
theorem step_shift64cl (prof : Profile) (s : State) (op : X64ShiftOp) (dst : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (shift64cl op dst)) :
    ExecSteps prof 1 s (fun s' =>
      let c := ((s.cpu.gpr.get rcx).setWidth 8).toNat % 64
      StateAt s s' (s.cpu.rip.add 3)
        (s.cpu.gpr.set dst (evalX64Shift op (s.cpu.gpr.get dst) c))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_shift64cl prof.feat f op dst) ?_
  cases op <;> (
    simp only [X64ShiftOp.toMn, evalX64Shift]
    trjitt_x86_req
    by_cases hc0 : ((s.cpu.gpr.get rcx).setWidth 8).toNat % 64 = 0
    · simp only [show (⟨1, by omega⟩ : Reg) = rcx from rfl, hc0, ↓reduceIte, setWidth_64_self]
      trjitt_x86_req
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
      simp [setWidth_64_self, hc0]
    · have hlt64 : ((s.cpu.gpr.get rcx).setWidth 8).toNat % 64 < 64 := Nat.mod_lt _ (by omega)
      by_cases hc1 : ((s.cpu.gpr.get rcx).setWidth 8).toNat % 64 = 1
      · simp only [show (⟨1, by omega⟩ : Reg) = rcx from rfl, hc0, hc1, hlt64, ↓reduceIte, setWidth_64_self]
        trjitt_x86_req
        refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
        simp only [show (1 : Reg) = rcx from rfl, show (⟨1, by omega⟩ : Reg) = rcx from rfl, setWidth_64_self, hc1]
      · simp only [show (⟨1, by omega⟩ : Reg) = rcx from rfl, hc0, hc1, hlt64, ↓reduceIte, setWidth_64_self]
        trjitt_x86_req
        refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
        simp only [show (1 : Reg) = rcx from rfl, show (⟨1, by omega⟩ : Reg) = rcx from rfl, setWidth_64_self])

/-- `SHIFT32 r32, cl` (`SHL`/`SHR`/`SAR`, count masked mod 32, zero-extended to 64 bits). -/
theorem step_shift32cl (prof : Profile) (s : State) (op : X64ShiftOp) (dst : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (shift32cl op dst)) :
    ExecSteps prof 1 s (fun s' =>
      let c := ((s.cpu.gpr.get rcx).setWidth 8).toNat % 32
      StateAt s s' (s.cpu.rip.add (shift32cl op dst).length)
        (s.cpu.gpr.set dst ((evalX64Shift op ((s.cpu.gpr.get dst).setWidth 32) c).setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_shift32cl prof.feat f op dst) ?_
  cases op <;> (
    simp only [X64ShiftOp.toMn, evalX64Shift]
    trjitt_x86_req
    by_cases hc0 : ((s.cpu.gpr.get rcx).setWidth 8).toNat % 32 = 0
    · simp only [show (⟨1, by omega⟩ : Reg) = rcx from rfl, hc0, ↓reduceIte]
      trjitt_x86_req
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
      simp [hc0]
    · have hlt32 : ((s.cpu.gpr.get rcx).setWidth 8).toNat % 32 < 32 := Nat.mod_lt _ (by omega)
      by_cases hc1 : ((s.cpu.gpr.get rcx).setWidth 8).toNat % 32 = 1
      · simp only [show (⟨1, by omega⟩ : Reg) = rcx from rfl, hc0, hc1, hlt32, ↓reduceIte]
        trjitt_x86_req
        refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
        simp only [show (1 : Reg) = rcx from rfl, show (⟨1, by omega⟩ : Reg) = rcx from rfl, hc1]
      · simp only [show (⟨1, by omega⟩ : Reg) = rcx from rfl, hc0, hc1, hlt32, ↓reduceIte]
        trjitt_x86_req
        refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
        simp only [show (1 : Reg) = rcx from rfl, show (⟨1, by omega⟩ : Reg) = rcx from rfl])

/-- `SHIFT64 r64, imm8` (`SHL`/`SHR`/`SAR`, count masked mod 64). -/
theorem step_shift64imm (prof : Profile) (s : State) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (shift64imm op dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 4)
        (s.cpu.gpr.set dst (evalX64Shift op (s.cpu.gpr.get dst) (imm.toNat % 64)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_shift64imm prof.feat f op dst imm) ?_
  have himm : (BitVec.ofNat 8 imm.toNat).toNat = imm.toNat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  cases op <;> (
    simp only [X64ShiftOp.toMn, evalX64Shift]
    trjitt_x86_req
    by_cases hc0 : imm.toNat % 64 = 0
    · simp only [himm, hc0, ↓reduceIte, setWidth_64_self]
      trjitt_x86_req
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
      simp [setWidth_64_self, hc0]
    · have hlt64 : imm.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
      by_cases hc1 : imm.toNat % 64 = 1
      · simp only [himm, hc0, hc1, hlt64, ↓reduceIte, setWidth_64_self]
        trjitt_x86_req
        refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
        simp [setWidth_64_self, hc1]
      · simp only [himm, hc0, hc1, hlt64, ↓reduceIte, setWidth_64_self]
        trjitt_x86_req
        refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
        simp [setWidth_64_self])

/-- `SHIFT32 r32, imm8` (`SHL`/`SHR`/`SAR`, count masked mod 32, zero-extended to 64 bits). -/
theorem step_shift32imm (prof : Profile) (s : State) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (shift32imm op dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add (shift32imm op dst imm).length)
        (s.cpu.gpr.set dst ((evalX64Shift op ((s.cpu.gpr.get dst).setWidth 32) (imm.toNat % 32)).setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_shift32imm prof.feat f op dst imm) ?_
  have himm : (BitVec.ofNat 8 imm.toNat).toNat = imm.toNat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  cases op <;> (
    simp only [X64ShiftOp.toMn, evalX64Shift]
    trjitt_x86_req
    by_cases hc0 : imm.toNat % 32 = 0
    · simp only [himm, hc0, ↓reduceIte]
      trjitt_x86_req
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
      simp [hc0]
    · have hlt32 : imm.toNat % 32 < 32 := Nat.mod_lt _ (by omega)
      by_cases hc1 : imm.toNat % 32 = 1
      · simp only [himm, hc0, hc1, hlt32, ↓reduceIte]
        trjitt_x86_req
        refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
        simp [hc1]
      · simp only [himm, hc0, hc1, hlt32, ↓reduceIte]
        trjitt_x86_req
        refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
        simp)

/-- `ROR r16, 8` (`66 REX C1 /1 08`): byte-swaps low 16 bits while preserving upper 48 bits. -/
theorem step_ror16_8 (prof : Profile) (s : State) (dst : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (ror16imm dst 8)) :
    ExecSteps prof 1 s (fun s' =>
      let old := s.cpu.gpr.get dst
      let lo16 := (old.setWidth 16).rotateRight 8
      StateAt s s' (s.cpu.rip.add 5)
        (s.cpu.gpr.set dst ((old &&& BitVec.ofNat 64 0xFFFFFFFFFFFF0000) ||| lo16.setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_ror16imm prof.feat f dst 8) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  have hmask : ~~~(BitVec.ofNat 64 0xFFFF) = BitVec.ofNat 64 0xFFFFFFFFFFFF0000 := by decide
  simp [hmask]

/-- `BSWAP r64` (`REX.W 0F C8+rd`). -/
theorem step_bswap64 (prof : Profile) (s : State) (dst : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (bswap64 dst)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 3) (s.cpu.gpr.set dst (ZellicX86.bswap (s.cpu.gpr.get dst)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_bswap64 prof.feat f dst) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  simp [setWidth_64_self]

/-- `BSWAP r32` (`[REX] 0F C8+rd`, zero-extending to 64 bits). -/
theorem step_bswap32 (prof : Profile) (s : State) (dst : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (bswap32 dst)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add (bswap32 dst).length)
        (s.cpu.gpr.set dst ((ZellicX86.bswap ((s.cpu.gpr.get dst).setWidth 32)).setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_bswap32 prof.feat f dst) ?_
  trjitt_x86_req
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, htf, rfl, rfl, rfl, rfl⟩⟩

/-- `JMP rel8` (`EB cb`). -/
theorem step_jmpRel8 (prof : Profile) (s : State) (off : Int8)
    (htf : s.cpu.rflags.tf = false)
    (hcan : Addr.canonical prof.feat.la57 ((s.cpu.rip.add 2) + off.toBitVec.signExtend 64) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip (jmpRel8 off)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' ((s.cpu.rip.add 2) + off.toBitVec.signExtend 64) s.cpu.gpr) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_jmpRel8 prof.feat f off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 8 64 off.toUInt8.toNat) = off.toBitVec.signExtend 64 :=
    decode_sext8_64_toNat off.toBitVec
  trjitt_x86_req
  simp only [hsext, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  trjitt_x86_req
  exact ⟨_, rfl, ⟨rfl, rfl, by simp [hsext], htf, rfl, rfl, rfl, rfl⟩⟩

/-- `JMP rel32` (`E9 cd`). -/
theorem step_jmpRel32 (prof : Profile) (s : State) (off : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcan : Addr.canonical prof.feat.la57 ((s.cpu.rip.add 5) + off.toBitVec.signExtend 64) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip (jmpRel32 off)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' ((s.cpu.rip.add 5) + off.toBitVec.signExtend 64) s.cpu.gpr) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_jmpRel32 prof.feat f off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 32 64 off.toUInt32.toNat) = off.toBitVec.signExtend 64 := by
    have := decode_sext32_64_toNat off.toUInt32
    simpa using this
  trjitt_x86_req
  simp only [hsext, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  trjitt_x86_req
  exact ⟨_, rfl, ⟨rfl, rfl, by simp [hsext], htf, rfl, rfl, rfl, rfl⟩⟩

/-- `Jcc rel8` (`70+cc cb`). -/
theorem step_jccRel8 (prof : Profile) (s : State) (cc : X64Cond) (off : Int8)
    (htf : s.cpu.rflags.tf = false)
    (hcan : ({ s.cpu.rflags with rf := false }.cond cc.code = true) →
      Addr.canonical prof.feat.la57 ((s.cpu.rip.add 2) + off.toBitVec.signExtend 64) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip (jccRel8 cc off)) :
    ExecSteps prof 1 s (fun s' =>
      let taken := { s.cpu.rflags with rf := false }.cond cc.code
      StateAt s s'
        (if taken then (s.cpu.rip.add 2) + off.toBitVec.signExtend 64 else s.cpu.rip.add 2)
        s.cpu.gpr) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_jccRel8 prof.feat f cc off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 8 64 off.toUInt8.toNat) = off.toBitVec.signExtend 64 :=
    decode_sext8_64_toNat off.toBitVec
  cases hcond : { s.cpu.rflags with rf := false }.cond cc.code with
  | true =>
    have hcan' := hcan hcond
    trjitt_x86_req
    simp only [hcond, hsext, hcan', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨rfl, rfl, by simp [hsext], htf, rfl, rfl, rfl, rfl⟩⟩
  | false =>
    trjitt_x86_req
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, htf, rfl, rfl, rfl, rfl⟩⟩

/-- `Jcc rel32` (`0F 80+cc cd`). -/
theorem step_jccRel32 (prof : Profile) (s : State) (cc : X64Cond) (off : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcan : ({ s.cpu.rflags with rf := false }.cond cc.code = true) →
      Addr.canonical prof.feat.la57 ((s.cpu.rip.add 6) + off.toBitVec.signExtend 64) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip (jccRel32 cc off)) :
    ExecSteps prof 1 s (fun s' =>
      let taken := { s.cpu.rflags with rf := false }.cond cc.code
      StateAt s s'
        (if taken then (s.cpu.rip.add 6) + off.toBitVec.signExtend 64 else s.cpu.rip.add 6)
        s.cpu.gpr) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_jccRel32 prof.feat f cc off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 32 64 off.toUInt32.toNat) = off.toBitVec.signExtend 64 := by
    have := decode_sext32_64_toNat off.toUInt32
    simpa using this
  cases hcond : { s.cpu.rflags with rf := false }.cond cc.code with
  | true =>
    have hcan' := hcan hcond
    trjitt_x86_req
    simp only [hcond, hsext, hcan', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨rfl, rfl, by simp [hsext], htf, rfl, rfl, rfl, rfl⟩⟩
  | false =>
    trjitt_x86_req
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, htf, rfl, rfl, rfl, rfl⟩⟩

/-- `NOP` (`90`). -/
theorem step_nop (prof : Profile) (s : State)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip nop) :
    ExecSteps prof 1 s (fun s' => StateAt s s' (s.cpu.rip.add 1) s.cpu.gpr) := by
  refine ExecSteps.one_of_bytesAt htf hcode (decode_nop prof.feat) ?_
  trjitt_x86_req
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, htf, rfl, rfl, rfl, rfl⟩⟩

end Trjitt.Emit.X64Step
