import Trjitt.Backend.Arm64OpSimBranch
import Trjitt.Backend.Arm64SlowMem
import Trjitt.Backend.X64OpSimDivMacro

/-!
# Words, quotients and guards of ARM64 division

`UDIV`, `SDIV`, `MSUB` and `CMN` at both widths, the quotient and remainder they compute, and the
two guards in front of them: a zero divisor, and `INT_MIN / -1`.
-/

namespace Trjitt.Backend.Arm64OpSimDiv
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit
open Trjitt.Backend.BitVecBridges hiding uint64_toUInt32_toBitVec
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost
open Trjitt.Backend.X64OpSimDivMacro (divOp isZero isM1 isMin divVal DivGuest eval_div kind_div)
open Trjitt.Backend.Arm64IsaLemmas (xCu xTmp1 xTmp2 xTmp3 sbpfGpr_ne_31 sbpfGpr_ne_xTmp1
  sbpfGpr_ne_xTmp2)

/-! ## The words -/

set_option hygiene false in
/-- `stepi_arm64_ext` on a word the `stepi_arm64` extension implements. -/
macro "arm64_step " d:term : tactic => `(tactic|
  exact stepi_arm64_ext_eq_arm64 s addr _ _ he hp hf $d
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h <;> simp))

section Words
variable {rd rn rm ra : BitVec 5}

theorem word_udiv64 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeUdiv64 rd rn rm) rd (fun s => if r (.GPR rm) s = 0#64 then 0#64
      else r (.GPR rn) s / r (.GPR rm) s) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← stepi_arm64_encodeUdiv64 s addr rd rn rm hd hn hm he hp hf]
    arm64_step (decode_encodeUdiv64 rd rn rm)

theorem word_sdiv64 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeSdiv64 rd rn rm) rd (fun s => if r (.GPR rm) s = 0#64 then 0#64
      else BitVec.sdiv (r (.GPR rn) s) (r (.GPR rm) s)) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← stepi_arm64_encodeSdiv64 s addr rd rn rm hd hn hm he hp hf]
    arm64_step (decode_encodeSdiv64 rd rn rm)

theorem word_msub64 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) (ha : ra ≠ 31#5) :
    WordSpec (encodeMsub64 rd rn rm ra) rd
      (fun s => r (.GPR ra) s - r (.GPR rn) s * r (.GPR rm) s) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← stepi_arm64_encodeMsub64 s addr rd rn rm ra hd hn hm ha he hp hf]
    arm64_step (decode_encodeMsub64 rd rn rm ra)

theorem word_udiv32 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeUdiv32 rd rn rm) rd (fun s => setWidth 64
      (if setWidth 32 (r (.GPR rm) s) = 0#32 then 0#32
        else setWidth 32 (r (.GPR rn) s) / setWidth 32 (r (.GPR rm) s))) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← Arm64IsaLemmas.stepi_arm64_encodeUdiv32 s addr rd rn rm hd hn hm he hp hf]
    arm64_step (decode_encodeUdiv32 rd rn rm)

theorem word_sdiv32 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeSdiv32 rd rn rm) rd (fun s => setWidth 64
      (if setWidth 32 (r (.GPR rm) s) = 0#32 then 0#32
        else BitVec.sdiv (setWidth 32 (r (.GPR rn) s)) (setWidth 32 (r (.GPR rm) s)))) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← Arm64IsaLemmas.stepi_arm64_encodeSdiv32 s addr rd rn rm hd hn hm he hp hf]
    arm64_step (decode_encodeSdiv32 rd rn rm)

theorem word_msub32 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) (ha : ra ≠ 31#5) :
    WordSpec (encodeMsub32 rd rn rm ra) rd (fun s => setWidth 64
      (setWidth 32 (r (.GPR ra) s) - setWidth 32 (r (.GPR rn) s) * setWidth 32 (r (.GPR rm) s))) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← Arm64IsaLemmas.stepi_arm64_encodeMsub32 s addr rd rn rm ra hd hn hm ha he hp hf]
    arm64_step (decode_encodeMsub32 rd rn rm ra)

theorem word_movz32 (hd : rd ≠ 31#5) :
    WordSpec (encodeMovz32 rd 0x8000#16 1#2) rd (fun _ => 0x80000000#64) :=
  .of_pcOuter hd fun addr s he hp hf => by
    have h := Arm64IsaLemmas.stepi_encodeMovz32 s addr rd 0x8000#16 1#2 (by decide) hd he hp hf
    rw [show setWidth 64 (BitVec.partInstall ((1#2 : BitVec 2) ++ 0b0000#4).toNat 16 0x8000#16 0#32) =
      0x80000000#64 by decide] at h
    rw [← h]
    native_step (decode_encodeMovz32 rd 0x8000#16 1#2)

theorem word_movz64 (hd : rd ≠ 31#5) (imm : BitVec 16) (hw : BitVec 2) :
    WordSpec (encodeMovz64 rd imm hw) rd
      (fun _ => BitVec.partInstall (hw ++ 0b0000#4).toNat 16 imm 0#64) :=
  .of_step fun _ => stepSpec_movz64 _ _ rd imm hw hd

theorem addWithCarry_add_z_iff {n : Nat} (x y : BitVec n) :
    (AddWithCarry x y 0#1).2.z = 1#1 ↔ x + y = 0#n := by
  have hfst : (AddWithCarry x y 0#1).1 = x + y := fst_AddWithCarry_eq_add x y
  unfold AddWithCarry make_pstate at hfst ⊢
  dsimp only at hfst ⊢
  rw [hfst]
  by_cases h : x + y = BitVec.zero n
  · simp only [h, ↓reduceIte, true_iff]; rfl
  · simp only [h, ↓reduceIte]
    exact ⟨fun hc => absurd hc (by decide), fun hc => absurd hc h⟩

theorem condNe_add {n : Nat} (x y : BitVec n) (u : ArmState) :
    ConditionHolds Cond.ne (write_pstate (AddWithCarry x y 0#1).2 u) = !decide (x + y = 0#n) := by
  have h1 : extractLsb' 1 3 Cond.ne = 0b000#3 := by decide
  have h23 : lsb Cond.ne 0 = 1#1 ∧ Cond.ne ≠ 0b1111#4 := by decide
  simp only [ConditionHolds, read_flag_Z_write_pstate, h1, h23, true_and, ne_eq, not_false_eq_true,
    ↓reduceIte]
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, addWithCarry_add_z_iff]

theorem add_one_zero {n : Nat} (x : BitVec n) : (x + 1#n = 0#n) ↔ x = -1#n := by
  constructor
  · intro h
    have := congrArg (· - 1#n) h
    simpa [BitVec.add_sub_cancel] using this
  · rintro rfl
    exact BitVec.add_left_neg _

/-- `CMN Xn, #1`: `NE` afterwards says `Xn` was not `-1`. -/
theorem flag_cmn64 {rn : BitVec 5} : FlagSpec (encodeAddsImm64 31#5 rn 1#12) Cond.ne
    (fun s => !decide (r (.GPR rn) s = -1#64)) :=
  .of_pstate (fun s => (AddWithCarry (r (.GPR rn) s) 1#64 0#1).2)
    (fun addr s he hp hf => by
      rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ he hp hf
        (decode_encodeAddsImm64 31#5 rn 1#12 0#1)]
      simp [exec_inst_arm64_ext, MemAndCallSim.exec_inst_arm64_full, exec_inst_arm64, exec_inst,
        DPI.exec_add_sub_imm, read_gpr, write_gpr_zr, read_pc, hp, write_pc])
    (fun s u => by rw [condNe_add]; simp only [add_one_zero])

theorem decode_encodeAddsImm32 (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    decode_raw_inst (encodeAddsImm32 rd rn imm12 sh) =
      some (.DPI (.Add_sub_imm { sf := 0#1, op := 0#1, S := 1#1, sh, imm12, Rn := rn, Rd := rd })) := by
  unfold encodeAddsImm32; trjitt_lnsym_decode

theorem flag_cmn32 {rn : BitVec 5} : FlagSpec (encodeAddsImm32 31#5 rn 1#12) Cond.ne
    (fun s => !decide (setWidth 32 (r (.GPR rn) s) = -1#32)) :=
  .of_pstate (fun s => (AddWithCarry (setWidth 32 (r (.GPR rn) s)) 1#32 0#1).2)
    (fun addr s he hp hf => by
      rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ he hp hf
        (decode_encodeAddsImm32 31#5 rn 1#12 0#1)]
      simp [exec_inst_arm64_ext, MemAndCallSim.exec_inst_arm64_full, exec_inst_arm64, exec_inst,
        DPI.exec_add_sub_imm, read_gpr, write_gpr_zr, read_pc, hp, write_pc])
    (fun s u => by rw [condNe_add]; simp only [add_one_zero])

end Words

/-! ## Quotients and remainders -/

theorem sdiv_ofInt {n : Nat} (x y : BitVec n) :
    BitVec.sdiv x y = BitVec.ofInt n (x.toInt.tdiv y.toInt) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv, BitVec.toInt_ofInt]

theorem srem_ofInt {n : Nat} (x y : BitVec n) :
    x - BitVec.sdiv x y * y = BitVec.ofInt n (x.toInt.tmod y.toInt) := by
  have hm := Int.tmod_def x.toInt y.toInt
  rw [hm, sdiv_ofInt, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.sub_eq_add_neg, BitVec.mul_comm]

theorem urem_msub {n : Nat} (x y : BitVec n) : x - x / y * y = x % y := by
  have h : x / y * y + x % y = x := by
    apply BitVec.eq_of_toNat_eq
    have hd := Nat.div_add_mod' x.toNat y.toNat
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod,
      Nat.mod_add_mod, hd, Nat.mod_eq_of_lt x.isLt]
  conv => lhs; lhs; rw [← h]
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- The divide word: `rd := rn / rm`, signed or not, at either width. -/
def divWord (w32 sg : Bool) (rd rn rm : BitVec 5) : BitVec 32 :=
  if w32 then (if sg then encodeSdiv32 rd rn rm else encodeUdiv32 rd rn rm)
  else (if sg then encodeSdiv64 rd rn rm else encodeUdiv64 rd rn rm)

/-- The multiply-subtract word: `rd := ra - rn * rm`. -/
def msubWord (w32 : Bool) (rd rn rm ra : BitVec 5) : BitVec 32 :=
  if w32 then encodeMsub32 rd rn rm ra else encodeMsub64 rd rn rm ra

/-- The words after the guards: the quotient into `rd`, or the quotient into scratch and the
    remainder into `rd`. -/
def divTail (w32 sg q : Bool) (b : CodeBuf) (rd rs : BitVec 5) : CodeBuf :=
  if q then b.emitArm64Word (divWord w32 sg rd rd rs)
  else (b.emitArm64Word (divWord w32 sg xTmp2 rd rs)).emitArm64Word (msubWord w32 rd xTmp2 rs rd)

/-- Host register `x` holds the divisor `y`, as far as the instruction reads it. -/
def Reads (w32 : Bool) (x : BitVec 64) (y : UInt64) : Prop :=
  if w32 then setWidth 32 x = y.toUInt32.toBitVec else x = y.toBitVec

theorem isZero_reads {w32 : Bool} {x : BitVec 64} {y : UInt64} (h : Reads w32 x y) :
    zeroHolds w32 false x = isZero w32 y := by
  cases w32 <;> simp only [Reads, Bool.false_eq_true, ↓reduceIte] at h <;>
    simp only [zeroHolds, isZero, Bool.false_eq_true, ↓reduceIte, h]
  · exact (beq_zero64 y).symm
  · exact (beq_zero32 y.toUInt32).symm

section Runs
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {tgt : UInt32} {i j : Nat}
  {s : ArmState} {dst : Reg}

local notation "img" => applyArm64Fixups cb offs

theorem divTail_host (w32 sg q : Bool) {rs : BitVec 5} {x y : UInt64} (hd : dst.toNat < 10)
    (hr31 : rs ≠ 31#5) (hr2 : rs ≠ xTmp2)
    (hx : r (.GPR (gprOf dst)) s = x.toBitVec) (hy : Reads w32 (r (.GPR rs) s) y)
    (hz : isZero w32 y = false) (h : Here base img b i s)
    (ext : CodeBufExtends (divTail w32 sg q b (gprOf dst) rs) cb) :
    AluHost base img dst s (divTail w32 sg q b (gprOf dst) rs) (i + if q then 1 else 2)
      (divVal w32 sg q x y) := by
  have h1 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  have ht : xTmp2 ≠ 31#5 := by decide
  have hd2 : gprOf dst ≠ xTmp2 := sbpfGpr_ne_xTmp2 (by omega)
  -- the quotient word and the remainder word, on values
  have quo : ∀ rd : BitVec 5, rd ≠ 31#5 → ∃ f, WordSpec (divWord w32 sg rd (gprOf dst) rs) rd f ∧
      f s = (divVal w32 sg true x y).toBitVec := by
    intro rd hrd
    cases w32 <;> cases sg <;> simp only [divWord, Reads, isZero, Bool.false_eq_true, ↓reduceIte] at hy hz ⊢
    · refine ⟨_, word_udiv64 hrd h1 hr31, ?_⟩
      have : y.toBitVec ≠ 0#64 := by simpa [beq_zero64] using hz
      simp only [hx, hy, this, ↓reduceIte]; rfl
    · refine ⟨_, word_sdiv64 hrd h1 hr31, ?_⟩
      have : y.toBitVec ≠ 0#64 := by simpa [beq_zero64] using hz
      simp only [hx, hy, this, ↓reduceIte]; exact sdiv_ofInt _ _
    · refine ⟨_, word_udiv32 hrd h1 hr31, ?_⟩
      have : y.toUInt32.toBitVec ≠ 0#32 := by simpa [beq_zero32] using hz
      simp only [hx, hy, this, ↓reduceIte, ← uint64_toUInt32_toBitVec]
      simp only [divVal, ↓reduceIte, Bool.false_eq_true]
      rw [uint32_toUInt64_toBitVec, UInt32.toBitVec_div]
    · refine ⟨_, word_sdiv32 hrd h1 hr31, ?_⟩
      have : y.toUInt32.toBitVec ≠ 0#32 := by simpa [beq_zero32] using hz
      simp only [hx, hy, this, ↓reduceIte, ← uint64_toUInt32_toBitVec]
      simp only [divVal, ↓reduceIte]
      rw [uint32_toUInt64_toBitVec, sdiv_ofInt]; rfl
  cases q
  · simp only [divTail, Bool.false_eq_true, ↓reduceIte] at ext ⊢
    obtain ⟨f, spec, hf⟩ := quo xTmp2 ht
    obtain ⟨t, hr, hv⟩ := run_word spec h ((CodeBufExtends.emitArm64Word _ _).trans ext)
    have ex : r (.GPR (gprOf dst)) t = x.toBitVec := (hr.frame.gpr _ (spares_regBit hd2.symm)).trans hx
    have ey : r (.GPR rs) t = r (.GPR rs) s := hr.frame.gpr _ (spares_regBit hr2.symm)
    have rem : ∃ g, WordSpec (msubWord w32 (gprOf dst) xTmp2 rs (gprOf dst)) (gprOf dst) g ∧
        g t = (divVal w32 sg false x y).toBitVec := by
      cases w32
      · refine ⟨_, word_msub64 h1 ht hr31 h1, ?_⟩
        simp only [Reads, Bool.false_eq_true, ↓reduceIte] at hy
        simp only [ex, ey, hv, hf, hy]
        cases sg
        · exact urem_msub _ _
        · exact (congrArg (x.toBitVec - · * y.toBitVec) (sdiv_ofInt x.toBitVec y.toBitVec).symm).trans (srem_ofInt _ _)
      · refine ⟨_, word_msub32 h1 ht hr31 h1, ?_⟩
        simp only [Reads, ↓reduceIte] at hy
        simp only [ex, ey, hv, hf, hy, ← uint64_toUInt32_toBitVec]
        cases sg <;> simp only [divVal, ↓reduceIte, Bool.false_eq_true] <;>
          rw [uint32_toUInt64_toBitVec, toUInt32_toUInt64]
        · rw [UInt32.toBitVec_div, UInt32.toBitVec_mod, urem_msub]
        · refine congrArg _ ?_
          exact (congrArg (x.toUInt32.toBitVec - · * y.toUInt32.toBitVec)
            (sdiv_ofInt x.toUInt32.toBitVec y.toUInt32.toBitVec).symm).trans (srem_ofInt _ _)
    obtain ⟨g, spec', hg⟩ := rem
    obtain ⟨u, hr', hv'⟩ := run_word spec' hr.here ext
    exact ⟨_, u, hr.trans hr', (keeps_tmp2 _).or (keeps_dst (by omega) (by omega)), hv'.trans hg⟩
  · simp only [divTail, ↓reduceIte] at ext ⊢
    obtain ⟨f, spec, hf⟩ := quo _ h1
    exact alu_word hd spec h ext hf

/-! ## The guards -/

/-- A run that ends at the end of the emitted code `b'` can be continued there. -/
theorem fall {im : ByteArray} {m : UInt32} {b' : CodeBuf} (hj : Jumps base im m s j) (hw : CodeBufFixupsWf b')
    (hs : b'.bytes.size = 4 * j) : ∃ t, HostRun base im m s b' j t := by
  obtain ⟨k, t, hr, hf, ha⟩ := hj
  exact ⟨t, ⟨k, hr⟩, hf, hf.err, hw, hs, ha⟩

/-- The host leaves the slot for word `q`, with every guest register and the meter in place. -/
def Leaves (base : BitVec 64) (im : ByteArray) (s : ArmState) (q : Nat) : Prop :=
  ∃ m, Keeps m (fun _ => True) ∧ Jumps base im m s q

/-- The host is at the end of `b'`, with every guest register and the meter in place. -/
def Passes (base : BitVec 64) (im : ByteArray) (s : ArmState) (b' : CodeBuf) (q : Nat) : Prop :=
  ∃ m t, Keeps m (fun _ => True) ∧ HostRun base im m s b' q t

theorem leaves_after {m : UInt32} {t : ArmState} {b' : CodeBuf} {p q : Nat}
    (h : HostRun base img m s b' p t) (hk : Keeps m (fun _ => True)) (hl : Leaves base img t q) :
    Leaves base img s q := by
  obtain ⟨m', hk', hj⟩ := hl
  exact ⟨_, hk.or hk', HostRun.jumps h hj⟩

theorem passes_after {im : ByteArray} {m : UInt32} {t : ArmState} {b' b'' : CodeBuf} {p q : Nat}
    (h : HostRun base im m s b' p t) (hk : Keeps m (fun _ => True)) (hl : Passes base im t b'' q) :
    Passes base im s b'' q := by
  obtain ⟨m', u, hk', hj⟩ := hl
  exact ⟨_, u, hk.or hk', h.trans hj⟩

theorem AluHost.prepend {im : ByteArray} {m : UInt32} {t : ArmState} {b₁ b₂ : CodeBuf} {p q : Nat}
    {v : UInt64} (h : HostRun base im m s b₁ p t) (hk : Keeps m (fun _ => True))
    (ha : AluHost base im dst t b₂ q v) : AluHost base im dst s b₂ q v := by
  obtain ⟨m', u, hr, hk', hv⟩ := ha
  exact ⟨_, u, h.trans hr, (hk.mono fun _ _ => trivial).or hk', hv⟩

theorem keeps_gpr {m : UInt32} {t : ArmState} {b' : CodeBuf} {im : ByteArray} {q : Nat} {reg : Reg}
    (h : HostRun base im m s b' q t) (hk : Keeps m (fun _ => True)) (hr : reg.toNat < 11) :
    r (.GPR (gprOf reg)) t = r (.GPR (gprOf reg)) s :=
  h.frame.gpr _ (hk.2.1 reg.toNat hr trivial)

/-- A conditional branch over the next `n - 1` words. -/
theorem run_skip {cc : BitVec 4} (n : Nat) (hn : n < 2 ^ 18) (h : Here base img b i s)
    (ext : CodeBufExtends (b.emitArm64Word (encodeBcond cc (BitVec.ofNat 19 n))) cb) :
    (ConditionHolds cc s = true → Jumps base img 0 s (i + n)) ∧
    (ConditionHolds cc s = false →
      ∃ t, HostRun base img 0 s (b.emitArm64Word (encodeBcond cc (BitVec.ofNat 19 n))) (i + 1) t) := by
  obtain ⟨hf, hp⟩ := (stepSpec_bcond defaultZoneMap (wordAddr base i) cc (BitVec.ofNat 19 n)).sound s h.err
    ⟨h.at'.2, fetch_emitted_word h.wf h.pos ext h.at'.1⟩
  have hrun := stepN_arm64HostMachine_of_runSteps 1 s
  constructor <;> intro hc <;> rw [hc] at hp
  · exact ⟨1, _, hrun, hf, loadedArm64_of_program_eq h.at'.1 hf.prog,
      hp.trans (Arm64SlowMem.branch19 base i n hn)⟩
  · exact ⟨_, ⟨1, hrun⟩, hf, hf.err, h.wf.emitArm64Word _, by rw [emitArm64Word_size, h.pos]; omega,
      loadedArm64_of_program_eq h.at'.1 hf.prog, hp.trans (wordAddr_succ _ _)⟩

/-- `CBZ Xt` to a near stub: the zero case leaves, the other passes. -/
theorem run_cbz {rt : BitVec 5} (hr : rt ≠ 31#5) (h : Here base img b i s)
    (ext : CodeBufExtends (emitCbzToTarget b rt tgt true) cb) (L : Link cb offs tgt i 1 j 18) :
    (r (.GPR rt) s = 0#64 → Leaves base img s j) ∧
    (r (.GPR rt) s ≠ 0#64 → Passes base img s (emitCbzToTarget b rt tgt true) (i + 1)) := by
  have he : emitZeroBranch b false false rt tgt true = emitCbzToTarget b rt tgt true := by
    simp only [emitZeroBranch, Bool.false_eq_true, ↓reduceIte]
  have hj := run_zero hr false false true h (he ▸ ext) (by simpa only [measureBcondWords, condBits, ↓reduceIte] using L)
  have hle := ext.bytesPrefix.1
  have hs : (emitCbzToTarget b rt tgt true).bytes.size = 4 * (i + 1) := by
    simp [measureBcondWords, h.pos]; omega
  constructor <;> intro hz
  · simp only [zeroHolds, hz, Bool.false_eq_true, ↓reduceIte, decide_true] at hj
    exact ⟨0, keeps_zero _, hj⟩
  · simp only [zeroHolds, hz, Bool.false_eq_true, ↓reduceIte, decide_false] at hj
    obtain ⟨t, ht⟩ := fall hj (h.wf.emitFixupWord _ _ _
      (Nat.lt_of_le_of_lt (by rw [hs] at hle; rw [h.pos]; omega) L.small)) hs
    exact ⟨0, t, keeps_zero _, ht⟩

/-- `CBZ Wt` to a near stub: a zero low half leaves, any other passes. -/
theorem run_cbz32 {rt : BitVec 5} (hr : rt ≠ 31#5) (h : Here base img b i s)
    (ext : CodeBufExtends (emitCbz32ToTarget b rt tgt) cb) (L : Link cb offs tgt i 1 j 18) :
    (setWidth 32 (r (.GPR rt) s) = 0#32 → Leaves base img s j) ∧
    (setWidth 32 (r (.GPR rt) s) ≠ 0#32 → Passes base img s (emitCbz32ToTarget b rt tgt) (i + 1)) := by
  have he : emitZeroBranch b true false rt tgt true = emitCbz32ToTarget b rt tgt := rfl
  have hj := run_zero hr true false true h (he ▸ ext) (by simpa only [measureBcondWords, condBits, ↓reduceIte] using L)
  have hle := ext.bytesPrefix.1
  have hs : (emitCbz32ToTarget b rt tgt).bytes.size = 4 * (i + 1) := by
    rw [emitCbz32ToTarget_size, h.pos]; omega
  constructor <;> intro hz
  · simp only [zeroHolds, hz, Bool.false_eq_true, ↓reduceIte, decide_true] at hj
    exact ⟨0, keeps_zero _, hj⟩
  · simp only [zeroHolds, hz, Bool.false_eq_true, ↓reduceIte, decide_false] at hj
    obtain ⟨t, ht⟩ := fall hj (h.wf.emitFixupWord _ _ _
      (Nat.lt_of_le_of_lt (by rw [hs] at hle; rw [h.pos]; omega) L.small)) hs
    exact ⟨0, t, keeps_zero _, ht⟩

/-- `B.cond` to a near stub, on flags already computed. -/
theorem run_bstub {cc : BitVec 4} (hc : RealCond cc) (h : Here base img b i s)
    (ext : CodeBufExtends (emitBcondToTarget b cc tgt true) cb) (L : Link cb offs tgt i 1 j 18) :
    (ConditionHolds cc s = true → Leaves base img s j) ∧
    (ConditionHolds cc s = false → Passes base img s (emitBcondToTarget b cc tgt true) (i + 1)) := by
  have hj := run_bcond true hc.1 hc.2 h ext L
  have hle := ext.bytesPrefix.1
  have hs : (emitBcondToTarget b cc tgt true).bytes.size = 4 * (i + 1) := by
    simp [measureBcondWords, h.pos]; omega
  constructor <;> intro hz <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at hj
  · exact ⟨0, keeps_zero _, hj⟩
  · obtain ⟨t, ht⟩ := fall hj (h.wf.emitFixupWord _ _ _
      (Nat.lt_of_le_of_lt (by rw [hs] at hle; rw [h.pos]; omega) L.small)) hs
    exact ⟨0, t, keeps_zero _, ht⟩

/-- `MOVZ; CMP; B.EQ`: leave when the dividend is the least signed value. -/
def minGuard (w32 : Bool) (b : CodeBuf) (rd : BitVec 5) (dov : UInt32) : CodeBuf :=
  emitBcondToTarget
    ((b.emitArm64Word (if w32 then encodeMovz32 xTmp1 0x8000#16 1#2 else encodeMovz64 xTmp1 0x8000#16 3#2)).emitArm64Word
      (if w32 then encodeCmpReg32 rd xTmp1 else encodeCmpReg64 rd xTmp1)) Cond.eq dov true

theorem minGuard_host (w32 : Bool) {x : UInt64} (hd : dst.toNat < 10)
    (hx : r (.GPR (gprOf dst)) s = x.toBitVec) (h : Here base img b i s)
    (ext : CodeBufExtends (minGuard w32 b (gprOf dst) tgt) cb) (L : Link cb offs tgt i 3 j 18) :
    (isMin w32 x = true → Leaves base img s j) ∧
    (isMin w32 x = false → Passes base img s (minGuard w32 b (gprOf dst) tgt) (i + 3)) := by
  have h1 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  have ht1 : xTmp1 ≠ 31#5 := by decide
  unfold minGuard at ext ⊢
  have e2 := (ext_bcond _ Cond.eq tgt true (Nat.lt_of_le_of_lt ext.bytesPrefix.1 L.small)).trans ext
  have mv : ∃ t, HostRun base img (regBit xTmp1.toNat) s (b.emitArm64Word
      (if w32 then encodeMovz32 xTmp1 0x8000#16 1#2 else encodeMovz64 xTmp1 0x8000#16 3#2)) (i + 1) t ∧
      r (.GPR xTmp1) t = if w32 then 0x80000000#64 else 0x8000000000000000#64 := by
    cases w32
    · obtain ⟨t, hr, hv⟩ := run_word (word_movz64 ht1 0x8000#16 3#2) h ((CodeBufExtends.emitArm64Word _ _).trans e2)
      exact ⟨t, hr, hv.trans (by decide)⟩
    · exact run_word (word_movz32 ht1) h ((CodeBufExtends.emitArm64Word _ _).trans e2)
  obtain ⟨t, hr, hv⟩ := mv
  have ex : r (.GPR (gprOf dst)) t = x.toBitVec := (keeps_gpr hr (keeps_tmp1 _) (by omega)).trans hx
  have cm : ∃ u, HostRun base img flagsBit t ((b.emitArm64Word
      (if w32 then encodeMovz32 xTmp1 0x8000#16 1#2 else encodeMovz64 xTmp1 0x8000#16 3#2)).emitArm64Word
      (if w32 then encodeCmpReg32 (gprOf dst) xTmp1 else encodeCmpReg64 (gprOf dst) xTmp1)) (i + 1 + 1) u ∧ ConditionHolds Cond.eq u = isMin w32 x := by
    cases w32
    · obtain ⟨u, hr', hc⟩ := run_flag (flag_cmp64 h1 ht1 (cond := .eq) (by decide)) hr.here e2
      refine ⟨u, hr', hc.trans ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hv
      simp only [ex, hv]; rfl
    · obtain ⟨u, hr', hc⟩ := run_flag (flag_cmp32 h1 ht1 (cond := .eq) (by decide)) hr.here e2
      refine ⟨u, hr', hc.trans ?_⟩
      simp only [↓reduceIte] at hv
      simp only [ex, hv]; rfl
  obtain ⟨u, hr', hc⟩ := cm
  have hh := hr.trans hr'
  have hk := (keeps_tmp1 (fun _ => True)).or (keeps_flags (fun _ => True))
  obtain ⟨g1, g2⟩ := run_bstub real_eq hh.here ext (L.sub (by omega) (by omega))
  rw [hc] at g1 g2
  exact ⟨fun hm => leaves_after hh hk (g1 hm), fun hm => passes_after hh hk (g2 hm)⟩

/-- `CMN; B.NE` in front of `minGuard`: leave when dividing the least signed value by `-1`. -/
def ovfGuard (w32 : Bool) (b : CodeBuf) (rd rs : BitVec 5) (dov : UInt32) : CodeBuf :=
  minGuard w32 ((b.emitArm64Word (if w32 then encodeAddsImm32 31#5 rs 1#12 else encodeAddsImm64 31#5 rs 1#12)).emitArm64Word
    (encodeBcond Cond.ne 4#19)) rd dov

theorem minGuard_ext (w32 : Bool) (b : CodeBuf) (rd : BitVec 5) (dov : UInt32)
    (hfit : (minGuard w32 b rd dov).bytes.size < 2 ^ 32) : CodeBufExtends b (minGuard w32 b rd dov) :=
  ((CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _)).trans (ext_bcond _ _ _ _ hfit)

theorem minGuard_size (w32 : Bool) (b : CodeBuf) (rd : BitVec 5) (dov : UInt32) :
    (minGuard w32 b rd dov).bytes.size = b.bytes.size + 12 := by
  simp [minGuard, measureBcondWords]

theorem ovfGuard_host (w32 : Bool) {src : Reg} {x y : UInt64} (hd : dst.toNat < 10)
    (hx : r (.GPR (gprOf dst)) s = x.toBitVec) (hy : r (.GPR (gprOf src)) s = y.toBitVec)
    (h : Here base img b i s)
    (ext : CodeBufExtends (ovfGuard w32 b (gprOf dst) (gprOf src) tgt) cb) (L : Link cb offs tgt i 5 j 18) :
    ((isMin w32 x && isM1 w32 y) = true → Leaves base img s j) ∧
    ((isMin w32 x && isM1 w32 y) = false → Passes base img s (ovfGuard w32 b (gprOf dst) (gprOf src) tgt) (i + 5)) := by
  unfold ovfGuard at ext ⊢
  have e2 := (minGuard_ext _ _ _ _ (Nat.lt_of_le_of_lt ext.bytesPrefix.1 L.small)).trans ext
  have cm : ∃ u, HostRun base img flagsBit s (b.emitArm64Word
      (if w32 then encodeAddsImm32 31#5 (gprOf src) 1#12 else encodeAddsImm64 31#5 (gprOf src) 1#12)) (i + 1) u ∧
      ConditionHolds Cond.ne u = !isM1 w32 y := by
    cases w32
    · obtain ⟨u, hr, hc⟩ := run_flag flag_cmn64 h ((CodeBufExtends.emitArm64Word _ _).trans e2)
      refine ⟨u, hr, hc.trans ?_⟩
      rw [hy]
      have : decide (y.toBitVec = -1#64) = isM1 false y := by
        simp only [isM1, Bool.false_eq_true, ↓reduceIte]
        exact (X64OpSimDivMacro.u64_beq_bv y 0xFFFFFFFFFFFFFFFF ▸ rfl)
      rw [this]
    · obtain ⟨u, hr, hc⟩ := run_flag flag_cmn32 h ((CodeBufExtends.emitArm64Word _ _).trans e2)
      refine ⟨u, hr, hc.trans ?_⟩
      rw [hy, ← uint64_toUInt32_toBitVec]
      have : decide (y.toUInt32.toBitVec = -1#32) = isM1 true y := by
        simp only [isM1, ↓reduceIte]
        exact (X64OpSimDivMacro.u32_beq_bv y.toUInt32 0xFFFFFFFF ▸ rfl)
      rw [this]
  obtain ⟨u, hr, hc⟩ := cm
  have hk := keeps_flags (fun _ => True)
  obtain ⟨g1, g2⟩ := run_skip 4 (by decide) hr.here e2
  rw [hc] at g1 g2
  cases h1 : isM1 w32 y
  · rw [Bool.and_false]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hj := g1 (by rw [h1]; rfl)
    have hle := ext.bytesPrefix.1
    obtain ⟨t, ht⟩ := fall hj ((h.wf.emitArm64Word _ |>.emitArm64Word _ |>.emitArm64Word _ |>.emitArm64Word _).emitFixupWord
      _ _ _ (Nat.lt_of_le_of_lt (by rw [minGuard_size] at hle; simp at hle ⊢; omega) L.small))
      (by rw [show (i + 1 + 4) = i + 5 by omega]; have := minGuard_size w32 ((b.emitArm64Word
            (if w32 then encodeAddsImm32 31#5 (gprOf src) 1#12 else encodeAddsImm64 31#5 (gprOf src) 1#12)).emitArm64Word
            (encodeBcond Cond.ne 4#19)) (gprOf dst) tgt
          simp [h.pos] at this; exact this.trans (by omega))
    exact ⟨_, t, hk.or (keeps_zero _), hr.trans ht⟩
  · rw [Bool.and_true]
    obtain ⟨v, hv⟩ := g2 (by rw [h1]; rfl)
    have hh := hr.trans hv
    have hk2 := hk.or (keeps_zero (fun _ => True))
    obtain ⟨f1, f2⟩ := minGuard_host w32 hd ((keeps_gpr hh hk2 (by omega)).trans hx) hh.here ext
      (L.sub (by omega) (by omega))
    exact ⟨fun hm => leaves_after hh hk2 (f1 hm), fun hm => passes_after hh hk2 (f2 hm)⟩

end Runs

#trjitt_verify_axioms divTail_host
#trjitt_verify_axioms run_cbz
#trjitt_verify_axioms run_cbz32
#trjitt_verify_axioms minGuard_host
#trjitt_verify_axioms ovfGuard_host

end Trjitt.Backend.Arm64OpSimDiv
