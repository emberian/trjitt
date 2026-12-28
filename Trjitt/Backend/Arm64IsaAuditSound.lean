import Trjitt.Backend.Arm64HostOracle

/-!
# ARM64 extension boundary

The masks follow Arm DDI 0602 (June 2025). TBZ and TBNZ are separate rows.
Register 31 denotes XZR on indirect branches. A branch to zero succeeds as a
branch even when the subsequent instruction fetch will fail.
-/

set_option autoImplicit false

namespace Trjitt.Backend.Arm64IsaAuditSound
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec Trjitt.Sbpf Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64ExtStepper
open Trjitt.Tactics Trjitt.Tactics.LnsymSim

/-- Mask and fixed bits, in the order used by the QEMU probe.
    The LDUR/STUR rows include byte, halfword, word and doubleword transfers. -/
def patterns : List (BitVec 32 × BitVec 32) :=
  [(0x7fe0fc00, 0x1ac00800), -- UDIV
   (0x7fe0fc00, 0x1ac00c00), -- SDIV
   (0x7fe08000, 0x1b008000), -- MSUB
   (0xffe0fc00, 0x9bc07c00), -- UMULH
   (0xffe0fc00, 0x9b407c00), -- SMULH
   (0x7fe00c00, 0x1a800400), -- CSINC
   (0xffc00000, 0x79400000), -- LDRH
   (0xffc00000, 0x79000000), -- STRH
   (0x3fe00c00, 0x38400000), -- LDUR
   (0x3fe00c00, 0x38000000), -- STUR
   (0xffe0fc1f, 0xeb20401f), -- CMP Xn|SP, Wm, UXTW
   (0xfff80000, 0x36000000), -- TBZ #0
   (0xfff80000, 0x37000000), -- TBNZ #0
   (0xfffffc1f, 0xd63f0000), -- BLR
   (0xfffffc1f, 0xd61f0000)] -- BR

def accepts (p : BitVec 32 × BitVec 32) (i : BitVec 32) : Prop := i &&& p.1 = p.2

/-- Two distinct rows disagree on at least one bit fixed by both. -/
theorem masks_disjoint : patterns.Pairwise (fun a b => ∀ i, accepts a i → ¬ accepts b i) := by
  have d : patterns.Pairwise (fun a b => a.2 &&& b.1 ≠ b.2 &&& a.1) := by decide
  refine d.imp ?_
  intro a b h i ha hb
  apply h
  unfold accepts at ha hb
  rw [← ha, ← hb, BitVec.and_assoc, BitVec.and_assoc, BitVec.and_comm a.1 b.1]

/-- Executable form of the oracle's relational register branch. -/
def branch? (s : ArmState) : Option ArmState := do
  if r .ERR s ≠ .None then return ← none
  let i ← fetch_inst (r .PC s) s
  let n := extractLsb' 5 5 i
  let target := read_gpr_zr 64 n s
  if i = encodeBlr n then
    return w .PC target (w (.GPR 30#5) (r .PC s + 4#64) s)
  if i = encodeBr n then return w .PC target s
  none

theorem branch_iff (s t : ArmState) : branch? s = some t ↔ RegBranch s t := by
  have link : ∀ n, extractLsb' 5 5 (encodeBlr n) = n := by decide
  have jump : ∀ n, extractLsb' 5 5 (encodeBr n) = n := by decide
  have ne : ∀ n, encodeBr n ≠ encodeBlr n := by decide
  constructor
  · intro h
    by_cases he : r .ERR s = .None
    · cases hf : fetch_inst (r .PC s) s with
      | none => simp [branch?, he, hf] at h
      | some i =>
        refine ⟨he, extractLsb' 5 5 i, ?_⟩
        simp [branch?, he, hf] at h
        split at h
        · rename_i e
          exact .inl ⟨by rw [hf, ← e], Option.some.inj h.symm⟩
        · split at h
          · rename_i e
            exact .inr ⟨by rw [hf, ← e], Option.some.inj h.symm⟩
          · cases h
    · simp [branch?, he] at h
  · rintro ⟨he, n, ⟨hf, rfl⟩ | ⟨hf, rfl⟩⟩ <;> simp [branch?, he, hf, link, jump, ne]

theorem zr_branches {s : ArmState} (he : r .ERR s = .None) :
    (fetch_inst (r .PC s) s = some (encodeBr 31#5) → RegBranch s (w .PC 0#64 s)) ∧
    (fetch_inst (r .PC s) s = some (encodeBlr 31#5) →
      RegBranch s (w .PC 0#64 (w (.GPR 30#5) (r .PC s + 4#64) s))) :=
  ⟨fun hf => ⟨he, 31#5, .inr ⟨hf, rfl⟩⟩, fun hf => ⟨he, 31#5, .inl ⟨hf, rfl⟩⟩⟩

theorem blr_lr {s : ArmState} (he : r .ERR s = .None)
    (hf : fetch_inst (r .PC s) s = some (encodeBlr 30#5)) :
    RegBranch s (w .PC (r (.GPR 30#5) s) (w (.GPR 30#5) (r .PC s + 4#64) s)) :=
  ⟨he, 30#5, .inl ⟨hf, rfl⟩⟩

/-- The zero status denotes a continuing callback. A halting callback
    must supply a nonzero word, even for the special syscallAbort case. -/
theorem status_ne_ok {ec : BitVec 32} {c : ExitCode} (nonzero : ec ≠ 0)
    (status : c ≠ .syscallAbort → ec = c.toUInt32.toBitVec) : c ≠ .ok := by
  rintro rfl
  exact nonzero (status (by decide))

/-- This only rules out .halt .ok for a represented callback. No global
    condition on a handler's behavior at unreachable inputs is needed. -/
theorem syscall_halt_ne_ok {v : Version} {env : HostEnv} {sys : SyscallHandler}
    {L : X64HostOracle.HostLayout} {vm vm' : VmState} {hash : UInt32} {t : ArmState} {c : ExitCode}
    (h : SyscallResult v env sys L vm hash t) (e : sys hash vm = .halt c vm') : c ≠ .ok := by
  unfold SyscallResult at h
  rw [e] at h
  exact status_ne_ok h.1 h.2.1

#trjitt_verify_axioms masks_disjoint
#trjitt_verify_axioms branch_iff
#trjitt_verify_axioms zr_branches
#trjitt_verify_axioms blr_lr
#trjitt_verify_axioms status_ne_ok
#trjitt_verify_axioms syscall_halt_ne_ok

/-- Stronger than preserving successful instructions. The extension can
    change a decoded result only when LNSym explicitly says Unimplemented. -/
theorem exec_preserved (ai : ArmInst) (s : ArmState) :
    exec_inst_arm64_ext ai s = exec_inst ai s ∨
    ∃ msg, r .ERR (exec_inst ai s) = .Unimplemented msg := by
  cases ai with
  | DPR d =>
    cases d with
    | Conditional_select i =>
      by_cases h : i.op = 0#1 ∧ i.S = 0#1 ∧ i.op2 = 1#2
      · right
        simp [exec_inst, DPR.exec_conditional_select, h.1, h.2.1, h.2.2, write_err, r_of_w_same]
      · left
        simp only [exec_inst_arm64_ext, h, ↓reduceIte]
        rfl
    | Data_processing_two_source i =>
      by_cases u : i.S = 0#1 ∧ i.opcode = 2#6
      · right
        simp [exec_inst, DPR.exec_data_processing_two_source, u.1, u.2, write_err, r_of_w_same]
      by_cases d : i.S = 0#1 ∧ i.opcode = 3#6
      · right
        simp [exec_inst, DPR.exec_data_processing_two_source, d.1, d.2, write_err, r_of_w_same]
      · left
        simp only [exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, u, d, ↓reduceIte]
    | Data_processing_three_source i =>
      have sf : i.sf = 0#1 ∨ i.sf = 1#1 := (show ∀ b : BitVec 1, b = 0#1 ∨ b = 1#1 by decide) _
      by_cases m : i.op54 = 0#2 ∧ i.op31 = 0#3 ∧ i.o0 = 1#1
      · right
        rcases sf with h | h <;>
          simp [exec_inst, DPR.exec_data_processing_three_source, h, m.1, m.2.1, m.2.2, write_err, r_of_w_same]
      by_cases u : i.sf = 1#1 ∧ i.op54 = 0#2 ∧ i.op31 = 6#3 ∧ i.o0 = 0#1 ∧ i.Ra = 31#5
      · right
        simp [exec_inst, DPR.exec_data_processing_three_source, u.1, u.2.1, u.2.2.1, u.2.2.2.1,
          write_err, r_of_w_same]
      by_cases d : i.sf = 1#1 ∧ i.op54 = 0#2 ∧ i.op31 = 2#3 ∧ i.o0 = 0#1 ∧ i.Ra = 31#5
      · right
        simp [exec_inst, DPR.exec_data_processing_three_source, d.1, d.2.1, d.2.2.1, d.2.2.2.1,
          write_err, r_of_w_same]
      · left
        simp only [exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, d, u, m, ↓reduceIte]
    | _ => exact .inl rfl
  | LDST d =>
    cases d with
    | Reg_unsigned_imm i =>
      by_cases h : i.size = 1#2 ∧ i.V = 0#1 ∧ (i.opc = 0#2 ∨ i.opc = 1#2)
      · right
        rcases h with ⟨hs, hv, ho | ho⟩ <;>
          simp [exec_inst, LDST.exec_reg_imm_unsigned_offset, LDST.exec_reg_imm_common,
            LDST.supported_reg_imm, hs, hv, ho, write_err, r_of_w_same]
      · left
        simp only [exec_inst_arm64_ext, exec_inst_arm64_full, h, ↓reduceIte]
        rfl
    | Reg_unscaled_imm i =>
      by_cases h : i.VR = 0#1 ∧ (i.opc = 0#2 ∨ i.opc = 1#2)
      · right
        simp [exec_inst, LDST.exec_reg_unscaled_imm, h.1, write_err, r_of_w_same]
      · left
        simp only [exec_inst_arm64_ext, h, ↓reduceIte]
        rfl
    | _ => exact .inl rfl
  | _ => exact .inl rfl

theorem step_preserved (s : ArmState) :
    stepi_arm64_ext s = stepi s ∨ ∃ msg, r .ERR (stepi s) = .Unimplemented msg := by
  cases he : read_err s with
  | None =>
    cases hf : fetch_inst (read_pc s) s with
    | none => left; simp only [stepi_arm64_ext, stepi, he, hf]
    | some i =>
      cases hd : decode_raw_inst i with
      | none =>
        right
        simp [stepi, he, hf, hd, write_err, r_of_w_same]
      | some ai =>
        simp only [stepi_arm64_ext, stepi, he, hf, hd]
        exact exec_preserved ai s
  | _ => left; simp only [stepi_arm64_ext, stepi, he]

theorem branch_unimplemented {s t : ArmState} (h : RegBranch s t) :
    (∃ msg, r .ERR (stepi s) = .Unimplemented msg) ∧ stepi_arm64_ext s = stepi s := by
  rcases h with ⟨he, n, ⟨hf, -⟩ | ⟨hf, -⟩⟩ <;>
    simp [stepi, stepi_arm64_ext, read_err, read_pc, he, hf, decode_encodeBr, decode_encodeBlr,
      exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, exec_inst,
      BR.exec_uncond_branch_reg, write_err, r_of_w_same]

/-- On *every* successful LNSym step the machine has exactly its original ISA transition. -/
theorem native_iff (s t : ArmState) (ok : r .ERR (stepi s) = .None) :
    (t = stepi_arm64_ext s ∨ RegBranch s t) ↔ t = stepi s := by
  have no : ¬ ∃ msg, r .ERR (stepi s) = .Unimplemented msg := by simp [ok]
  rw [(step_preserved s).resolve_right no]
  exact ⟨fun h => h.resolve_right fun b => no (branch_unimplemented b).1, Or.inl⟩

#trjitt_verify_axioms exec_preserved
#trjitt_verify_axioms step_preserved
#trjitt_verify_axioms branch_unimplemented
#trjitt_verify_axioms native_iff

/-- Insert unconstrained operand bits into an audited row. Every word accepted
    by the row is such an instance, including register aliases and SP/XZR. -/
def fill (x : BitVec 32) (p : BitVec 32 × BitVec 32) := (x &&& ~~~p.1) ||| p.2

theorem fill_all {p : BitVec 32 × BitVec 32} {i : BitVec 32} (h : accepts p i) : fill i p = i := by
  unfold accepts at h
  unfold fill
  rw [← h]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hj, decide_true, Bool.true_and]
  cases i.getLsbD j <;> cases p.1.getLsbD j <;> rfl

/-- The actual LNSym decode for each row. Only CMP and the two test
    branches miss. The indirect branches decode but have no upstream step. -/
def expected (x : BitVec 32) : List (Option ArmInst) :=
  let sf := extractLsb' 31 1 x
  let size := extractLsb' 30 2 x
  let rm := extractLsb' 16 5 x
  let ra := extractLsb' 10 5 x
  let rn := extractLsb' 5 5 x
  let rd := extractLsb' 0 5 x
  let imm9 := extractLsb' 12 9 x
  let imm12 := extractLsb' 10 12 x
  [some (.DPR (.Data_processing_two_source {sf, S := 0, Rm := rm, opcode := 2, Rn := rn, Rd := rd})),
   some (.DPR (.Data_processing_two_source {sf, S := 0, Rm := rm, opcode := 3, Rn := rn, Rd := rd})),
   some (.DPR (.Data_processing_three_source {sf, op54 := 0, op31 := 0, Rm := rm, o0 := 1, Ra := ra, Rn := rn, Rd := rd})),
   some (.DPR (.Data_processing_three_source {sf := 1, op54 := 0, op31 := 6, Rm := rm, o0 := 0, Ra := 31, Rn := rn, Rd := rd})),
   some (.DPR (.Data_processing_three_source {sf := 1, op54 := 0, op31 := 2, Rm := rm, o0 := 0, Ra := 31, Rn := rn, Rd := rd})),
   some (.DPR (.Conditional_select {sf, op := 0, S := 0, Rm := rm, cond := extractLsb' 12 4 x, op2 := 1, Rn := rn, Rd := rd})),
   some (.LDST (.Reg_unsigned_imm {size := 1, V := 0, opc := 1, imm12, Rn := rn, Rt := rd})),
   some (.LDST (.Reg_unsigned_imm {size := 1, V := 0, opc := 0, imm12, Rn := rn, Rt := rd})),
   some (.LDST (.Reg_unscaled_imm {size, VR := 0, opc := 1, imm9, Rn := rn, Rt := rd})),
   some (.LDST (.Reg_unscaled_imm {size, VR := 0, opc := 0, imm9, Rn := rn, Rt := rd})),
   none, none, none,
   some (.BR (.Uncond_branch_reg {opc := 1, op2 := 31, op3 := 0, Rn := rn, op4 := 0})),
   some (.BR (.Uncond_branch_reg {opc := 0, op2 := 31, op3 := 0, Rn := rn, op4 := 0}))]

private theorem allBits {n : Nat} (v : BitVec n) (k : Nat) (h : k = 2^n - 1) :
    v &&& BitVec.ofNat n k = v := by
  subst k
  rw [← BitVec.toNat_allOnes, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.and_allOnes]

-- The partial overlap of a test-branch immediate with the HINT mask
-- leaves bit 31 clear, whereas HINT requires it set.
private theorem noHint (a c : BitVec 20) (h : c.getLsbD 19 = false) :
    ((a &&& 127#20 ||| c) == 872498#20) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro e
  have eq := congrArg (fun x : BitVec 20 => x.getLsbD 19) e
  simp at h eq
  rw [h] at eq
  contradiction

set_option maxHeartbeats 2000000 in
theorem decode_patterns (x : BitVec 32) :
    patterns.map (fun p => decode_raw_inst (fill x p)) = expected x := by
  simp only [patterns, List.map_cons, List.map_nil, expected, fill, decode_raw_inst,
    BitVec.extractLsb'_or, BitVec.extractLsb'_and, BitVec.reduceNot, trjittLnsymExtractSimproc,
    BitVec.and_zero, BitVec.zero_or, BitVec.or_zero, ite_true]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [decode_data_proc_reg, decode_branch, decode_ldst_inst,
    BitVec.extractLsb'_or, BitVec.extractLsb'_and, trjittLnsymExtractSimproc,
    BitVec.and_zero, BitVec.zero_or, BitVec.or_zero, Bool.true_and,
    Bool.and_true, Bool.false_and, Bool.and_false, ite_true, allBits,
    trjittBvBeqConstSimproc, noHint]
  all_goals rfl

#trjitt_verify_axioms fill_all
#trjitt_verify_axioms decode_patterns

/-- UXTW subtraction can only overflow below the signed minimum.
    C means no borrow. The argument y is the unextended W register. -/
def cmpFlags (x : BitVec 64) (y : BitVec 32) : PState :=
  let z := y.setWidth 64
  ⟨lsb (x - z) 63, if x = z then 1 else 0,
   if y.toNat ≤ x.toNat then 1 else 0, if x.toInt - y.toNat < -(2^63) then 1 else 0⟩

set_option maxHeartbeats 800000 in
theorem cmp_flags (x : BitVec 64) (y : BitVec 32) :
    (AddWithCarry x (~~~(y.setWidth 64)) 1#1).snd = cmpFlags x y := by
  have hy := y.isLt
  have hx := x.isLt
  have hz : (y.setWidth 64).toNat = y.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have res : (AddWithCarry x (~~~(y.setWidth 64)) 1#1).fst = x - y.setWidth 64 := by
    rw [addWithCarry_fst_sub]; simp
  have zv : x - y.setWidth 64 = BitVec.zero 64 ↔ x = y.setWidth 64 := by
    change x - y.setWidth 64 = 0 ↔ _
    simp only [← BitVec.toNat_inj, BitVec.toNat_sub, show (0 : BitVec 64).toNat = 0 by rfl, hz]
    omega
  apply PState.ext
  · exact congrArg (fun v => lsb v 63) res
  · change (if (AddWithCarry x (~~~(y.setWidth 64)) 1#1).fst = BitVec.zero 64 then 1#1 else 0#1) =
      (if x = y.setWidth 64 then 1 else 0)
    simp only [res, zv] <;> rfl
  · unfold cmpFlags
    rw [addWithCarry_sub_carry_flag, hz]; rfl
  · have fit :
        (signExtend 65 (x - y.setWidth 64) =
          signExtend 65 x + signExtend 65 (~~~(y.setWidth 64)) + zeroExtend 65 1#1) ↔
        ¬ x.toInt - y.toNat < -(2^63) := by
      rw [← BitVec.toNat_inj]
      simp only [BitVec.toNat_signExtend, BitVec.msb_eq_decide, decide_eq_true_eq,
        BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
        BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat, hz, BitVec.toInt_eq_toNat_cond]
      repeat' split
      all_goals omega
    change (if signExtend 65 (AddWithCarry x (~~~(y.setWidth 64)) 1#1).fst =
      signExtend 65 x + signExtend 65 (~~~(y.setWidth 64)) + zeroExtend 65 1#1 then 0#1 else 1#1) =
      (if x.toInt - y.toNat < -(2^63) then 1 else 0)
    simp only [res, fit]
    split <;> first | rfl | (split <;> first | rfl | omega)

#trjitt_verify_axioms cmp_flags

theorem cmp_step (s : ArmState) (x : BitVec 32) (he : r .ERR s = .None)
    (hf : fetch_inst (r .PC s) s = some (fill x (0xffe0fc1f, 0xeb20401f))) :
    stepi_arm64_ext s = write_pstate
      (cmpFlags (r (.GPR (extractLsb' 5 5 x)) s) (read_gpr_zr 32 (extractLsb' 16 5 x) s))
      (w .PC (r .PC s + 4#64) s) := by
  have d : decode_raw_inst (fill x (0xffe0fc1f, 0xeb20401f)) = none :=
    Option.some.inj (congrArg (fun l => l[10]?) (decode_patterns x))
  rw [← cmp_flags]
  simp only [stepi_arm64_ext, read_pc, read_err, he, hf, d]
  simp (disch := decide) only [fill, BitVec.extractLsb'_or, BitVec.extractLsb'_and,
    BitVec.reduceNot, trjittLnsymExtractSimproc, BitVec.and_zero, BitVec.zero_or, BitVec.or_zero,
    BitVec.reduceBEq, Bool.true_and, allBits, r, ite_true] <;> rfl

/-- Includes XZR and a taken zero displacement, which loops in a live probe. -/
theorem test_step (s : ArmState) (x : BitVec 32) (ne : Bool) (he : r .ERR s = .None)
    (hf : fetch_inst (r .PC s) s = some (fill x (0xfff80000, if ne then 0x37000000 else 0x36000000))) :
    stepi_arm64_ext s = w .PC
      (if (read_gpr_zr 32 (extractLsb' 0 5 x) s).getLsbD 0 == ne
       then r .PC s + signExtend 64 (extractLsb' 5 14 x ++ 0#2) else r .PC s + 4#64) s := by
  have dz : decode_raw_inst (fill x (0xfff80000, 0x36000000)) = none :=
    Option.some.inj (congrArg (fun l => l[11]?) (decode_patterns x))
  have dn : decode_raw_inst (fill x (0xfff80000, 0x37000000)) = none :=
    Option.some.inj (congrArg (fun l => l[12]?) (decode_patterns x))
  cases ne <;> simp only [Bool.false_eq_true, ↓reduceIte] at hf <;>
    simp only [stepi_arm64_ext, read_pc, read_err, he, hf, dz, dn]
  all_goals simp (disch := decide) only [fill, BitVec.extractLsb'_or, BitVec.extractLsb'_and,
    BitVec.reduceNot, trjittLnsymExtractSimproc, BitVec.and_zero, BitVec.zero_or, BitVec.or_zero,
    BitVec.reduceBEq, Bool.true_and, Bool.and_false, allBits] <;> rfl

/-- Noncanonical high multiplies fall through to the upstream unsupported
    instruction result. No unconstrained Ra value gets silently executed. -/
theorem high_mul_rejected (s : ArmState) (rn rd rm ra : BitVec 5) (bad : ra ≠ 31#5)
    (op : BitVec 3) (mul : op = 2#3 ∨ op = 6#3) :
    ∃ msg, exec_inst_arm64_ext (.DPR (.Data_processing_three_source
      {sf := 1, op54 := 0, op31 := op, o0 := 0, Rm := rm, Ra := ra, Rn := rn, Rd := rd})) s =
      write_err (.Unimplemented msg) s := by
  rcases mul with rfl | rfl <;>
    simp [exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, bad,
      exec_inst, DPR.exec_data_processing_three_source] <;> exact ⟨_, rfl⟩

#trjitt_verify_axioms cmp_step
#trjitt_verify_axioms test_step
#trjitt_verify_axioms high_mul_rejected

end Trjitt.Backend.Arm64IsaAuditSound
