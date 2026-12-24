import Trjitt.Backend.Arm64ProgramSim
import Trjitt.Backend.X64ColdOoc

/-!
# Pure blocks the guest cannot pay for

The out-of-compute exit of a block without memory accesses, calls or traps does not replay it: the shared
helper computes where the guest runs out. `pure_exit` runs that helper on the block's table entry, from the
stub to the C caller. With `pure_doomed`, the guest's side, that is `Broke` for such a block (`broke_pure`),
and `broke_unit` is the case of a block of cost one, whose stub is an entry of the fault table.
-/

namespace Trjitt.Backend.Arm64ProgramSim

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimBranch
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64OpSim Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.X64ColdOoc (oocVm Doomed Inner FrameSafe pure_doomed)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 sbpfGpr)

/-! ## Two more words -/

theorem word_cselRight0 {rd rn : BitVec 5} (c : BitVec 4) (h1 : rd ≠ 31#5) (h2 : rn ≠ 31#5) :
    WordSpec (encodeCsel64 rd rn 31#5 c) rd (fun s => if ConditionHolds c s then r (.GPR rn) s else 0#64) :=
  .of_step fun a => stepSpec_csel64_zr _ a rd rn c h1 h2

theorem word_cselLeft0 {rd rm : BitVec 5} (c : BitVec 4) (h1 : rd ≠ 31#5) (h2 : rm ≠ 31#5) :
    WordSpec (encodeCsel64 rd 31#5 rm c) rd (fun s => if ConditionHolds c s then 0#64 else r (.GPR rm) s) := by
  refine .of_step fun addr => Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => ?_
  have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeCsel64 rd 31#5 rm c)
    ⟨trivial, trivial⟩ (fun _ h => by injection h with h; injection h with h; subst h; intro ⟨_, _, h2⟩; exact absurd h2 (by dsimp only; decide))
    (fun _ h => by cases h) (fun _ h => by cases h)
  have hstep : stepi s = w (.GPR rd) (if ConditionHolds c s then 0#64 else r (.GPR rm) s) (w .PC (addr + 4#64) s) := by
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ herr hpc hf (decode_encodeCsel64 rd 31#5 rm c)]
    dsimp only [exec_inst, DPR.exec_conditional_select]
    change write_gpr_zr 64 rd (if ConditionHolds c s = true then read_gpr_zr 64 31#5 s else read_gpr_zr 64 rm s) (write_pc (read_pc s + 4#64) s) = _
    simp [write_gpr_zr, write_gpr, read_gpr_zr, read_gpr, write_pc, read_pc, h1, h2, hpc]
  rw [heq, hstep]
  refine ⟨arm64Frame_w_gpr_w_pc _ rd h1 _ _ herr, ?_, r_of_w_same⟩
  rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem conditionHolds_congr {s t : ArmState} (h : ∀ f, read_flag f t = read_flag f s) (c : BitVec 4) : ConditionHolds c t = ConditionHolds c s := by
  unfold ConditionHolds
  simp only [h]

/-- A register write keeps the flags. -/
theorem flags_word {rd : BitVec 5} (h31 : rd ≠ 31#5) {s t : ArmState} (h : Arm64Frame defaultZoneMap (regBit rd.toNat) 0 s t) (c : BitVec 4) :
    ConditionHolds c t = ConditionHolds c s := by
  have key : ∀ rd : BitVec 5, rd ≠ 31#5 → ((regBit rd.toNat &&& flagsBit) == 0) = true := by decide
  obtain ⟨a, b, d, e⟩ := h.flags (key rd h31)
  exact conditionHolds_congr (fun f => by cases f <;> assumption) c

theorem flags_store {base : BitVec 64} {img : ByteArray} {b : CodeBuf} {i : Nat} {s : ArmState} {cb : CodeBuf} {offs : Array UInt32} (himg : img = applyArm64Fixups cb offs)
    (h : Here base img b i s) {rt rn : BitVec 5} (imm : BitVec 12) (h1 : rt ≠ 31#5) (h2 : rn ≠ 31#5) (ext : CodeBufExtends (b.emitArm64Word (encodeStr64 rt rn imm)) cb) :
    ∃ t, StepN arm64HostMachine 1 s t ∧ Here base img (b.emitArm64Word (encodeStr64 rt rn imm)) (i + 1) t ∧ (∀ rn, r (.GPR rn) t = r (.GPR rn) s) ∧
      t.mem = Memory.write_bytes 8 (r (.GPR rn) s + (BitVec.zeroExtend 64 imm <<< 3)) (r (.GPR rt) s) s.mem ∧ ∀ c, ConditionHolds c t = ConditionHolds c s := by
  subst himg
  have hf := fetch_emitted_word h.wf h.pos ext h.at'.1
  have e : stepi_arm64_ext s = w .PC (wordAddr base i + 4#64) (write_mem_bytes 8 (r (.GPR rn) s + (BitVec.zeroExtend 64 imm <<< 3)) (r (.GPR rt) s) s) := by
    rw [stepi_ext_eq_stepi_of_decode h.err h.at'.2 hf (decode_encodeStr64 rt rn imm)
      ⟨trivial, fun h => absurd (show (3#2 : BitVec 2) = 1#2 from h.1) (by decide)⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
    exact Trjitt.Emit.MemAndCallSim.stepi_encodeStr64 s _ rt rn imm h1 h2 h.err h.at'.2 hf
  refine ⟨stepi_arm64_ext s, stepN_arm64HostMachine_of_runSteps 1 s, ⟨?_, h.wf.emitArm64Word _, by rw [emitArm64Word_size, h.pos]; omega, ?_, ?_⟩, fun rn => ?_, ?_, fun c => conditionHolds_congr (fun f => ?_) c⟩
  · rw [e, r_of_w_different (by decide), r_of_write_mem_bytes]; exact h.err
  · exact loadedArm64_of_program_eq h.at'.1 (by rw [e, w_program, write_mem_bytes_program])
  · rw [e, r_of_w_same]; exact wordAddr_succ _ _
  · rw [e, r_of_w_different (by simp), r_of_write_mem_bytes]
  · rw [e, ArmState.mem_w_eq_mem, Memory.write_mem_bytes_eq_mem_write_bytes]
  · rw [e]
    show r (.FLAG f) _ = r (.FLAG f) s
    rw [r_of_w_different (by simp), r_of_write_mem_bytes]

theorem read_write8 (a v : BitVec 64) (M : Memory) (ha : a.toNat + 8 ≤ 2 ^ 64) : Memory.read_bytes 8 a (Memory.write_bytes 8 a v M) = v := by
  have h := Arm64Adequacy.read8_write8_same a v { ArmState.default with mem := M } ha
  rwa [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.write_mem_bytes_eq_mem_write_bytes] at h

/-! ## The helper -/

open_private Trjitt.Backend.Arm64Emit.pushTableU32LE from Trjitt.Backend.Arm64Emit

/-- The pure table with one more entry. -/
def pureEntry (t : ByteArray) (a b : UInt32) : ByteArray := pushTableU32LE (pushTableU32LE t a) b

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

theorem sgt_zero (cu : Int64) : evalJcc64 .sgt (.ofBitVec cu.toBitVec) (.ofBitVec (BitVec.zeroExtend 64 0#12)) = decide (¬ cu ≤ 0) := by
  show decide (Int64.ofUInt64 (UInt64.ofBitVec cu.toBitVec) > Int64.ofUInt64 (.ofBitVec (BitVec.zeroExtend 64 0#12))) = _
  rw [show Int64.ofUInt64 (.ofBitVec (BitVec.zeroExtend 64 0#12)) = 0 from by decide, show Int64.ofUInt64 (UInt64.ofBitVec cu.toBitVec) = cu from rfl]
  congr 1
  simp only [gt_iff_lt, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]
  exact propext (by omega)

/-- **The pure exit**, from the block's stub back to the C caller: the guest's registers as at entry, and the
    pc and meter `oocVm` gives. -/
theorem pure_exit (X : Setting ir plan H base fb) {st : PackedIrState} {n q idx : Nat} {s : ArmState} (L : Live ir plan env base sp ra fb st n q s)
    {bs bh : CodeBuf} {ix : UInt32} (hix : ix.toNat = idx) (w1 : CodeBufFixupsWf bs) (p1 : bs.bytes.size = 4 * q) (x1 : CodeBufExtends (emitArm64CompactIdxJump bs ix (fid plan 19)) (fin ir plan).1)
    (w2 : CodeBufFixupsWf bh) (p2 : bh.bytes.size = 4 * fidWord ir plan 19) (x2 : CodeBufExtends (emitArm64OocPureHelper bh (fid plan 20) (fid plan 1)) (fin ir plan).1)
    (hpc32 : st.vm.pc + st.vm.cu.toInt.toNat < 2 ^ 32) (hn : n < 2 ^ 32) {A : BitVec 64} (hA : A = wordAddr base (fidWord ir plan 20) + BitVec.ofNat 64 (8 * idx))
    (hidx : 8 * idx < 2 ^ 64) (r1 : Memory.read_bytes 4 A env.image = BitVec.ofNat 32 st.vm.pc) (r2 : Memory.read_bytes 4 (A + 4#64) env.image = BitVec.ofNat 32 n)
    (b1 : env.code.base.toNat ≤ A.toNat) (b2 : A.toNat + 8 ≤ env.code.base.toNat + env.code.len) :
    ∃ k u, StepN arm64HostMachine k s u ∧ haltRel env.ctx sp ra .outOfCompute (oocVm st.vm) u := by
  have R := X.cov.reloc
  have hfit := EnvWf.code_fits X.wf
  have hm := mov_le ix.toUInt64
  -- the stub
  have L1 : Link (fin ir plan).1 (fin ir plan).2 (fid plan 19) q (measureMovImm64Words ix.toUInt64 + 1) (fidWord ir plan 19) 25 := by
    have x1' := x1
    unfold emitArm64CompactIdxJump at x1'
    exact relocOk_link (op := encodeB 0#26) (kind := fixupB26) (q := q + measureMovImm64Words ix.toUInt64) R x1' rfl
      (by rw [emitMovImm64ToBuf_size, p1]; omega) (by omega) (by omega) (by unfold slack; omega)
  obtain ⟨k0, t0, hk0, ha0, he0, hx0, hr0, hm0⟩ := stub_jump ⟨L.rel.1, w1, p1, L.at'⟩ x1 L1
  have h0 : Here base (image ir plan) bh (fidWord ir plan 19) t0 := ⟨he0, w2, p2, ha0⟩
  have img0 : ImageIn env t0.mem := by rw [hm0]; exact L.ready.image
  -- the helper
  have site := fun h => relocOk_adr (b := bh) (op := encodeAdr xWin0 0#21) (tgt := fid plan 20) R h p2 bh p2
  have hlast : bh.bytes.size + 40 ≤ (emitArm64OocPureHelper bh (fid plan 20) (fid plan 1)).bytes.size := by rw [emitArm64OocPureHelper_size]; omega
  unfold emitArm64OocPureHelper at x2
  dsimp only at x2
  have e10 := (fixup_ext (op := encodeB 0#26) (tgt := fid plan 1) (kind := fixupB26) R x2 (by rw [emitBToTarget_size]; omega)).trans x2
  have e9 := (CodeBufExtends.emitArm64Word _ _).trans e10
  have e8 := (CodeBufExtends.emitArm64Word _ _).trans e9
  have e7 := (CodeBufExtends.emitArm64Word _ _).trans e8
  have e6 := (CodeBufExtends.emitArm64Word _ _).trans e7
  have e5 := (CodeBufExtends.emitArm64Word _ _).trans e6
  have e4 := (CodeBufExtends.emitArm64Word _ _).trans e5
  have e3 := (CodeBufExtends.emitArm64Word _ _).trans e4
  have e2 := (CodeBufExtends.emitArm64Word _ _).trans e3
  have e1 := (CodeBufExtends.emitArm64Word _ _).trans e2
  have reg : ∀ (rd rn : BitVec 5), rn ≠ rd → ∀ {s t : ArmState}, Arm64Frame defaultZoneMap (regBit rd.toNat) 0 s t → r (.GPR rn) t = r (.GPR rn) s :=
    fun rd rn h _ _ hf => hf.gpr rn (spares_regBit (Ne.symm h))
  obtain ⟨t1, h1, v1⟩ := run_adr (by decide) h0 e1 (site e1)
  obtain ⟨t2, h2, v2⟩ := run_word (.of_step fun a => Arm64SlowMem.stepSpec_addReg64Lsl _ a xWin0 xWin0 xTmp1 3#6 (by decide) (by decide) (by decide)) h1.here e2
  have z2 : r (.GPR xWin0) t2 = A := by
    rw [v2, v1, reg _ xTmp1 (by decide) h1.frame, hx0, hA, hix]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
    omega
  have m2 : t2.mem = t0.mem := h2.frame.mem_eq_of_pure.trans h1.frame.mem_eq_of_pure
  obtain ⟨t3, h3, v3⟩ := run_word (word_load .b4 (rt := xTmp2) (rn := xWin0) (by decide) (by decide) 0#12) h2.here e3
  have hA4 : (A + 4#64).toNat = A.toNat + 4 := add_toNat (i := 4) (by omega)
  have x3 : r (.GPR xTmp2) t3 = (BitVec.ofNat 32 st.vm.pc).setWidth 64 := by
    rw [v3, z2, read_state, m2, show A + BitVec.zeroExtend 64 0#12 <<< 2 = A by simp]
    exact congrArg _ ((img0.read (n := 4) (by decide) hfit b1 (by omega)).trans r1)
  obtain ⟨t4, h4, v4⟩ := run_word (word_load .b4 (rt := xWin1) (rn := xWin0) (by decide) (by decide) 1#12) h3.here e4
  have x4 : r (.GPR xWin1) t4 = (BitVec.ofNat 32 n).setWidth 64 := by
    rw [v4, reg _ xWin0 (by decide) h3.frame, z2, read_state, h3.frame.mem_eq_of_pure, m2, show A + BitVec.zeroExtend 64 1#12 <<< 2 = A + 4#64 from rfl]
    exact congrArg _ ((img0.read (n := 4) (by decide) hfit (by omega) (by omega)).trans r2)
  -- registers the first words leave alone
  have low : ∀ rn, rn ≠ xWin0 → rn ≠ xWin1 → rn ≠ xTmp1 → rn ≠ xTmp2 → r (.GPR rn) t4 = r (.GPR rn) s := fun rn a b c d => by
    rw [reg _ rn b h4.frame, reg _ rn d h3.frame, reg _ rn a h2.frame, reg _ rn a h1.frame, hr0 rn c]
  obtain ⟨t5, h5, v5⟩ := run_word (.of_step fun a => stepSpec_addReg64 _ a xCu xCu xWin1 (by decide) (by decide) (by decide)) h4.here e5
  have x5 : r (.GPR xCu) t5 = st.vm.cu.toBitVec := by
    rw [v5, x4, low _ (by decide) (by decide) (by decide) (by decide), L.rel.2.1]
    rw [show (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n from by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega]
    exact BitVec.sub_add_cancel _ _
  obtain ⟨t6, h6, c6⟩ := run_flag (flag_cmpImm64 (rn := xCu) 0#12 (cond := .sgt) (by decide)) h5.here e6
  rw [x5, sgt_zero] at c6
  have c6 : ConditionHolds Cond.gt t6 = decide (¬ st.vm.cu ≤ 0) := c6
  have f6 : ∀ rn, rn ≠ 31#5 → r (.GPR rn) t6 = r (.GPR rn) t5 := fun rn h => h6.frame.gpr rn (spares_flags h)
  obtain ⟨t7, h7, v7⟩ := run_word (word_cselRight0 (rd := xTmp1) (rn := xCu) Cond.gt (by decide) (by decide)) h6.here e7
  obtain ⟨t8, h8, v8⟩ := run_word (.of_step fun a => stepSpec_addReg64 _ a xTmp1 xTmp2 xTmp1 (by decide) (by decide) (by decide)) h7.here e8
  obtain ⟨t9, k9, h9, hr9, m9, c9⟩ := flags_store rfl h8.here (rt := xTmp1) (rn := xCtx) 24#12 (by decide) (by decide) e9
  obtain ⟨t10, h10, v10⟩ := run_word (word_cselLeft0 (rd := xCu) (rm := xCu) Cond.gt (by decide) (by decide)) h9 e10
  -- the condition survives to the second select
  have c10 : ConditionHolds Cond.gt t9 = decide (¬ st.vm.cu ≤ 0) := by
    rw [c9, flags_word (by decide) h8.frame, flags_word (by decide) h7.frame, c6]
  rw [c6, f6 _ (by decide), x5] at v7
  rw [c10, hr9, reg _ xCu (by decide) h8.frame, reg _ xCu (by decide) h7.frame, f6 _ (by decide), x5] at v10
  have x7 : r (.GPR xTmp2) t7 = (BitVec.ofNat 32 st.vm.pc).setWidth 64 := by
    rw [reg _ _ (by decide) h7.frame, f6 _ (by decide), reg _ _ (by decide) h5.frame, reg _ _ (by decide) h4.frame, x3]
  have hpc0 : (oocVm st.vm).pc = st.vm.pc + st.vm.cu.toInt.toNat := by
    unfold X64ColdOoc.oocVm
    split
    · rename_i h
      rw [Int64.le_iff_toInt_le] at h
      have : st.vm.cu.toInt ≤ 0 := h
      omega
    · rfl
  have hcu0 : (oocVm st.vm).cu = if st.vm.cu ≤ 0 then st.vm.cu else 0 := by unfold X64ColdOoc.oocVm; split <;> rfl
  have hregs : (oocVm st.vm).regs = st.vm.regs := by unfold X64ColdOoc.oocVm; split <;> rfl
  have x8 : r (.GPR xTmp1) t8 = BitVec.ofNat 64 (oocVm st.vm).pc := by
    rw [v8, x7, v7, hpc0]
    apply BitVec.eq_of_toNat_eq
    have hpcs : st.vm.pc < 2 ^ 32 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    by_cases h : st.vm.cu ≤ 0
    · rw [decide_eq_false (by simpa using h)]
      rw [Int64.le_iff_toInt_le] at h
      have : st.vm.cu.toInt ≤ 0 := h
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_zero]
      omega
    · rw [decide_eq_true h]
      rw [Int64.le_iff_toInt_le] at h
      have h' : ¬ st.vm.cu.toInt ≤ 0 := h
      have e : st.vm.cu.toBitVec.toNat = st.vm.cu.toInt.toNat := by
        have : st.vm.cu.toInt = st.vm.cu.toBitVec.toInt := rfl
        rw [BitVec.toInt_eq_toNat_cond] at this
        have := st.vm.cu.toBitVec.isLt
        split at * <;> omega
      simp only [↓reduceIte, e]
      omega
  -- everything the epilogue needs
  have low9 : ∀ rn, rn ≠ xWin0 → rn ≠ xWin1 → rn ≠ xTmp1 → rn ≠ xTmp2 → rn ≠ xCu → rn ≠ 31#5 → r (.GPR rn) t10 = r (.GPR rn) s := fun rn a b c d e f => by
    rw [reg _ rn e h10.frame, hr9, reg _ rn c h8.frame, reg _ rn c h7.frame, f6 rn f, reg _ rn e h5.frame, low rn a b c d]
  have ctx9 : r (.GPR xCtx) t8 = env.ctx := by
    rw [reg _ _ (by decide) h8.frame, reg _ _ (by decide) h7.frame, f6 _ (by decide), reg _ _ (by decide) h5.frame, low _ (by decide) (by decide) (by decide) (by decide)]
    exact L.ctx
  have mem8 : t8.mem = s.mem := by
    rw [h8.frame.mem_eq_of_pure, h7.frame.mem_eq_of_pure, h6.frame.mem_eq_of_pure, h5.frame.mem_eq_of_pure, h4.frame.mem_eq_of_pure, h3.frame.mem_eq_of_pure, m2, hm0]
  have mem10 : t10.mem = Memory.write_bytes 8 (env.ctx + BitVec.ofNat 64 192) (BitVec.ofNat 64 (oocVm st.vm).pc) s.mem := by
    rw [h10.frame.mem_eq_of_pure, m9, ctx9, x8, mem8]; rfl
  obtain ⟨bO, w3, p3, x3'⟩ := X.cov.fits.epilogue.2.1.word X.cov.fits
  obtain ⟨bC, E⟩ := X.epilogue
  have Lb : Link (fin ir plan).1 (fin ir plan).2 (fid plan 1) (fidWord ir plan 19 + 10) 1 (fidWord ir plan 1) 25 :=
    relocOk_link (op := encodeB 0#26) (kind := fixupB26) R x2 rfl h10.here.pos (Nat.le_refl _) (by omega) (by decide)
  obtain ⟨kb, t11, hkb, fb', ab⟩ := run_b h10.here x2 Lb
  have g11 : ∀ rn, r (.GPR rn) t11 = r (.GPR rn) t10 := fun rn => fb'.gpr rn (by simp)
  have Lc : Link (fin ir plan).1 (fin ir plan).2 (fid plan 14) (fidWord ir plan 1) 3 (fidWord ir plan 14) 25 := by
    have x1' := x3'
    unfold emitEpEntry at x1'
    refine relocOk_link (op := encodeB 0#26) (kind := fixupB26) (q := fidWord ir plan 1 + 2) R x1' rfl ?_ (by omega) (by omega) (by decide)
    simp only [emitArm64Word_size, p3]; omega
  have mem11 : t11.mem = Memory.write_bytes 8 (env.ctx + BitVec.ofNat 64 192) (BitVec.ofNat 64 (oocVm st.vm).pc) s.mem := by
    rw [fb'.mem_eq_of_pure, mem10]
  have key : ∀ i : Fin 11, sbpfGpr i.val ≠ xWin0 ∧ sbpfGpr i.val ≠ xWin1 ∧ sbpfGpr i.val ≠ xTmp1 ∧ sbpfGpr i.val ≠ xTmp2 ∧ sbpfGpr i.val ≠ xCu ∧ sbpfGpr i.val ≠ 31#5 := by decide
  have bd : Boundary t11 { vm := oocVm st.vm } 0 := by
    refine ⟨fb'.err, ?_, fun i => ?_⟩
    · rw [g11, v10]
      show _ = (oocVm st.vm).cu.toBitVec - BitVec.ofNat 64 0
      rw [hcu0]
      by_cases h : st.vm.cu ≤ 0
      · rw [decide_eq_false (by simpa using h), ite_eq_left h]; simp
      · rw [decide_eq_true h, ite_eq_right h]; rfl
    · obtain ⟨a, b, c, d, e, f⟩ := key i
      rw [g11, low9 _ a b c d e f, L.rel.2.2 i]
      unfold VmState.getReg
      rw [hregs]
  have hctx := L.caller.ctxHi
  obtain ⟨kf, u, hkf, hh⟩ := entry_halt (vm := oocVm st.vm) E ⟨fb'.err, w3, p3, ab⟩ x3' Lc bd
    ((g11 _).trans ((low9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans L.ctx))
    ((g11 _).trans ((low9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans L.fp))
    (by rw [mem11]; exact L.caller.write (d := 192) (by decide) _)
    (by rw [mem11]; exact read_write8 _ _ _ (by rw [add_toNat (by omega)]; omega))
  obtain ⟨a1, r1⟩ := h1.run
  obtain ⟨a2, r2⟩ := h2.run
  obtain ⟨a3, r3⟩ := h3.run
  obtain ⟨a4, r4⟩ := h4.run
  obtain ⟨a5, r5⟩ := h5.run
  obtain ⟨a6, r6⟩ := h6.run
  obtain ⟨a7, r7⟩ := h7.run
  obtain ⟨a8, r8⟩ := h8.run
  obtain ⟨a10, r10⟩ := h10.run
  exact ⟨_, u, hk0.trans (r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans (r7.trans (r8.trans (k9.trans (r10.trans (hkb.trans hkf))))))))))), hh⟩

/-! ## Underfunded blocks -/

/-- The host leaves the header for the block's out-of-compute stub. -/
theorem to_ooc (X : Setting ir plan H base fb) {i : Nat} {st : PackedIrState} {s : ArmState} (A : AtBlock ir plan env base sp ra fb i st s)
    (hu : st.vm.cu.toInt < plan.blocks[i]!.blockMaxCu.toNat) : ∃ isl t k s', StepN arm64HostMachine k s s' ∧
      Live ir plan env base sp ra fb st plan.blocks[i]!.blockMaxCu.toNat (oocWord ir plan t) s' ∧ OocAt ir plan isl (t.offs.size.toUInt32, descOf plan i) := by
  have B := Arm64ProgramSim.Fits.pick X.cov.fits A.lt
  generalize hq : pickAt ir plan i = q at B
  obtain ⟨isl, t⟩ := q
  dsimp only at B
  obtain ⟨k, s', run, L⟩ := header X A.lt B A.live
  rw [ite_eq_left hu] at L
  have hb := X.cov.bounds A.lt
  have pos : plan.blocks[i]!.blockMaxCu > 0 := by
    show (0 : UInt32) < _
    rw [UInt32.lt_iff_toNat_lt, X.cov.cost A.lt, blockCuSum_of_lt ir hb.1]
    obtain ⟨h0, h1⟩ := X.cov.first A.lt
    have := (X.cov.meta A.lt h0 (.refl _) (X.cov.shape A.lt h0).lt).2.2
    rw [h1] at this
    show 0 < _
    omega
  exact ⟨isl.islandId, t, k, s', run, L, B.ooc pos⟩

theorem Covered.desc (C : Covered ir plan) {i : Nat} (hi : i < plan.blocks.size) :
    (descOf plan i).startPc = plan.blocks[i]!.startPc ∧ (descOf plan i).endPc = plan.blocks[i]!.endPc ∧ (descOf plan i).blockMaxCu = plan.blocks[i]!.blockMaxCu ∧ (descOf plan i).blockId = i.toUInt32 := by
  obtain ⟨cfgS, -, h⟩ := C.plan_eq
  exact descOf_spec h (by have := C.fits.blocks; omega) hi

theorem observed_ooc {ctx : BitVec 64} {vm vm' : VmState} {t : ArmState} (h : haltRel ctx sp ra .outOfCompute vm t) (hp : vm'.pc = vm.pc) (hc : vm'.cu = vm.cu) :
    Observed ctx sp ra .outOfCompute vm' t := by
  have o := Observed.of_haltRel h
  exact ⟨o.err, o.pc, o.sp, o.exit, o.abort, by rw [hc]; exact o.cu, by rw [hp]; exact o.halt, fun e => nomatch e⟩

/-- The C caller sees a run that did not end with `ok`. -/
abbrev Failed (env : HostEnv) (sp ra : BitVec 64) (code : ExitCode) (vm : VmState) (t : ArmState) : Prop := code ≠ .ok ∧ Observed env.ctx sp ra code vm t

/-- **A block of cost one**: the guest is out of compute where it stands. -/
theorem failed_unit (X : Setting ir plan H base fb) {i : Nat} (hi : i < plan.blocks.size) (h1 : plan.blocks[i]!.blockMaxCu.toNat = 1) : BrokeTo (Seen (Failed env sp ra)) ir plan H base sp ra fb i := by
  intro st m _ A hu
  obtain ⟨isl, t, k, s', run, L, O⟩ := to_ooc X A hu
  obtain ⟨d1, d2, d3, -⟩ := X.cov.desc hi
  have hle : st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show st.vm.cu.toInt ≤ 0; omega
  have hn := X.cov.bounds hi
  have hlt := X.cov.wf.numSlots_lt
  have hpc := A.pc
  have S := X.cov.fits.stub_here (pc := plan.blocks[i]!.startPc.toNat) (refund := 1) (code := .outOfCompute) (kind := 0) (len := 0) X.cov.reloc X.img X.wf (tid := t.offs.size.toUInt32) O
    (fun s => by unfold oocNext; dsimp only; rw [d3, ite_eq_left (by omega)])
    (fun s => by unfold oocNext; dsimp only; rw [d1, d3, h1, ite_eq_left (by omega)]; rfl) (by decide)
  obtain ⟨bC, E⟩ := X.epilogue
  obtain ⟨_, _, I, _⟩ := L.inv
  have St : Stopped ir plan env base sp ra fb st.vm 1 (oocWord ir plan t) s' := ⟨h1 ▸ L.rel, L.at', L.ctx, L.fp, L.ready, L.caller⟩
  rw [← hpc] at S
  obtain ⟨k2, u, r2, hh⟩ := St.halts X.wf (by decide) (by decide) (by omega) E S
  refine .inl ⟨_, st.vm, .now (.now (stepPackedIr_cu_le_zero ir sys st hle)), _, (u, m.2), ?_, stepN_oracle H m.2 (run.trans r2), by decide, Observed.of_haltRel hh⟩
  have hO := Observed.of_haltRel hh
  rcases Nat.eq_zero_or_pos (k + k2) with h0 | h0
  · have := run.trans r2
    rw [h0] at this
    cases this
    exact absurd hO (live_not_halted A.live)
  · exact h0

theorem broke_unit (X : Setting ir plan H base fb) {i : Nat} (hi : i < plan.blocks.size) (h1 : plan.blocks[i]!.blockMaxCu.toNat = 1) : Broke ir plan H base sp ra fb i :=
  (failed_unit X hi h1).mono fun h => h.2

/-- `isPureSingleSlotBlock` holds, the block costs one unit a slot, and its slots before the last fall through. -/
structure PureBlock (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Prop where
  pure  : isPureSingleSlotBlock ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat = true
  cost  : plan.blocks[i]!.blockMaxCu.toNat = plan.blocks[i]!.endPc.toNat - plan.blocks[i]!.startPc.toNat
  inner : ∀ pc, plan.blocks[i]!.startPc.toNat ≤ pc → pc + 1 < plan.blocks[i]!.endPc.toNat → Inner (ir.getSlot pc)
  /-- Its frame loads stay in the frame. -/
  loads : ∀ pc, plan.blocks[i]!.startPc.toNat ≤ pc → pc < plan.blocks[i]!.endPc.toNat - 1 → ∀ w dst off, ir.getSlot pc = .fastFrameLoad w dst off → Arm64OpSimFrame.frameSlot ir.cfg.stackFrameSize (ir.getSlot pc) = true

/-- **A pure block.** -/
theorem failed_pure (X : Setting ir plan H base fb) {i : Nat} (hi : i < plan.blocks.size) (P : PureBlock ir plan i) (h2 : 1 < plan.blocks[i]!.blockMaxCu.toNat) :
    BrokeTo (Seen (Failed env sp ra)) ir plan H base sp ra fb i := by
  intro st m Gu A hu
  obtain ⟨isl, t, k, s', run, L, O⟩ := to_ooc X A hu
  obtain ⟨d1, d2, d3, -⟩ := X.cov.desc hi
  have hn := X.cov.bounds hi
  have hlt := X.cov.wf.numSlots_lt
  have hpc := A.pc
  have hc := P.cost
  -- the guest's side
  have safe : FrameSafe ir st.vm st.vm.pc (plan.blocks[i]!.endPc.toNat - 1) := by
    by_cases h : ∃ pc, plan.blocks[i]!.startPc.toNat ≤ pc ∧ pc < plan.blocks[i]!.endPc.toNat - 1 ∧ ∃ w dst off, ir.getSlot pc = .fastFrameLoad w dst off
    · obtain ⟨pc, a, b, w, dst, off, e⟩ := h
      have hF : HasFrames ir := ⟨pc, by omega, P.loads pc a b w dst off e⟩
      obtain ⟨_, _, I, _⟩ := L.inv
      obtain ⟨HL, -, hm⟩ := I.mapped
      exact X64ColdOoc.frameSafe_of_pos (X.cov.frames hF) X.cov.wf.noGaps (hm.mapped.flat_vaddr .stack (by decide)) (Gu.framePos X hF) (by omega)
    · exact .inl fun pc a b w dst off e => h ⟨pc, by omega, b, w, dst, off, e⟩
  obtain ⟨vm, hd, e1, e2⟩ := pure_doomed sys hn.2 _ st rfl L.cold (by omega) (fun pc a b => P.inner pc (by omega) b) safe
  -- the stub and its entry
  obtain ⟨cs, G, o1, x1, -, pp, -⟩ := O
  have hbr : ∀ s, (oocNext ir plan isl s (t.offs.size.toUInt32, descOf plan i)).buf = emitArm64CompactIdxJump s.buf s.pureN (fid plan 19) ∧
      (oocNext ir plan isl s (t.offs.size.toUInt32, descOf plan i)).pure =
        pureEntry s.pure plan.blocks[i]!.startPc plan.blocks[i]!.blockMaxCu := fun s => by
    unfold oocNext
    dsimp only
    rw [d1, d2, d3, ite_eq_right (by omega), ite_eq_left P.pure]
    exact ⟨rfl, rfl⟩
  dsimp only at x1 pp
  rw [(hbr cs).1] at x1
  rw [(hbr cs).2] at pp
  have F := X.cov.fits
  have hz1 := word_size cs.pure plan.blocks[i]!.startPc
  have hz2 : (pureEntry cs.pure plan.blocks[i]!.startPc plan.blocks[i]!.blockMaxCu).size = cs.pure.size + 8 := by
    unfold pureEntry; rw [word_size, hz1]
  have hp1 := pp.1
  have hcn : (cold ir plan).pureN > 0 := by
    have := F.coldGood.pure
    rcases Nat.eq_zero_or_pos (cold ir plan).pureN.toNat with h0 | h0
    · omega
    · exact UInt32.lt_iff_toNat_lt.mpr h0
  obtain ⟨P19, P20⟩ := F.pures hcn
  obtain ⟨bh, w1, z1, y1⟩ := P19.word F
  obtain ⟨bt, w2, al2, o2, x2⟩ := P20
  have z2 : bt.bytes.size = 4 * fidWord ir plan 20 :=
    word_of_offset al2 o2 (Nat.le_trans (Nat.le_trans (by omega) (isPrefix_byteArray_append bt.bytes _).1) x2.bytesPrefix.1) F.code
  have S := table_slice (offs := (fin ir plan).2) w2 x2
  have hsz := S.1
  have hl : (cold ir plan).pure.data.toList.length = (cold ir plan).pure.size := by simp
  rw [hl] at hsz
  have hsz : bt.bytes.size + (cold ir plan).pure.size ≤ (image ir plan).size := hsz
  have hf : base.toNat + (image ir plan).size ≤ 2 ^ 64 := X.img.fits X.wf
  have hq : cs.buf.bytes.size = 4 * oocWord ir plan t :=
    word_of_offset G.al o1 (Nat.le_trans (idxJump_grows _ _ _).1.le x1.bytesPrefix.1) F.code
  have hA : base + BitVec.ofNat 64 (bt.bytes.size + cs.pure.size) = wordAddr base (fidWord ir plan 20) + BitVec.ofNat 64 (8 * cs.pureN.toNat) := by
    rw [z2, G.pure, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hA' : (base + BitVec.ofNat 64 (bt.bytes.size + cs.pure.size)).toNat = base.toNat + (bt.bytes.size + cs.pure.size) := add_toNat (by omega)
  have g1 : ∀ j, j < 4 → (cold ir plan).pure.get! (cs.pure.size + j) = (pushTableU32LE cs.pure plan.blocks[i]!.startPc).get! (cs.pure.size + j) := fun j hj =>
    (pp.2 _ (by omega)).trans ((word_prefix _ _).2 _ (by omega))
  have g2 : ∀ j, j < 4 → (cold ir plan).pure.get! ((pushTableU32LE cs.pure plan.blocks[i]!.startPc).size + j) =
      (pushTableU32LE (pushTableU32LE cs.pure plan.blocks[i]!.startPc) plan.blocks[i]!.blockMaxCu).get! ((pushTableU32LE cs.pure plan.blocks[i]!.startPc).size + j) :=
    fun j hj => pp.2 _ (by omega)
  have r1 := X.img.word S (t0 := cs.pure) (by omega) g1
  have r2 := X.img.word S (t0 := pushTableU32LE cs.pure plan.blocks[i]!.startPc) (by omega) g2
  have u32 : ∀ v : UInt32, v.toBitVec = BitVec.ofNat 32 v.toNat := fun v => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt v.toNat_lt).symm
  have hcode := X.img.code
  obtain ⟨k2, u, r3, hh⟩ := pure_exit X L (idx := cs.pureN.toNat) rfl G.wf hq x1 w1 z1 y1 (by omega) (by omega) hA (by have := cs.pureN.toNat_lt; omega)
    (by rw [r1, u32, hpc])
    (by rw [show base + BitVec.ofNat 64 (bt.bytes.size + cs.pure.size) + 4#64 = base + BitVec.ofNat 64 (bt.bytes.size + (pushTableU32LE cs.pure plan.blocks[i]!.startPc).size) from by
          rw [hz1, BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.add_assoc], r2, u32])
    (by rw [hA', hcode]; dsimp only; omega) (by rw [hA', hcode]; dsimp only; omega)
  have hO := observed_ooc hh e1 e2
  refine .inl ⟨_, vm, X64ProgramSim.Fated.of_doomed hd, _, (u, m.2), ?_, stepN_oracle H m.2 (run.trans r3), by decide, hO⟩
  rcases Nat.eq_zero_or_pos (k + k2) with h0 | h0
  · have := run.trans r3
    rw [h0] at this
    cases this
    exact absurd hO (live_not_halted A.live)
  · exact h0

theorem broke_pure (X : Setting ir plan H base fb) {i : Nat} (hi : i < plan.blocks.size) (P : PureBlock ir plan i) (h2 : 1 < plan.blocks[i]!.blockMaxCu.toNat) :
    Broke ir plan H base sp ra fb i := (failed_pure X hi P h2).mono fun h => h.2

end

#trjitt_verify_axioms pure_exit
#trjitt_verify_axioms failed_unit
#trjitt_verify_axioms failed_pure

end Trjitt.Backend.Arm64ProgramSim
