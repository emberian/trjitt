import Trjitt.Backend.Arm64Rel

/-!
# Host code of the ARM64 fast-frame accesses

Loads and stores through the pinned frame register, for every width, offset and addressing form
the emitter selects: unscaled, scaled, and an address formed in the scratch register.
-/

namespace Trjitt.Backend.Arm64FrameHost

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.BitVecBridges hiding uint64_toUInt32_toBitVec
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64Rel (read_mem_bytes_of_mem_eq)
open Trjitt.Backend.Arm64IsaLemmas (xCu xTmp1 xTmp2 xTmp3 xFrameTop sbpfGpr_ne_31 sbpfGpr_ne_xTmp1
  sbpfGpr_ne_xTmp2 sbpfGpr_ne_xCu sbpfGpr_inj)

/-! ## Address arithmetic -/

theorem imm9_ofInt (v : Int) (h0 : -256 ≤ v) (h1 : v ≤ 255) :
    signExtend 64 (BitVec.ofInt 9 v) = BitVec.ofInt 64 v := by
  trjitt_bv_arith

theorem sub12_ofInt (x : BitVec 64) (v : Int) (h0 : -4095 ≤ v) (h1 : v < 0) :
    x - zeroExtend 64 (BitVec.ofNat 12 (-v).toNat) = x + BitVec.ofInt 64 v := by
  trjitt_bv_arith

theorem add12_ofInt (x : BitVec 64) (v : Int) (h0 : 0 ≤ v) (h1 : v ≤ 4095) :
    x + zeroExtend 64 (BitVec.ofNat 12 v.toNat) = x + BitVec.ofInt 64 v := by
  trjitt_bv_arith

/-- Byte offset of a scaled 12-bit immediate. -/
def scaledOff (mw : MemWidth) (imm : BitVec 12) : BitVec 64 :=
  zeroExtend 64 imm <<< (match mw with | .b1 => 0 | .b2 => 1 | .b4 => 2 | .b8 => 3)

theorem scaledOff_zero (mw : MemWidth) : scaledOff mw 0#12 = 0#64 := by cases mw <;> decide

theorem scaledOff_ofNat (mw : MemWidth) (d : Nat) (ha : d % memWidthScale mw = 0)
    (hlt : d / memWidthScale mw < 4096) :
    scaledOff mw (BitVec.ofNat 12 (d / memWidthScale mw)) = BitVec.ofNat 64 d := by
  apply BitVec.eq_of_toNat_eq
  cases mw <;>
    (simp only [memWidthScale, scaledOff] at ha hlt ⊢
     simp only [zeroExtend_eq_setWidth, toNat_shiftLeft, toNat_setWidth, toNat_ofNat,
       Nat.shiftLeft_eq]
     omega)

/-! ## One memory word -/

theorem word_ldur (mw : MemWidth) {rt rn : BitVec 5} (imm : BitVec 9) (ht : rt ≠ 31#5)
    (hn : rn ≠ 31#5) : WordSpec (encodeLdurWidth mw rt rn imm) rt
      (fun s => setWidth 64 (read_mem_bytes mw.bytes.toNat (r (.GPR rn) s + signExtend 64 imm) s)) :=
  .of_step fun addr => stepSpec_ldurWidth _ addr mw rt rn imm ht hn

theorem word_ldr (mw : MemWidth) {rt rn : BitVec 5} (imm : BitVec 12) (ht : rt ≠ 31#5)
    (hn : rn ≠ 31#5) : WordSpec (encodeLoadWidth mw rt rn imm) rt
      (fun s => setWidth 64 (read_mem_bytes mw.bytes.toNat (r (.GPR rn) s + scaledOff mw imm) s)) :=
  .of_step fun addr => stepSpec_loadWidth _ addr mw rt rn imm ht hn

/-- A register as a store operand: number 31 is the zero register. -/
def storeReg (rt : BitVec 5) (s : ArmState) : BitVec 64 :=
  if rt = 31#5 then 0#64 else r (.GPR rt) s

/-- Executing `op` stores the low `mw` bytes of `rt` at `rn + d` and advances the pc. -/
def StoreSpec (op : BitVec 32) (mw : MemWidth) (rt rn : BitVec 5) (d : BitVec 64) : Prop :=
  ∀ (addr : BitVec 64) (s : ArmState), r .ERR s = .None → r .PC s = addr →
    fetch_inst addr s = some op →
    stepi_arm64_ext s = w .PC (addr + 4#64) (write_mem_bytes mw.bytes.toNat (r (.GPR rn) s + d)
      (setWidth (mw.bytes.toNat * 8) (storeReg rt s)) s)

theorem store_stur (mw : MemWidth) {rt rn : BitVec 5} (imm : BitVec 9) (hn : rn ≠ 31#5) :
    StoreSpec (encodeSturWidth mw rt rn imm) mw rt rn (signExtend 64 imm) := by
  by_cases ht : rt = 31#5
  · subst ht
    cases mw <;> intro addr s he hp hf
    · rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ he hp hf (decode_encodeSturb 31#5 rn imm)]
      change write_pc (read_pc s + 4#64)
        (LDST.reg_imm_operation _ 0#1 false false false 8 (some 32) rn 31#5 (signExtend 64 imm) s (by decide)) = _
      dsimp only [LDST.reg_imm_operation, ldst_read]
      simp only [hn, ne_eq, Bool.false_eq_true, false_and, ↓reduceIte, read_gpr, read_gpr_zr,
        read_pc, write_pc, hp, storeReg]
      rfl
    · rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ he hp hf (decode_encodeSturh 31#5 rn imm)]
      change write_pc (read_pc s + 4#64)
        (LDST.reg_imm_operation _ 0#1 false false false 16 (some 32) rn 31#5 (signExtend 64 imm) s (by decide)) = _
      dsimp only [LDST.reg_imm_operation, ldst_read]
      simp only [hn, ne_eq, Bool.false_eq_true, false_and, ↓reduceIte, read_gpr, read_gpr_zr,
        read_pc, write_pc, hp, storeReg]
      rfl
    · rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ he hp hf (decode_encodeStur32 31#5 rn imm)]
      change write_pc (read_pc s + 4#64)
        (LDST.reg_imm_operation _ 0#1 false false false 32 (some 32) rn 31#5 (signExtend 64 imm) s (by decide)) = _
      dsimp only [LDST.reg_imm_operation, ldst_read]
      simp only [hn, ne_eq, Bool.false_eq_true, false_and, ↓reduceIte, read_gpr, read_gpr_zr,
        read_pc, write_pc, hp, storeReg]
      rfl
    · exact stepi_ext_encodeStur64_zr s addr rn imm hn he hp hf
  · intro addr s he hp hf
    have h := ((stepSpec_sturWidth (fun _ => 1) 1 addr mw rt rn imm ht hn).sound s he
      ⟨hp, hf, fun _ h => absurd h (by decide)⟩).2.2
    unfold storeReg
    rw [ite_eq_right ht]
    exact h

theorem store_str (mw : MemWidth) {rt rn : BitVec 5} (imm : BitVec 12) (hn : rn ≠ 31#5) :
    StoreSpec (encodeStoreWidth mw rt rn imm) mw rt rn (scaledOff mw imm) := by
  by_cases ht : rt = 31#5
  · subst ht
    cases mw <;> intro addr s he hp hf
    · rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ he hp hf (decode_encodeStrb 31#5 rn imm)]
      change write_pc (read_pc s + 4#64)
        (LDST.reg_imm_operation _ 0#1 false false false 8 (some 32) rn 31#5 ((zeroExtend 64 imm) <<< 0) s _) = _
      dsimp only [LDST.reg_imm_operation, ldst_read]
      simp only [hn, ne_eq, Bool.false_eq_true, false_and, ↓reduceIte, read_gpr, read_gpr_zr,
        read_pc, write_pc, hp, storeReg]
      rfl
    · rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ he hp hf (decode_encodeStrh 31#5 rn imm)]
      change write_pc (read_pc s + 4#64)
        (LDST.reg_imm_operation _ 0#1 false false false 16 (some 32) rn 31#5 ((zeroExtend 64 imm) <<< 1) s _) = _
      dsimp only [LDST.reg_imm_operation, ldst_read]
      simp only [hn, ne_eq, Bool.false_eq_true, false_and, ↓reduceIte, read_gpr, read_gpr_zr,
        read_pc, write_pc, hp, storeReg]
      rfl
    · rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ he hp hf (decode_encodeStr32 31#5 rn imm)]
      change write_pc (read_pc s + 4#64)
        (LDST.reg_imm_operation _ 0#1 false false false 32 (some 32) rn 31#5 ((zeroExtend 64 imm) <<< 2) s _) = _
      dsimp only [LDST.reg_imm_operation, ldst_read]
      simp only [hn, ne_eq, Bool.false_eq_true, false_and, ↓reduceIte, read_gpr, read_gpr_zr,
        read_pc, write_pc, hp, storeReg]
      rfl
    · rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ he hp hf (decode_encodeStr64 31#5 rn imm)]
      change write_pc (read_pc s + 4#64)
        (LDST.reg_imm_operation _ 0#1 false false false 64 (some 64) rn 31#5 ((zeroExtend 64 imm) <<< 3) s _) = _
      dsimp only [LDST.reg_imm_operation, ldst_read]
      simp only [hn, ne_eq, Bool.false_eq_true, false_and, ↓reduceIte, read_gpr, read_gpr_zr,
        read_pc, write_pc, hp, storeReg]
      rfl
  · intro addr s he hp hf
    have h := ((stepSpec_storeWidth (fun _ => 1) 1 addr mw rt rn imm ht hn).sound s he
      ⟨hp, hf, fun _ h => absurd h (by decide)⟩).2.2
    unfold storeReg
    rw [ite_eq_right ht]
    exact h

/-! ## Loads -/

section Host
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i : Nat} {s : ArmState}

local notation "img" => applyArm64Fixups cb offs

theorem HostRun.mem {m : UInt32} {t : ArmState} {im : ByteArray} {b' : CodeBuf} {j : Nat}
    (h : HostRun base im m s b' j t) (n : Nat) (a : BitVec 64) :
    read_mem_bytes n a t = read_mem_bytes n a s :=
  read_mem_bytes_of_mem_eq h.frame.mem_eq_of_pure n a

/-- `LDR` through an address formed by an earlier word. -/
theorem load_after {dst : Reg} (hd : dst.toNat < 10) {mw : MemWidth} {rn : BitVec 5}
    (hn : rn ≠ 31#5) {m : UInt32} {t : ArmState} {b₁ : CodeBuf} {j : Nat} {A : BitVec 64}
    {v : UInt64} (hr : HostRun base img m s b₁ j t) (hk : Keeps m (· ≠ dst.toNat))
    (hA : r (.GPR rn) t = A)
    (hv : setWidth 64 (read_mem_bytes mw.bytes.toNat A s) = v.toBitVec)
    (ext : CodeBufExtends (b₁.emitArm64Word (encodeLoadWidth mw (gprOf dst) rn 0#12)) cb) :
    AluHost base img dst s (b₁.emitArm64Word (encodeLoadWidth mw (gprOf dst) rn 0#12)) (j + 1) v := by
  obtain ⟨t', hr', ht'⟩ := run_word (word_ldr mw 0#12 (sbpfGpr_ne_31 (by omega)) hn) hr.here ext
  refine ⟨_, t', hr.trans hr', hk.or (keeps_dst (by omega) (by omega)), ht'.trans ?_⟩
  rw [hA, scaledOff_zero, BitVec.add_zero, HostRun.mem hr]
  exact hv

/-- **A fast-frame load at a signed displacement**, all four addressing forms. -/
theorem loadSigned_host {dst : Reg} (hd : dst.toNat < 10) {mw : MemWidth} {v : Int16}
    {x : UInt64} (h : Here base img b i s)
    (hv : setWidth 64 (read_mem_bytes mw.bytes.toNat
      (r (.GPR xFrameTop) s + BitVec.ofInt 64 v.toInt) s) = x.toBitVec)
    (ext : CodeBufExtends (emitFastFrameLoadToBuf b mw dst v) cb) :
    AluHost base img dst s (emitFastFrameLoadToBuf b mw dst v)
      (i + measureFastFrameLoadWords v) x := by
  have h1 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  have ht1 : xTmp1 ≠ 31#5 := by decide
  have hft : xFrameTop ≠ 31#5 := by decide
  unfold emitFastFrameLoadToBuf at ext ⊢; unfold measureFastFrameLoadWords; dsimp only at ext ⊢
  split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at c0
    exact alu_word hd (word_ldur mw _ h1 hft) h ext (by rw [imm9_ofInt _ c0.1 c0.2]; exact hv)
  split at ext <;> rename_i c1 <;> simp only [c1, ↓reduceIte, Bool.false_eq_true]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
    obtain ⟨t, hr, ht⟩ := run_word (.of_step fun _ => stepSpec_subImm64 _ _ xTmp1 xFrameTop
      (BitVec.ofNat 12 (-v.toInt).toNat) ht1) h ((CodeBufExtends.emitArm64Word _ _).trans ext)
    exact load_after hd ht1 hr (keeps_tmp1 _)
      (ht.trans (sub12_ofInt _ _ c1.1 (by omega))) hv ext
  split at ext <;> rename_i c2 <;> simp only [c2, ↓reduceIte, Bool.false_eq_true]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at c2
    obtain ⟨t, hr, ht⟩ := run_word (.of_step fun _ => stepSpec_addImm64 _ _ xTmp1 xFrameTop
      (BitVec.ofNat 12 v.toInt.toNat) ht1) h ((CodeBufExtends.emitArm64Word _ _).trans ext)
    exact load_after hd ht1 hr (keeps_tmp1 _)
      (ht.trans (add12_ofInt _ _ (by omega) c2.2)) hv ext
  · have e2 := (CodeBufExtends.emitArm64Word _ _).trans ext
    obtain ⟨t, hr, ht⟩ := run_mov ht1 (sextInt64 v.toInt) h ((CodeBufExtends.emitArm64Word _ _).trans e2)
    obtain ⟨t', hr', ht'⟩ := run_word (.of_step fun _ => stepSpec_addReg64 _ _ xTmp1 xFrameTop
      xTmp1 ht1 hft ht1) hr.here e2
    exact (load_after hd ht1 (hr.trans hr') ((keeps_tmp1 _).or (keeps_tmp1 _))
      (ht'.trans (by rw [ht, hr.frame.gpr xFrameTop (by decide)]; rfl)) hv ext).cast (by omega)

/-- **A load at a scaled displacement** from the frame register or a window register. -/
theorem loadScaled_host {dst : Reg} (hd : dst.toNat < 10) {rn : BitVec 5} (hft : rn ≠ 31#5) (hne : gprOf dst ≠ rn) {mw : MemWidth} {d : Nat}
    {x : UInt64} (h : Here base img b i s)
    (hv : setWidth 64 (read_mem_bytes mw.bytes.toNat
      (r (.GPR rn) s + BitVec.ofNat 64 d) s) = x.toBitVec)
    (ext : CodeBufExtends (emitFastWinLoadToBuf b rn mw (gprOf dst) d) cb) :
    AluHost base img dst s (emitFastWinLoadToBuf b rn mw (gprOf dst) d)
      (i + measureFastWinAccessWords mw d) x := by
  have h1 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  have hk := keeps_dst (dst := dst) (by omega) (by omega)
  unfold emitFastWinLoadToBuf at ext ⊢; unfold measureFastWinAccessWords; dsimp only at ext ⊢
  simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at ext ⊢
  split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c0
    exact alu_word hd (word_ldr mw _ h1 hft) h ext (by rw [scaledOff_ofNat mw d c0.1 c0.2]; exact hv)
  split at ext <;> rename_i cu <;> simp only [cu, ↓reduceIte]
  · exact alu_word hd (word_ldur mw _ h1 hft) h ext (by rw [Arm64CoreSpecs.imm9_ofNat d cu]; exact hv)
  split at ext <;> rename_i c1 <;> simp only [c1, ↓reduceIte]
  · obtain ⟨t, hr, ht⟩ := run_word (.of_step fun _ => stepSpec_addImm64 _ _ (gprOf dst) rn
      (BitVec.ofNat 12 d) h1) h ((CodeBufExtends.emitArm64Word _ _).trans ext)
    refine load_after hd h1 hr hk (ht.trans ?_) hv ext
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [zeroExtend_eq_setWidth, toNat_setWidth, toNat_ofNat]
    omega
  · have e2 := (CodeBufExtends.emitArm64Word _ _).trans ext
    obtain ⟨t, hr, ht⟩ := run_mov h1 (UInt64.ofNat d) h ((CodeBufExtends.emitArm64Word _ _).trans e2)
    obtain ⟨t', hr', ht'⟩ := run_word (.of_step fun _ => stepSpec_addReg64 _ _ (gprOf dst) rn
      (gprOf dst) h1 hft h1) hr.here e2
    exact (load_after hd h1 (hr.trans hr') (hk.or hk)
      (ht'.trans (by rw [ht, hr.frame.gpr rn (regBit_disj_of_ne hne)]; rfl)) hv ext).cast
      (by omega)

/-! ## Stores -/

/-- Host code that forms an address in scratch registers and then stores `n` bytes at `A`. -/
def StoreHost (base : BitVec 64) (im : ByteArray) (s : ArmState) (j : Nat) (n : Nat)
    (A : BitVec 64) (bits : BitVec (n * 8)) : Prop :=
  ∃ (m : UInt32) (k : Nat) (t : ArmState), StepN arm64HostMachine k s t ∧
    Arm64Frame defaultZoneMap m 0 s t ∧ Keeps m (fun _ => True) ∧
    StepN arm64HostMachine 1 t (w .PC (wordAddr base j) (write_mem_bytes n A bits t)) ∧
    AtWord base im j (w .PC (wordAddr base j) (write_mem_bytes n A bits t))

theorem store_after {op : BitVec 32} {mw : MemWidth} {rt rn : BitVec 5} {d A x : BitVec 64}
    (spec : StoreSpec op mw rt rn d) {m : UInt32} {t : ArmState} {b₁ : CodeBuf} {j : Nat}
    (hr : HostRun base img m s b₁ j t) (hk : Keeps m (fun _ => True))
    (hA : r (.GPR rn) t + d = A) (hx : storeReg rt t = x)
    (ext : CodeBufExtends (b₁.emitArm64Word op) cb) :
    StoreHost base img s (j + 1) mw.bytes.toNat A (setWidth (mw.bytes.toNat * 8) x) := by
  obtain ⟨k, hrun⟩ := hr.run
  have h := spec _ t hr.here.err hr.here.at'.2
    (fetch_emitted_word hr.here.wf hr.here.pos ext hr.here.at'.1)
  rw [hA, hx, wordAddr_succ] at h
  refine ⟨m, k, t, hrun, hr.frame, hk, ?_, ?_, r_of_w_same⟩
  · rw [← h]; exact stepN_arm64HostMachine_of_runSteps 1 t
  · refine loadedArm64_of_program_eq hr.here.at'.1 ?_
    rw [w_program, write_mem_bytes_program]

theorem StoreHost.prepend {m : UInt32} {t : ArmState} {b₁ : CodeBuf} {p j n : Nat}
    {im : ByteArray} {A : BitVec 64} {bits : BitVec (n * 8)} (hr : HostRun base im m s b₁ p t)
    (hk : Keeps m (fun _ => True)) (h : StoreHost base im t j n A bits) :
    StoreHost base im s j n A bits := by
  obtain ⟨k, hrun⟩ := hr.run
  obtain ⟨m₂, k₂, u, r₂, f₂, hk₂, h1, h2⟩ := h
  exact ⟨_, k + k₂, u, hrun.trans r₂, hr.frame.trans f₂, hk.or hk₂, h1, h2⟩

theorem StoreHost.cast {im : ByteArray} {j j' n : Nat} {A : BitVec 64} {bits : BitVec (n * 8)}
    (hj : j = j') (h : StoreHost base im s j n A bits) : StoreHost base im s j' n A bits := hj ▸ h

/-- The store operand is not the scratch address register, so forming the address keeps it. -/
theorem storeReg_frame {rt : BitVec 5} {m : UInt32} {t : ArmState}
    (hf : Arm64Frame defaultZoneMap m 0 s t) (hm : Spares m rt) : storeReg rt t = storeReg rt s := by
  unfold storeReg
  split
  · rfl
  · exact hf.gpr rt hm

/-- The body shared by the register and immediate frame stores. -/
def storeSigned (b : CodeBuf) (mw : MemWidth) (rt : BitVec 5) (off : Int16) : CodeBuf :=
  let v := off.toInt
  if -256 ≤ v && v ≤ 255 then
    b.emitArm64Word (encodeSturWidth mw rt xFrameTop (BitVec.ofInt 9 v))
  else if -4095 ≤ v && v < -256 then
    (b.emitArm64Word (encodeSubImm64 xTmp1 xFrameTop (BitVec.ofNat 12 (-v).toNat))).emitArm64Word
      (encodeStoreWidth mw rt xTmp1 0#12)
  else if 256 ≤ v && v ≤ 4095 then
    (b.emitArm64Word (encodeAddImm64 xTmp1 xFrameTop (BitVec.ofNat 12 v.toNat))).emitArm64Word
      (encodeStoreWidth mw rt xTmp1 0#12)
  else
    ((emitMovImm64ToBuf b xTmp1 (sextInt64 v)).emitArm64Word
      (encodeAddReg64 xTmp1 xFrameTop xTmp1)).emitArm64Word (encodeStoreWidth mw rt xTmp1 0#12)

theorem ext_storeSigned (b : CodeBuf) (mw : MemWidth) (rt : BitVec 5) (v : Int16) :
    CodeBufExtends b (storeSigned b mw rt v) := by
  unfold storeSigned
  dsimp only
  repeat' split
  all_goals first
    | exact CodeBufExtends.emitArm64Word _ _
    | exact (CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _)
    | exact ((ext_mov _ _ _).trans (CodeBufExtends.emitArm64Word _ _)).trans
        (CodeBufExtends.emitArm64Word _ _)

theorem ext_storeScaled (b : CodeBuf) (rn : BitVec 5) (mw : MemWidth) (rt : BitVec 5) (d : Nat) :
    CodeBufExtends b (emitFastWinStoreRegToBuf b rn mw rt d) := by
  unfold emitFastWinStoreRegToBuf
  dsimp only
  repeat' split
  all_goals first
    | exact CodeBufExtends.emitArm64Word _ _
    | exact (CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _)
    | exact ((ext_mov _ _ _).trans (CodeBufExtends.emitArm64Word _ _)).trans
        (CodeBufExtends.emitArm64Word _ _)

/-- **A fast-frame store at a signed displacement**, all four addressing forms. -/
theorem storeSigned_host {mw : MemWidth} {rt : BitVec 5} (hne : rt ≠ xTmp1) {v : Int16}
    (h : Here base img b i s) (ext : CodeBufExtends (storeSigned b mw rt v) cb) :
    StoreHost base img s (i + measureFastFrameLoadWords v) mw.bytes.toNat
      (r (.GPR xFrameTop) s + BitVec.ofInt 64 v.toInt)
      (setWidth (mw.bytes.toNat * 8) (storeReg rt s)) := by
  have ht1 : xTmp1 ≠ 31#5 := by decide
  have hft : xFrameTop ≠ 31#5 := by decide
  have hsp : Spares (regBit xTmp1.toNat) rt := spares_regBit hne.symm
  unfold storeSigned at ext; unfold measureFastFrameLoadWords; dsimp only at ext ⊢
  split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at c0
    exact store_after (store_stur mw _ hft) (.refl h) (keeps_zero _)
      (by rw [imm9_ofInt _ c0.1 c0.2]) rfl ext
  split at ext <;> rename_i c1 <;> simp only [c1, ↓reduceIte, Bool.false_eq_true]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
    obtain ⟨t, hr, ht⟩ := run_word (.of_step fun _ => stepSpec_subImm64 _ _ xTmp1 xFrameTop
      (BitVec.ofNat 12 (-v.toInt).toNat) ht1) h ((CodeBufExtends.emitArm64Word _ _).trans ext)
    exact store_after (store_str mw _ ht1) hr (keeps_tmp1 _)
      (by rw [scaledOff_zero, BitVec.add_zero, ht, sub12_ofInt _ _ c1.1 (by omega)])
      (storeReg_frame hr.frame hsp) ext
  split at ext <;> rename_i c2 <;> simp only [c2, ↓reduceIte, Bool.false_eq_true]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at c2
    obtain ⟨t, hr, ht⟩ := run_word (.of_step fun _ => stepSpec_addImm64 _ _ xTmp1 xFrameTop
      (BitVec.ofNat 12 v.toInt.toNat) ht1) h ((CodeBufExtends.emitArm64Word _ _).trans ext)
    exact store_after (store_str mw _ ht1) hr (keeps_tmp1 _)
      (by rw [scaledOff_zero, BitVec.add_zero, ht, add12_ofInt _ _ (by omega) c2.2])
      (storeReg_frame hr.frame hsp) ext
  · have e2 := (CodeBufExtends.emitArm64Word _ _).trans ext
    obtain ⟨t, hr, ht⟩ := run_mov ht1 (sextInt64 v.toInt) h ((CodeBufExtends.emitArm64Word _ _).trans e2)
    obtain ⟨t', hr', ht'⟩ := run_word (.of_step fun _ => stepSpec_addReg64 _ _ xTmp1 xFrameTop
      xTmp1 ht1 hft ht1) hr.here e2
    exact (store_after (store_str mw _ ht1) (hr.trans hr') ((keeps_tmp1 _).or (keeps_tmp1 _))
      (by rw [scaledOff_zero, BitVec.add_zero, ht', ht, hr.frame.gpr xFrameTop (by decide)]; rfl)
      (storeReg_frame (hr.trans hr').frame (spares_or hsp hsp)) ext).cast (by omega)

/-- **A store at a scaled displacement** from the frame register or a window register. -/
theorem storeScaled_host {rn : BitVec 5} (hft : rn ≠ 31#5) (hr1 : rn ≠ xTmp1) {mw : MemWidth} {rt : BitVec 5} (hne : rt ≠ xTmp1) {d : Nat}
    (h : Here base img b i s)
    (ext : CodeBufExtends (emitFastWinStoreRegToBuf b rn mw rt d) cb) :
    StoreHost base img s (i + measureFastWinAccessWords mw d) mw.bytes.toNat
      (r (.GPR rn) s + BitVec.ofNat 64 d)
      (setWidth (mw.bytes.toNat * 8) (storeReg rt s)) := by
  have ht1 : xTmp1 ≠ 31#5 := by decide
  have hsp : Spares (regBit xTmp1.toNat) rt := spares_regBit hne.symm
  unfold emitFastWinStoreRegToBuf at ext; unfold measureFastWinAccessWords; dsimp only at ext ⊢
  split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c0
    exact store_after (store_str mw _ hft) (.refl h) (keeps_zero _)
      (by rw [scaledOff_ofNat mw d c0.1 c0.2]) rfl ext
  split at ext <;> rename_i cu <;> simp only [cu, ↓reduceIte]
  · exact store_after (store_stur mw _ hft) (.refl h) (keeps_zero _)
      (by rw [Arm64CoreSpecs.imm9_ofNat d cu]) rfl ext
  split at ext <;> rename_i c1 <;> simp only [c1, ↓reduceIte]
  · obtain ⟨t, hr, ht⟩ := run_word (.of_step fun _ => stepSpec_addImm64 _ _ xTmp1 rn
      (BitVec.ofNat 12 d) ht1) h ((CodeBufExtends.emitArm64Word _ _).trans ext)
    refine store_after (store_str mw _ ht1) hr (keeps_tmp1 _) ?_
      (storeReg_frame hr.frame hsp) ext
    rw [scaledOff_zero, BitVec.add_zero, ht]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [zeroExtend_eq_setWidth, toNat_setWidth, toNat_ofNat]
    omega
  · have e2 := (CodeBufExtends.emitArm64Word _ _).trans ext
    obtain ⟨t, hr, ht⟩ := run_mov ht1 (UInt64.ofNat d) h ((CodeBufExtends.emitArm64Word _ _).trans e2)
    obtain ⟨t', hr', ht'⟩ := run_word (.of_step fun _ => stepSpec_addReg64 _ _ xTmp1 rn
      xTmp1 ht1 hft ht1) hr.here e2
    exact (store_after (store_str mw _ ht1) (hr.trans hr') ((keeps_tmp1 _).or (keeps_tmp1 _))
      (by rw [scaledOff_zero, BitVec.add_zero, ht', ht, hr.frame.gpr rn (regBit_disj_of_ne hr1.symm)]; rfl)
      (storeReg_frame (hr.trans hr').frame (spares_or hsp hsp)) ext).cast (by omega)

end Host

#trjitt_verify_axioms store_stur
#trjitt_verify_axioms store_str
#trjitt_verify_axioms loadSigned_host
#trjitt_verify_axioms loadScaled_host
#trjitt_verify_axioms storeSigned_host
#trjitt_verify_axioms storeScaled_host

end Trjitt.Backend.Arm64FrameHost
