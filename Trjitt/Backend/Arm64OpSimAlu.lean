import Trjitt.Backend.Arm64PlanDefs
import Trjitt.Backend.Arm64SliceSim
import Trjitt.Backend.Arm64ByteOrder
import Trjitt.Ir.OperandWf

/-!
# ARM64 simulation of the ALU family

`AluHost` is the host half of an ALU op: from the first word of the op's code to the word after
its last, `dst` receives the value, and only scratch registers and `dst` change. It says nothing
about a guest step, so the same facts serve a standalone ALU slot and the first half of a
`fusedCmpBranch`.

Register facts come from the operand contract of verified programs (`OperandWf`): an ALU slot
writes `r0..r9`, so no theorem here assumes anything about `r10`.
-/

namespace Trjitt.Backend.Arm64OpSimAlu

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit
open Trjitt.Backend.BitVecBridges hiding uint64_toUInt32_toBitVec
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64ByteOrder
open Trjitt.Backend.Arm64IsaLemmas (xCu xTmp1 xTmp2 xTmp3 xFrameTop sbpfGpr_ne_31 sbpfGpr_ne_xTmp1
  sbpfGpr_ne_xTmp2 sbpfGpr_ne_xCu sbpfGpr_inj)

/-! ## One word that writes one register -/

/-- Executing the word `op` writes `f s` to `rd` and changes nothing else but the pc. -/
def WordSpec (op : BitVec 32) (rd : BitVec 5) (f : ArmState → BitVec 64) : Prop :=
  ∀ (addr : BitVec 64) (s : ArmState), r .ERR s = .None → r .PC s = addr →
    fetch_inst addr s = some op →
    Arm64Frame defaultZoneMap (regBit rd.toNat) 0 s (stepi_arm64_ext s) ∧
    r .PC (stepi_arm64_ext s) = addr + 4#64 ∧ r (.GPR rd) (stepi_arm64_ext s) = f s

theorem WordSpec.of_step {op : BitVec 32} {rd : BitVec 5} {f : ArmState → BitVec 64}
    (h : ∀ addr, Arm64StepSpec stepi_arm64_ext defaultZoneMap 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some op)
      (fun s s' => r .PC s' = addr + 4#64 ∧ r (.GPR rd) s' = f s)) : WordSpec op rd f :=
  fun addr s he hp hf => (h addr).sound s he ⟨hp, hf⟩

theorem WordSpec.of_pcOuter {op : BitVec 32} {rd : BitVec 5} {f : ArmState → BitVec 64}
    (hrd : rd ≠ 31#5)
    (h : ∀ (addr : BitVec 64) (s : ArmState), r .ERR s = .None → r .PC s = addr →
      fetch_inst addr s = some op →
      stepi_arm64_ext s = w .PC (addr + 4#64) (w (.GPR rd) (f s) s)) : WordSpec op rd f := by
  intro addr s he hp hf
  rw [h addr s he hp hf]
  refine ⟨arm64Frame_w_pc_w_gpr _ rd hrd _ _ he, r_of_w_same, ?_⟩
  rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem WordSpec.of_gprOuter {op : BitVec 32} {rd : BitVec 5} {f : ArmState → BitVec 64}
    (hrd : rd ≠ 31#5)
    (h : ∀ (addr : BitVec 64) (s : ArmState), r .ERR s = .None → r .PC s = addr →
      fetch_inst addr s = some op →
      stepi_arm64_ext s = w (.GPR rd) (f s) (w .PC (addr + 4#64) s)) : WordSpec op rd f := by
  intro addr s he hp hf
  rw [h addr s he hp hf]
  refine ⟨arm64Frame_w_gpr_w_pc _ rd hrd _ _ he, ?_, r_of_w_same⟩
  rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

set_option hygiene false in
/-- `stepi_arm64_ext` on a word upstream LNSym implements, from its decoding. -/
macro "native_step " d:term : tactic => `(tactic|
  exact stepi_ext_eq_stepi_of_decode he hp hf $d
    ⟨by simp [IsLnsymNativeInst], trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h <;> simp))

section Words
variable {rd rn rm : BitVec 5}

theorem word_mul64 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeMul64 rd rn rm) rd (fun s => r (.GPR rn) s * r (.GPR rm) s) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← stepi_encodeMul64 s addr rd rn rm hd hn hm he hp hf]
    native_step (decode_encodeMadd64 rd rn rm 31#5)

theorem word_and64 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeAndReg64 rd rn rm) rd (fun s => r (.GPR rn) s &&& r (.GPR rm) s) :=
  .of_gprOuter hd fun addr s he hp hf => by
    rw [← stepi_encodeAndReg64 s addr rd rn rm hd hn hm he hp hf]
    native_step (decode_encodeAndReg64 rd rn rm 0#2 0#6)

theorem word_lslv64 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeLslv64 rd rn rm) rd
      (fun s => r (.GPR rn) s <<< ((r (.GPR rm) s).toNat % 64)) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← stepi_encodeLslv64 s addr rd rn rm hd hn hm he hp hf]
    native_step (decode_encodeLslv64 rd rn rm)

theorem word_lsrv64 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeLsrv64 rd rn rm) rd
      (fun s => r (.GPR rn) s >>> ((r (.GPR rm) s).toNat % 64)) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← stepi_encodeLsrv64 s addr rd rn rm hd hn hm he hp hf]
    native_step (decode_encodeLsrv64 rd rn rm)

theorem word_asrv64 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeAsrv64 rd rn rm) rd
      (fun s => BitVec.sshiftRight (r (.GPR rn) s) ((r (.GPR rm) s).toNat % 64)) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← stepi_encodeAsrv64 s addr rd rn rm hd hn hm he hp hf]
    native_step (decode_encodeAsrv64 rd rn rm)

theorem word_neg64 (hd : rd ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeNeg64 rd rm) rd (fun s => 0#64 - r (.GPR rm) s) :=
  .of_gprOuter hd fun addr s he hp hf => by
    rw [← stepi_encodeNegReg64 s addr rd rm hd hm he hp hf]
    native_step (decode_encodeSubReg64 rd 31#5 rm 0#2 0#6)

theorem word_lslImm64 (sh : Nat) (h1 : 1 ≤ sh) (h2 : sh < 64) (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) :
    WordSpec (encodeLslImm64 rd rn sh) rd (fun s => r (.GPR rn) s <<< sh) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← stepi_encodeLslImm64 s addr rd rn sh h1 h2 hd hn he hp hf]
    native_step (decode_encodeUbfm64 rd rn (BitVec.ofNat 6 ((64 - sh) % 64)) (BitVec.ofNat 6 (63 - sh)))

theorem word_lsrImm64 (sh : BitVec 6) (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) :
    WordSpec (encodeLsrImm64 rd rn sh) rd (fun s => r (.GPR rn) s >>> sh.toNat) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← stepi_encodeLsrImm64 s addr rd rn sh hd hn he hp hf]
    native_step (decode_encodeUbfm64 rd rn sh 63#6)

theorem word_asrImm64 (sh : BitVec 6) (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) :
    WordSpec (encodeAsrImm64 rd rn sh) rd
      (fun s => BitVec.sshiftRight (r (.GPR rn) s) sh.toNat) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← stepi_encodeAsrImm64 s addr rd rn sh hd hn he hp hf]
    native_step (decode_encodeSbfm64 rd rn sh 63#6)

theorem word_umulh64 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeUmulh64 rd rn rm) rd
      (fun s => BitVec.ofNat 64 ((r (.GPR rn) s).toNat * (r (.GPR rm) s).toNat / 2 ^ 64)) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← stepi_arm64_encodeUmulh64 s addr rd rn rm hd hn hm he hp hf]
    exact stepi_arm64_ext_eq_arm64 s addr _ _ he hp hf (decode_encodeUmulh64 rd rn rm)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h <;> simp)

theorem word_smulh64 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeSmulh64 rd rn rm) rd
      (fun s => BitVec.ofInt 64 ((r (.GPR rn) s).toInt * (r (.GPR rm) s).toInt / (2 ^ 64 : Int))) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ he hp hf (decode_encodeSmulh64 rd rn rm)]
    simp [exec_inst_arm64_ext, read_gpr_zr, read_gpr, write_gpr_zr, write_gpr, hd, hn, hm,
      write_pc, read_pc, hp]

theorem word_addReg32 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeAddReg32 rd rn rm) rd
      (fun s => setWidth 64 (setWidth 32 (r (.GPR rn) s) + setWidth 32 (r (.GPR rm) s))) :=
  .of_gprOuter hd fun addr s he hp hf => by
    rw [← Arm64IsaLemmas.stepi_encodeAddReg32 s addr rd rn rm hd hn hm he hp hf]
    native_step (decode_encodeAddReg32 rd rn rm 0#2 0#6)

theorem word_subReg32 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeSubReg32 rd rn rm) rd
      (fun s => setWidth 64 (setWidth 32 (r (.GPR rn) s) - setWidth 32 (r (.GPR rm) s))) :=
  .of_gprOuter hd fun addr s he hp hf => by
    rw [← Arm64IsaLemmas.stepi_encodeSubReg32 s addr rd rn rm hd hn hm he hp hf]
    native_step (decode_encodeSubReg32 rd rn rm 0#2 0#6)

theorem word_neg32 (hd : rd ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeSubReg32 rd 31#5 rm) rd
      (fun s => setWidth 64 (0#32 - setWidth 32 (r (.GPR rm) s))) :=
  .of_gprOuter hd fun addr s he hp hf => by
    rw [← Arm64IsaLemmas.stepi_encodeNegReg32 s addr rd rm hd hm he hp hf]
    native_step (decode_encodeSubReg32 rd 31#5 rm 0#2 0#6)

theorem word_mul32 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeMul32 rd rn rm) rd
      (fun s => setWidth 64 (setWidth 32 (r (.GPR rn) s) * setWidth 32 (r (.GPR rm) s))) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← Arm64IsaLemmas.stepi_encodeMul32 s addr rd rn rm hd hn hm he hp hf]
    native_step (decode_encodeMadd32 rd rn rm 31#5)

theorem word_and32 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeAndReg32 rd rn rm) rd
      (fun s => setWidth 64 (setWidth 32 (r (.GPR rn) s) &&& setWidth 32 (r (.GPR rm) s))) :=
  .of_gprOuter hd fun addr s he hp hf => by
    rw [← Arm64IsaLemmas.stepi_encodeAndReg32 s addr rd rn rm hd hn hm he hp hf]
    native_step (decode_encodeAndReg32 rd rn rm 0#2 0#6)

theorem word_orr32 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeOrrReg32 rd rn rm) rd
      (fun s => setWidth 64 (setWidth 32 (r (.GPR rn) s) ||| setWidth 32 (r (.GPR rm) s))) :=
  .of_gprOuter hd fun addr s he hp hf => by
    rw [← Arm64IsaLemmas.stepi_encodeOrrReg32 s addr rd rn rm hd hn hm he hp hf]
    native_step (decode_encodeOrrReg32 rd rn rm 0#2 0#6)

theorem word_eor32 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeEorReg32 rd rn rm) rd
      (fun s => setWidth 64 (setWidth 32 (r (.GPR rn) s) ^^^ setWidth 32 (r (.GPR rm) s))) :=
  .of_gprOuter hd fun addr s he hp hf => by
    rw [← Arm64IsaLemmas.stepi_encodeEorReg32 s addr rd rn rm hd hn hm he hp hf]
    native_step (decode_encodeEorReg32 rd rn rm 0#2 0#6)

theorem word_lslv32 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeLslv32 rd rn rm) rd (fun s => setWidth 64
      (setWidth 32 (r (.GPR rn) s) <<< ((setWidth 32 (r (.GPR rm) s)).toNat % 32))) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← Arm64IsaLemmas.stepi_encodeLslv32 s addr rd rn rm hd hn hm he hp hf]
    native_step (decode_encodeLslv32 rd rn rm)

theorem word_lsrv32 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeLsrv32 rd rn rm) rd (fun s => setWidth 64
      (setWidth 32 (r (.GPR rn) s) >>> ((setWidth 32 (r (.GPR rm) s)).toNat % 32))) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← Arm64IsaLemmas.stepi_encodeLsrv32 s addr rd rn rm hd hn hm he hp hf]
    native_step (decode_encodeLsrv32 rd rn rm)

theorem word_asrv32 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    WordSpec (encodeAsrv32 rd rn rm) rd (fun s => setWidth 64
      (BitVec.sshiftRight (setWidth 32 (r (.GPR rn) s))
        ((setWidth 32 (r (.GPR rm) s)).toNat % 32))) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← Arm64IsaLemmas.stepi_encodeAsrv32 s addr rd rn rm hd hn hm he hp hf]
    native_step (decode_encodeAsrv32 rd rn rm)

theorem word_lslImm32 (sh : Nat) (h1 : 1 ≤ sh) (h2 : sh < 32) (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) :
    WordSpec (encodeLslImm32 rd rn sh) rd
      (fun s => setWidth 64 (setWidth 32 (r (.GPR rn) s) <<< sh)) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← ConstDiv.stepi_encodeLslImm32 s addr rd rn sh h1 h2 hd hn he hp hf]
    native_step (decode_encodeUbfm32 rd rn (BitVec.ofNat 5 ((32 - sh) % 32)) (BitVec.ofNat 5 (31 - sh)))

theorem word_lsrImm32 (sh : BitVec 5) (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) :
    WordSpec (encodeLsrImm32 rd rn sh) rd
      (fun s => setWidth 64 (setWidth 32 (r (.GPR rn) s) >>> sh.toNat)) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← ConstDiv.stepi_encodeLsrImm32 s addr rd rn sh hd hn he hp hf]
    native_step (decode_encodeUbfm32 rd rn sh 31#5)

theorem word_asrImm32 (sh : BitVec 5) (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) :
    WordSpec (encodeAsrImm32 rd rn sh) rd
      (fun s => setWidth 64 (BitVec.sshiftRight (setWidth 32 (r (.GPR rn) s)) sh.toNat)) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← ConstDiv.stepi_encodeAsrImm32 s addr rd rn sh hd hn he hp hf]
    native_step (decode_encodeSbfm32 rd rn sh 31#5)

theorem word_rev16 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) :
    WordSpec (encodeRev16_32 rd rn) rd (fun s => setWidth 64
      (rev_vector 32 16 8 (setWidth 32 (r (.GPR rn) s))
        (by decide) (by decide) (by decide) (by decide) (by decide))) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← Arm64IsaLemmas.stepi_encodeRev16_32 s addr rd rn hd hn he hp hf]
    native_step (decode_encodeRev16_32 rd rn)

theorem word_rev32 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) :
    WordSpec (encodeRev32 rd rn) rd (fun s => setWidth 64
      (rev_vector 32 32 8 (setWidth 32 (r (.GPR rn) s))
        (by decide) (by decide) (by decide) (by decide) (by decide))) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← Arm64IsaLemmas.stepi_encodeRev32 s addr rd rn hd hn he hp hf]
    native_step (decode_encodeRev32 rd rn)

theorem word_rev64 (hd : rd ≠ 31#5) (hn : rn ≠ 31#5) :
    WordSpec (encodeRev64 rd rn) rd (fun s =>
      rev_vector 64 64 8 (r (.GPR rn) s)
        (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  .of_pcOuter hd fun addr s he hp hf => by
    rw [← Arm64IsaLemmas.stepi_encodeRev64 s addr rd rn hd hn he hp hf]
    native_step (decode_encodeRev64 rd rn)

end Words

/-! ## Code positions and host runs -/

/-- The host stands at the start of the code to be appended to `b`, which is word `i` of the
    relocated image `img` loaded at `base`. -/
structure Here (base : BitVec 64) (img : ByteArray) (b : CodeBuf) (i : Nat) (s : ArmState) :
    Prop where
  err : r .ERR s = .None
  wf : CodeBufFixupsWf b
  pos : b.bytes.size = 4 * i
  at' : AtWord base img i s

/-- Host steps from `s` to `t`, at the end of `b'`, changing only registers in `m`. -/
structure HostRun (base : BitVec 64) (img : ByteArray) (m : UInt32) (s : ArmState)
    (b' : CodeBuf) (j : Nat) (t : ArmState) : Prop where
  run : ∃ k, StepN arm64HostMachine k s t
  frame : Arm64Frame defaultZoneMap m 0 s t
  here : Here base img b' j t

theorem HostRun.refl {base : BitVec 64} {img : ByteArray} {b : CodeBuf} {i : Nat} {s : ArmState}
    (h : Here base img b i s) : HostRun base img 0 s b i s :=
  ⟨⟨0, .zero s⟩, .refl _ s h.err, h⟩

theorem HostRun.trans {base : BitVec 64} {img : ByteArray} {m₁ m₂ : UInt32} {s t u : ArmState}
    {b₁ b₂ : CodeBuf} {i j : Nat} (h₁ : HostRun base img m₁ s b₁ i t)
    (h₂ : HostRun base img m₂ t b₂ j u) : HostRun base img (m₁ ||| m₂) s b₂ j u := by
  obtain ⟨k₁, r₁⟩ := h₁.run
  obtain ⟨k₂, r₂⟩ := h₂.run
  exact ⟨⟨k₁ + k₂, r₁.trans r₂⟩, h₁.frame.trans h₂.frame, h₂.here⟩

theorem ext_mov (b : CodeBuf) (rd : BitVec 5) (u : UInt64) :
    CodeBufExtends b (emitMovImm64ToBuf b rd u) :=
  .of_appendBytes (isPrefix_emitMovImm64ToBuf b rd u) (mov_fixups b rd u)

section Runs
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i : Nat} {s : ArmState}

theorem run_word {op : BitVec 32} {rd : BitVec 5} {f : ArmState → BitVec 64}
    (spec : WordSpec op rd f) (h : Here base (applyArm64Fixups cb offs) b i s)
    (ext : CodeBufExtends (b.emitArm64Word op) cb) :
    ∃ t, HostRun base (applyArm64Fixups cb offs) (regBit rd.toNat) s (b.emitArm64Word op) (i + 1) t ∧
      r (.GPR rd) t = f s := by
  obtain ⟨hf, hp, hv⟩ := spec _ s h.err h.at'.2 (fetch_emitted_word h.wf h.pos ext h.at'.1)
  exact ⟨_, ⟨⟨1, stepN_arm64HostMachine_of_runSteps 1 s⟩, hf, hf.err, h.wf.emitArm64Word op,
    by rw [emitArm64Word_size, h.pos]; omega,
    loadedArm64_of_program_eq h.at'.1 hf.prog, hp.trans (Arm64BranchFrames.wordAddr_succ _ _)⟩, hv⟩

theorem run_mov {rd : BitVec 5} (hrd : rd ≠ 31#5) (u : UInt64)
    (h : Here base (applyArm64Fixups cb offs) b i s)
    (ext : CodeBufExtends (emitMovImm64ToBuf b rd u) cb) :
    ∃ t, HostRun base (applyArm64Fixups cb offs) (regBit rd.toNat) s (emitMovImm64ToBuf b rd u)
        (i + measureMovImm64Words u) t ∧ r (.GPR rd) t = u.toBitVec := by
  have hle : b.bytes.size ≤ (emitMovImm64ToBuf b rd u).bytes.size := by
    rw [emitMovImm64ToBuf_size]; omega
  obtain ⟨hf, hl, hp, hv⟩ := (IndexedWinGuard.emitMovImm64ToBuf_spec_at defaultZoneMap base _ b i
    rd u hrd (emittedAt_final (offs := offs) h.wf h.pos (mov_fixups _ _ _) hle ext)).sound s h.err h.at'
  exact ⟨_, ⟨⟨_, stepN_arm64HostMachine_of_runSteps _ s⟩, hf, hf.err,
    h.wf.of_appendBytes (mov_fixups _ _ _) hle, by rw [emitMovImm64ToBuf_size, h.pos]; omega,
    hl, hp⟩, hv⟩

/-- `rd := rn + delta` for a step outside the unshifted 12 bits. -/
theorem run_addFar {rd rn : BitVec 5} (hrd : rd ≠ 31#5) (hrn : rn ≠ 31#5) (hn : rn ≠ xTmp1) (delta : Int32)
    (h : Here base (applyArm64Fixups cb offs) b i s) (ext : CodeBufExtends (emitAddFarToBuf b rd rn delta) cb) :
    ∃ t, HostRun base (applyArm64Fixups cb offs) (regBit rd.toNat ||| regBit xTmp1.toNat) s (emitAddFarToBuf b rd rn delta)
        (i + measureAddFarWords delta) t ∧ r (.GPR rd) t = r (.GPR rn) s + (sext32To64 delta).toBitVec := by
  unfold emitAddFarToBuf at ext ⊢; unfold measureAddFarWords
  split at ext <;> rename_i c <;> simp only [c, ↓reduceIte, Bool.false_eq_true]
  · obtain ⟨t, hr, ht⟩ := run_word (.of_step fun _ => stepSpec_addPage _ _ rd rn delta.toInt hrd c) h ext
    exact ⟨t, ⟨hr.run, hr.frame.weaken (Arm64CoreSpecs.regBit_left _ _) (by decide), hr.here⟩, ht⟩
  · obtain ⟨t, hr, ht⟩ := run_mov (rd := xTmp1) (by decide) (sext32To64 delta) h ((CodeBufExtends.emitArm64Word _ _).trans ext)
    obtain ⟨u, hr', hu⟩ := run_word (.of_step fun _ => stepSpec_addReg64 _ _ rd rn xTmp1 hrd hrn (by decide)) hr.here ext
    have hh := hr.trans hr'
    have e : regBit xTmp1.toNat ||| regBit rd.toNat = regBit rd.toNat ||| regBit xTmp1.toNat := by
      apply UInt32.toBitVec_inj.mp; simp [UInt32.toBitVec_or, BitVec.or_comm]
    exact ⟨u, ⟨hh.run, e ▸ hh.frame, hh.here⟩, by rw [hu, ht, hr.frame.gpr rn (regBit_disj_of_ne (Ne.symm hn))]⟩

end Runs

/-! ## The host half of an ALU op -/

/-- Host code between `b` and `b'` that leaves `v` in `dst` and otherwise touches only
    scratch registers. -/
def AluHost (base : BitVec 64) (img : ByteArray) (dst : Reg) (s : ArmState) (b' : CodeBuf)
    (j : Nat) (v : UInt64) : Prop :=
  ∃ (m : UInt32) (t : ArmState), HostRun base img m s b' j t ∧ Keeps m (· ≠ dst.toNat) ∧
    r (.GPR (gprOf dst)) t = v.toBitVec

section Alu
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i : Nat} {s : ArmState}
  {dst : Reg}

local notation "img" => applyArm64Fixups cb offs

theorem alu_nop {v : UInt64} (h : Here base img b i s)
    (hv : r (.GPR (gprOf dst)) s = v.toBitVec) : AluHost base img dst s b i v :=
  ⟨0, s, .refl h, keeps_zero _, hv⟩

theorem alu_word (hd : dst.toNat < 10) {op : BitVec 32} {f : ArmState → BitVec 64} {v : UInt64}
    (spec : WordSpec op (gprOf dst) f) (h : Here base img b i s)
    (ext : CodeBufExtends (b.emitArm64Word op) cb) (hv : f s = v.toBitVec) :
    AluHost base img dst s (b.emitArm64Word op) (i + 1) v := by
  obtain ⟨t, hr, ht⟩ := run_word spec h ext
  exact ⟨_, t, hr, keeps_dst (by omega) (by omega), ht.trans hv⟩

theorem alu_mov (hd : dst.toNat < 10) (u : UInt64) (h : Here base img b i s)
    (ext : CodeBufExtends (emitMovImm64ToBuf b (gprOf dst) u) cb) :
    AluHost base img dst s (emitMovImm64ToBuf b (gprOf dst) u) (i + measureMovImm64Words u) u := by
  obtain ⟨t, hr, ht⟩ := run_mov (sbpfGpr_ne_31 (by omega)) u h ext
  exact ⟨_, t, hr, keeps_dst (by omega) (by omega), ht⟩

/-- A constant in the scratch register, then one word computing `dst` from the two. -/
theorem alu_tmp (hd : dst.toNat < 10) (u : UInt64) {op : BitVec 32} {f : ArmState → BitVec 64}
    {v : UInt64} (spec : WordSpec op (gprOf dst) f) (h : Here base img b i s)
    (ext : CodeBufExtends ((emitMovImm64ToBuf b xTmp1 u).emitArm64Word op) cb)
    (hv : ∀ t, r (.GPR (gprOf dst)) t = r (.GPR (gprOf dst)) s → r (.GPR xTmp1) t = u.toBitVec →
      f t = v.toBitVec) :
    AluHost base img dst s ((emitMovImm64ToBuf b xTmp1 u).emitArm64Word op)
      (i + (measureMovImm64Words u + 1)) v := by
  obtain ⟨t, hr, ht⟩ := run_mov (rd := xTmp1) (by decide) u h ((CodeBufExtends.emitArm64Word _ op).trans ext)
  obtain ⟨t', hr', ht'⟩ := run_word spec hr.here ext
  exact ⟨_, t', hr.trans hr', (keeps_tmp1 _).or (keeps_dst (by omega) (by omega)),
    ht'.trans (hv t (hr.frame.gpr _ (spares_regBit (Ne.symm (sbpfGpr_ne_xTmp1 (by omega))))) ht)⟩

/-- One more word computing `dst` from itself. -/
theorem AluHost.word (hd : dst.toNat < 10) {b₁ : CodeBuf} {j : Nat} {v₁ v : UInt64}
    (h : CodeBufExtends b₁ cb → AluHost base img dst s b₁ j v₁) {op : BitVec 32}
    {f : ArmState → BitVec 64} (spec : WordSpec op (gprOf dst) f)
    (ext : CodeBufExtends (b₁.emitArm64Word op) cb)
    (hv : ∀ t, r (.GPR (gprOf dst)) t = v₁.toBitVec → f t = v.toBitVec) :
    AluHost base img dst s (b₁.emitArm64Word op) (j + 1) v := by
  obtain ⟨m, t, hr, hk, ht⟩ := h ((CodeBufExtends.emitArm64Word _ op).trans ext)
  obtain ⟨t', hr', ht'⟩ := run_word spec hr.here ext
  exact ⟨_, t', hr.trans hr', hk.or (keeps_dst (by omega) (by omega)), ht'.trans (hv t ht)⟩

/-! ### 64-bit ops -/

theorem mod64_eq (b : UInt64) : (b.toBitVec.setWidth 8).toNat % 64 = b.toBitVec.toNat % 64 := by
  rw [BitVec.toNat_setWidth]; omega

theorem mod32_eq (b : UInt64) :
    (b.toBitVec.setWidth 8).toNat % 32 = (b.toBitVec.setWidth 32).toNat % 32 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; omega

/-- **Every trap-free 64-bit register op.** -/
theorem alu64Reg_host {ver : Version} {aop : AluOp} {src : Reg} {a c v : UInt64} (dz dov : UInt32)
    (hd : dst.toNat < 10) (hs : src.toNat < 11) (hop : alu64RegOpOk aop = true)
    (ht : trapFree aop = true)
    (hda : r (.GPR (gprOf dst)) s = a.toBitVec) (hsc : r (.GPR (gprOf src)) s = c.toBitVec)
    (hv : evalAlu64 ver aop false a c = some v) (h : Here base img b i s)
    (ext : CodeBufExtends (emitAlu64RegToBuf b aop dst src dz dov) cb) :
    AluHost base img dst s (emitAlu64RegToBuf b aop dst src dz dov)
      (i + measureAlu64RegWords aop dst src) v := by
  have h1 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  have h2 : gprOf src ≠ 31#5 := sbpfGpr_ne_31 hs
  cases aop <;> simp only [trapFree, alu64RegOpOk, Bool.false_eq_true] at ht hop <;>
    simp only [evalAlu64, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hv <;>
    subst hv
  case add =>
    exact alu_word hd (.of_step fun _ => stepSpec_addReg64 _ _ _ _ _ h1 h1 h2) h ext
      (by rw [hda, hsc]; rfl)
  case sub =>
    exact alu_word hd (.of_step fun _ => stepSpec_subReg64 _ _ _ _ _ h1 h1 h2) h ext
      (by rw [hda, hsc]; rfl)
  case mul => exact alu_word hd (word_mul64 h1 h1 h2) h ext (by rw [hda, hsc]; rfl)
  case or =>
    exact alu_word hd (.of_step fun _ => stepSpec_orrReg64 _ _ _ _ _ h1 h1 h2) h ext
      (by rw [hda, hsc]; rfl)
  case and => exact alu_word hd (word_and64 h1 h1 h2) h ext (by rw [hda, hsc]; rfl)
  case xor =>
    exact alu_word hd (.of_step fun _ => stepSpec_eorReg64 _ _ _ _ _ h1 h1 h2) h ext
      (by rw [hda, hsc]; rfl)
  case lsh =>
    exact alu_word hd (word_lslv64 h1 h1 h2) h ext
      (by rw [hda, hsc, uint64_shl_and63_toBitVec, mod64_eq])
  case rsh =>
    exact alu_word hd (word_lsrv64 h1 h1 h2) h ext
      (by rw [hda, hsc, uint64_shr_and63_toBitVec, mod64_eq])
  case arsh =>
    exact alu_word hd (word_asrv64 h1 h1 h2) h ext (by rw [hda, hsc, arsh64_toBitVec, mod64_eq])
  case neg => exact alu_word hd (word_neg64 h1 h1) h ext (by rw [hda]; rfl)
  case uhmul => exact alu_word hd (word_umulh64 h1 h1 h2) h ext (by rw [hda, hsc]; rfl)
  case shmul => exact alu_word hd (word_smulh64 h1 h1 h2) h ext (by rw [hda, hsc]; rfl)
  case mov =>
    by_cases hsame : dst = src
    · subst hsame
      simp only [emitAlu64RegToBuf, measureAlu64RegWords, beq_self_eq_true, ↓reduceIte]
      exact alu_nop h hsc
    · simp only [emitAlu64RegToBuf, measureAlu64RegWords, beq_iff_eq, hsame, ↓reduceIte] at ext ⊢
      exact alu_word hd (.of_step fun _ => stepSpec_movReg64 _ _ _ _ h1 h2) h ext hsc

theorem low32_sext (imm : Int32) : (sext32To64 imm).toUInt32 = imm.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  rw [uint64_toUInt32_toBitVec, sext32To64_toBitVec]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hk, show k < 64 by omega]

theorem zext32_sext (imm : Int32) : zext32 (sext32To64 imm) = imm.toUInt32.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  rw [zext32_toBitVec, uint32_toUInt64_toBitVec, ← low32_sext, uint64_toUInt32_toBitVec]

theorem shiftImm_lt (imm : Int32) : ((sext32To64 imm &&& 63 : UInt64)).toNat < 64 := by
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem shiftAmt_eq (c : UInt64) : (c.toBitVec.setWidth 8).toNat % 64 = (c &&& 63).toNat :=
  (uint64_and63_eq_cl_mod64 c).symm

theorem immPos (imm : Int32) (h0 : 0 < imm.toInt) (h1 : imm.toInt < 4096) :
    zeroExtend 64 (BitVec.ofNat 12 imm.toInt.toNat) = (sext32To64 imm).toBitVec := by
  rw [sext32To64_eq_sextInt64]
  change _ = BitVec.ofInt 64 imm.toInt
  trjitt_bv_arith

theorem immNeg (imm : Int32) (h0 : -4096 < imm.toInt) (h1 : imm.toInt < 0) :
    zeroExtend 64 (BitVec.ofNat 12 (-imm.toInt).toNat) = 0#64 - (sext32To64 imm).toBitVec := by
  rw [sext32To64_eq_sextInt64]
  change _ = 0#64 - BitVec.ofInt 64 imm.toInt
  trjitt_bv_arith

theorem sext_of_toInt_zero {imm : Int32} (h : imm.toInt = 0) : sext32To64 imm = 0 := by
  rw [sext32To64_eq_sextInt64, h]; rfl

/-- **Every trap-free 64-bit immediate op.** -/
theorem alu64Imm_host {ver : Version} {aop : AluOp} {imm : Int32} {a v : UInt64} (dz dov : UInt32)
    (hd : dst.toNat < 10) (ht : trapFree aop = true)
    (hda : r (.GPR (gprOf dst)) s = a.toBitVec)
    (hv : evalAlu64 ver aop true a (sext32To64 imm) = some v) (h : Here base img b i s)
    (ext : CodeBufExtends (emitAlu64ImmToBuf b ver aop dst imm dz dov) cb) :
    AluHost base img dst s (emitAlu64ImmToBuf b ver aop dst imm dz dov)
      (i + measureAlu64ImmWords ver aop imm) v := by
  have h1 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  have ht1 : xTmp1 ≠ 31#5 := by decide
  cases aop <;> simp only [trapFree, Bool.false_eq_true] at ht
  case add =>
    simp only [evalAlu64, Option.some.injEq] at hv; subst hv
    unfold emitAlu64ImmToBuf at ext ⊢; unfold measureAlu64ImmWords; dsimp only at ext ⊢
    split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
    · exact alu_nop h (by rw [hda, sext_of_toInt_zero (by simpa using c0)]; simp)
    split at ext <;> rename_i c1 <;> simp only [c1, ↓reduceIte, Bool.false_eq_true]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
      exact alu_word hd (.of_step fun _ => stepSpec_addImm64 _ _ _ _ _ h1) h ext
        (by rw [hda, immPos imm c1.1 c1.2]; rfl)
    split at ext <;> rename_i c2 <;> simp only [c2, ↓reduceIte, Bool.false_eq_true]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at c2
      exact alu_word hd (.of_step fun _ => stepSpec_subImm64 _ _ _ _ _ h1) h ext
        (by rw [hda, immNeg imm c2.1 c2.2, UInt64.toBitVec_add]; trjitt_bv_arith)
    · obtain ⟨t, hr, ht⟩ := run_addFar h1 h1 (sbpfGpr_ne_xTmp1 (by omega)) imm h ext
      exact ⟨_, t, hr, (keeps_dst (by omega) (by omega)).or (keeps_tmp1 _), ht.trans (by rw [hda]; rfl)⟩
  case sub =>
    unfold emitAlu64ImmToBuf at ext ⊢; unfold measureAlu64ImmWords; dsimp only at ext ⊢
    cases hsw : ver.swapSubImm <;>
      simp only [evalAlu64, hsw, Bool.and_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq] at hv ext ⊢ <;> subst hv
    · split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
      · exact alu_nop h (by rw [hda, sext_of_toInt_zero (by simpa using c0)]; simp)
      split at ext <;> rename_i c1 <;> simp only [c1, ↓reduceIte, Bool.false_eq_true]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
        exact alu_word hd (.of_step fun _ => stepSpec_subImm64 _ _ _ _ _ h1) h ext
          (by rw [hda, immPos imm c1.1 c1.2]; rfl)
      split at ext <;> rename_i c2 <;> simp only [c2, ↓reduceIte, Bool.false_eq_true]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at c2
        exact alu_word hd (.of_step fun _ => stepSpec_addImm64 _ _ _ _ _ h1) h ext
          (by rw [hda, immNeg imm c2.1 c2.2, UInt64.toBitVec_sub]; trjitt_bv_arith)
      · exact alu_tmp hd _ (.of_step fun _ => stepSpec_subReg64 _ _ _ _ _ h1 h1 ht1) h ext
          (fun t e1 e2 => by rw [e1, e2, hda]; rfl)
    · exact alu_tmp hd _ (.of_step fun _ => stepSpec_subReg64 _ _ _ _ _ h1 ht1 h1) h ext
        (fun t e1 e2 => by rw [e1, e2, hda]; rfl)
  case lsh =>
    simp only [evalAlu64, Option.some.injEq] at hv; subst hv
    unfold emitAlu64ImmToBuf at ext ⊢; unfold measureAlu64ImmWords; dsimp only at ext ⊢
    split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
    · exact alu_nop h (by
        rw [hda, uint64_shl_and63_toBitVec, shiftAmt_eq, eq_of_beq c0]; simp)
    · exact alu_word hd (word_lslImm64 _ (by simp only [beq_iff_eq] at c0; omega)
        (shiftImm_lt imm) h1 h1) h ext (by rw [hda, uint64_shl_and63_toBitVec, shiftAmt_eq])
  case rsh =>
    simp only [evalAlu64, Option.some.injEq] at hv; subst hv
    unfold emitAlu64ImmToBuf at ext ⊢; unfold measureAlu64ImmWords; dsimp only at ext ⊢
    split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
    · exact alu_nop h (by
        rw [hda, uint64_shr_and63_toBitVec, shiftAmt_eq, eq_of_beq c0]; simp)
    · exact alu_word hd (word_lsrImm64 _ h1 h1) h ext (by
        rw [hda, uint64_shr_and63_toBitVec, shiftAmt_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (shiftImm_lt imm)])
  case arsh =>
    simp only [evalAlu64, Option.some.injEq] at hv; subst hv
    unfold emitAlu64ImmToBuf at ext ⊢; unfold measureAlu64ImmWords; dsimp only at ext ⊢
    split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
    · exact alu_nop h (by rw [hda, arsh64_toBitVec, shiftAmt_eq, eq_of_beq c0]; simp)
    · exact alu_word hd (word_asrImm64 _ h1 h1) h ext (by
        rw [hda, arsh64_toBitVec, shiftAmt_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (shiftImm_lt imm)])
  case hor64 =>
    simp only [evalAlu64, Option.some.injEq] at hv; subst hv
    unfold emitAlu64ImmToBuf at ext ⊢; unfold measureAlu64ImmWords; dsimp only at ext ⊢
    rw [zext32_sext]
    split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
    · exact alu_nop h (by rw [hda, eq_of_beq c0]; simp)
    · exact alu_tmp hd _ (.of_step fun _ => stepSpec_orrReg64 _ _ _ _ _ h1 h1 ht1) h ext
        (fun t e1 e2 => by rw [e1, e2, hda]; rfl)
  all_goals (simp only [evalAlu64, ↓reduceIte, Option.some.injEq] at hv; subst hv)
  case mul => exact alu_tmp hd _ (word_mul64 h1 h1 ht1) h ext (fun t e1 e2 => by rw [e1, e2, hda]; rfl)
  case and => exact alu_tmp hd _ (word_and64 h1 h1 ht1) h ext (fun t e1 e2 => by rw [e1, e2, hda]; rfl)
  case or =>
    exact alu_tmp hd _ (.of_step fun _ => stepSpec_orrReg64 _ _ _ _ _ h1 h1 ht1) h ext
      (fun t e1 e2 => by rw [e1, e2, hda]; rfl)
  case xor =>
    exact alu_tmp hd _ (.of_step fun _ => stepSpec_eorReg64 _ _ _ _ _ h1 h1 ht1) h ext
      (fun t e1 e2 => by rw [e1, e2, hda]; rfl)
  case neg => exact alu_word hd (word_neg64 h1 h1) h ext (by rw [hda]; rfl)
  case mov => exact alu_mov hd _ h ext
  case shmul => exact alu_tmp hd _ (word_smulh64 h1 h1 ht1) h ext (fun t e1 e2 => by rw [e1, e2, hda]; rfl)
  case uhmul =>
    refine alu_tmp hd _ (word_umulh64 h1 h1 ht1) h ext (fun t e1 e2 => ?_)
    rw [e1, e2, hda, zext32_sext]; rfl

/-! ### 32-bit ops -/

theorem AluHost.cast {b' : CodeBuf} {j j' : Nat} {v : UInt64} (hj : j = j')
    (h : AluHost base img dst s b' j v) : AluHost base img dst s b' j' v := hj ▸ h

/-- The optional sign extension that closes `add32`, `sub32` and `mul32` on versions without
    explicit sign extension. -/
theorem alu32_finish (hd : dst.toNat < 10) (sx : Bool) {b₁ : CodeBuf} {j : Nat} {x : UInt32}
    (h : CodeBufExtends b₁ cb → AluHost base img dst s b₁ j x.toUInt64)
    (ext : CodeBufExtends (if sx = true then b₁.emitArm64Word (encodeSxtw (gprOf dst) (gprOf dst))
      else b₁) cb) :
    AluHost base img dst s
      (if sx = true then b₁.emitArm64Word (encodeSxtw (gprOf dst) (gprOf dst)) else b₁)
      (j + if sx = true then 1 else 0)
      (if sx = true then sext32To64 (Int32.ofUInt32 x) else x.toUInt64) := by
  have h1 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  cases sx
  · exact h ext
  · refine AluHost.word hd h (.of_step fun _ => stepSpec_sxtw _ _ _ _ h1 h1) ext (fun t ht => ?_)
    rw [ht, ite_eq_left rfl, sext32_ofUInt32_toBitVec, uint32_toUInt64_toBitVec]
    simp

theorem ite_not_sx {α : Type} (c : Bool) (x y : α) :
    (if c = true then x else y) = if (!c) = true then y else x := by cases c <;> rfl

/-- **Every trap-free 32-bit register op**, with the zero or sign extension its version asks. -/
theorem alu32Reg_host {ver : Version} {aop : AluOp} {src : Reg} {a c v : UInt64} (dz dov : UInt32)
    (hd : dst.toNat < 10) (hs : src.toNat < 11) (ht : trapFree aop = true)
    (hda : r (.GPR (gprOf dst)) s = a.toBitVec) (hsc : r (.GPR (gprOf src)) s = c.toBitVec)
    (hv : evalAlu32 ver aop false a c = some v) (h : Here base img b i s)
    (ext : CodeBufExtends (emitAlu32RegToBuf b ver aop dst src dz dov) cb) :
    AluHost base img dst s (emitAlu32RegToBuf b ver aop dst src dz dov)
      (i + measureAlu32RegWords ver aop) v := by
  have h1 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  have h2 : gprOf src ≠ 31#5 := sbpfGpr_ne_31 hs
  cases aop <;> simp only [trapFree, Bool.false_eq_true] at ht <;>
    simp only [evalAlu32, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true,
      ↓reduceIte, Option.some.injEq, reduceCtorEq] at hv <;>
    unfold emitAlu32RegToBuf at ext ⊢ <;> unfold measureAlu32RegWords <;> dsimp only at ext ⊢
  case add =>
    rw [ite_not_sx] at hv; subst hv
    exact (alu32_finish hd _ (fun e => alu_word hd (word_addReg32 h1 h1 h2) h e (by
      rw [hda, hsc, uint32_toUInt64_toBitVec, UInt32.toBitVec_add, uint64_toUInt32_toBitVec,
        uint64_toUInt32_toBitVec])) ext).cast (Nat.add_assoc _ _ _)
  case sub =>
    rw [ite_not_sx] at hv; subst hv
    exact (alu32_finish hd _ (fun e => alu_word hd (word_subReg32 h1 h1 h2) h e (by
      rw [hda, hsc, uint32_toUInt64_toBitVec, UInt32.toBitVec_sub, uint64_toUInt32_toBitVec,
        uint64_toUInt32_toBitVec])) ext).cast (Nat.add_assoc _ _ _)
  case mul =>
    have key := alu32_finish hd (alu32NeedsSext ver .mul false) (fun e =>
      alu_word (v := (a.toUInt32 * c.toUInt32).toUInt64) hd (word_mul32 h1 h1 h2) h e (by
        rw [hda, hsc, uint32_toUInt64_toBitVec, UInt32.toBitVec_mul, uint64_toUInt32_toBitVec,
          uint64_toUInt32_toBitVec])) ext
    have e : (if alu32NeedsSext ver .mul false = true then
        sext32To64 (Int32.ofUInt32 (a.toUInt32 * c.toUInt32)) else (a.toUInt32 * c.toUInt32).toUInt64) = v := by
      cases h3 : ver.enablePqr <;> cases h4 : ver.explicitSignExt <;>
        simpa [alu32NeedsSext, h3, h4] using hv
    rw [e] at key
    exact key.cast (Nat.add_assoc _ _ _)
  case mov =>
    cases h3 : ver.explicitSignExt <;>
      simp only [alu32NeedsSext, h3, Bool.not_false, Bool.true_and, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq] at hv ext ⊢ <;> subst hv
    · exact alu_word hd (.of_step fun _ => stepSpec_movReg32 _ _ _ _ h1 h2) h ext
        (by rw [hsc, uint32_toUInt64_toBitVec, uint64_toUInt32_toBitVec])
    · exact alu_word hd (.of_step fun _ => stepSpec_sxtw _ _ _ _ h1 h2) h ext
        (by rw [hsc, sext32_ofUInt32_toBitVec, uint64_toUInt32_toBitVec])
  all_goals subst hv
  case or => exact alu_word hd (word_orr32 h1 h1 h2) h ext (by
      rw [hda, hsc, uint32_toUInt64_toBitVec, UInt32.toBitVec_or, uint64_toUInt32_toBitVec,
        uint64_toUInt32_toBitVec])
  case and => exact alu_word hd (word_and32 h1 h1 h2) h ext (by
      rw [hda, hsc, uint32_toUInt64_toBitVec, UInt32.toBitVec_and, uint64_toUInt32_toBitVec,
        uint64_toUInt32_toBitVec])
  case xor => exact alu_word hd (word_eor32 h1 h1 h2) h ext (by
      rw [hda, hsc, uint32_toUInt64_toBitVec, UInt32.toBitVec_xor, uint64_toUInt32_toBitVec,
        uint64_toUInt32_toBitVec])
  case lsh => exact alu_word hd (word_lslv32 h1 h1 h2) h ext (by
      rw [hda, hsc, uint32_shl_and31_toBitVec, mod32_eq])
  case rsh => exact alu_word hd (word_lsrv32 h1 h1 h2) h ext (by
      rw [hda, hsc, uint32_shr_and31_toBitVec, mod32_eq])
  case arsh => exact alu_word hd (word_asrv32 h1 h1 h2) h ext (by
      rw [hda, hsc, arsh32_toBitVec, mod32_eq])
  case neg => exact alu_word hd (word_neg32 h1 h1) h ext (by
      rw [hda, uint32_toUInt64_toBitVec, UInt32.toBitVec_sub, uint64_toUInt32_toBitVec]; rfl)

theorem imm32Pos (imm : Int32) (h0 : 0 < imm.toInt) (h1 : imm.toInt < 4096) :
    zeroExtend 32 (BitVec.ofNat 12 imm.toInt.toNat) = imm.toUInt32.toBitVec := by
  have e : imm.toUInt32.toBitVec = BitVec.ofInt 32 imm.toInt :=
    (BitVec.ofInt_toInt (x := imm.toBitVec)).symm
  rw [e]; trjitt_bv_arith

theorem imm32Neg (imm : Int32) (h0 : -4096 < imm.toInt) (h1 : imm.toInt < 0) :
    zeroExtend 32 (BitVec.ofNat 12 (-imm.toInt).toNat) = 0#32 - imm.toUInt32.toBitVec := by
  have e : imm.toUInt32.toBitVec = BitVec.ofInt 32 imm.toInt :=
    (BitVec.ofInt_toInt (x := imm.toBitVec)).symm
  rw [e]; trjitt_bv_arith

theorem imm32Zero {imm : Int32} (h : imm.toInt = 0) : imm.toUInt32 = 0 := by
  rw [← low32_sext, sext_of_toInt_zero h]; rfl

theorem shiftImm32_lt (imm : Int32) : (imm.toUInt32 &&& 31).toNat < 32 := by
  rw [UInt32.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem shiftAmt32_eq (imm : Int32) :
    ((sext32To64 imm).toBitVec.setWidth 8).toNat % 32 = (imm.toUInt32 &&& 31).toNat := by
  rw [← uint32_and31_eq_cl_mod32, low32_sext]

theorem shl32Imm (a : UInt64) (imm : Int32) :
    ((a.toUInt32 <<< (imm.toUInt32 &&& 31)).toUInt64).toBitVec =
      setWidth 64 (setWidth 32 a.toBitVec <<< (imm.toUInt32 &&& 31).toNat) := by
  rw [← shiftAmt32_eq, ← uint32_shl_and31_toBitVec, low32_sext]

theorem shr32Imm (a : UInt64) (imm : Int32) :
    ((a.toUInt32 >>> (imm.toUInt32 &&& 31)).toUInt64).toBitVec =
      setWidth 64 (setWidth 32 a.toBitVec >>> (imm.toUInt32 &&& 31).toNat) := by
  rw [← shiftAmt32_eq, ← uint32_shr_and31_toBitVec, low32_sext]

theorem low32_u64 (x : UInt32) : setWidth 32 x.toUInt64.toBitVec = x.toBitVec := by
  rw [uint32_toUInt64_toBitVec]; simp

/-- **Every trap-free 32-bit immediate op.** -/
theorem alu32Imm_host {ver : Version} {aop : AluOp} {imm : Int32} {a v : UInt64} (dz dov : UInt32)
    (hd : dst.toNat < 10) (ht : trapFree aop = true)
    (hda : r (.GPR (gprOf dst)) s = a.toBitVec)
    (hv : evalAlu32 ver aop true a (sext32To64 imm) = some v) (h : Here base img b i s)
    (ext : CodeBufExtends (emitAlu32ImmToBuf b ver aop dst imm dz dov) cb) :
    AluHost base img dst s (emitAlu32ImmToBuf b ver aop dst imm dz dov)
      (i + measureAlu32ImmWords ver aop imm) v := by
  have h1 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  have ht1 : xTmp1 ≠ 31#5 := by decide
  have hda32 : setWidth 32 (r (.GPR (gprOf dst)) s) = a.toUInt32.toBitVec := by
    rw [hda, uint64_toUInt32_toBitVec]
  -- the zero-immediate forms of `add` and `sub`: one extension word
  have zero : ∀ (sx : Bool),
      CodeBufExtends (if sx = true then b.emitArm64Word (encodeSxtw (gprOf dst) (gprOf dst))
        else b.emitArm64Word (encodeMovReg32 (gprOf dst) (gprOf dst))) cb →
      AluHost base img dst s (if sx = true then b.emitArm64Word (encodeSxtw (gprOf dst) (gprOf dst))
        else b.emitArm64Word (encodeMovReg32 (gprOf dst) (gprOf dst))) (i + 1)
        (if sx = true then sext32To64 (Int32.ofUInt32 a.toUInt32) else a.toUInt32.toUInt64) := by
    intro sx e
    cases sx
    · exact alu_word hd (.of_step fun _ => stepSpec_movReg32 _ _ _ _ h1 h1) h e
        (by rw [hda32]; exact (uint32_toUInt64_toBitVec _).symm)
    · exact alu_word hd (.of_step fun _ => stepSpec_sxtw _ _ _ _ h1 h1) h e
        (by rw [hda32]; exact (sext32_ofUInt32_toBitVec _).symm)
  cases aop <;> simp only [trapFree, Bool.false_eq_true] at ht <;>
    simp only [evalAlu32, low32_sext, Bool.true_and, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq] at hv <;>
    unfold emitAlu32ImmToBuf at ext ⊢ <;> unfold measureAlu32ImmWords <;> dsimp only at ext ⊢
  case add =>
    rw [ite_not_sx] at hv; subst hv
    split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
    · rw [imm32Zero (by simpa using c0), UInt32.add_zero]
      exact zero _ ext
    split at ext <;> rename_i c1 <;> simp only [c1, ↓reduceIte, Bool.false_eq_true]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
      exact (alu32_finish hd _ (fun e => alu_word hd
        (.of_step fun _ => stepSpec_addImm32 _ _ _ _ _ h1) h e (by
          rw [hda32, imm32Pos imm c1.1 c1.2, uint32_toUInt64_toBitVec, UInt32.toBitVec_add])) ext).cast (Nat.add_assoc _ _ _)
    split at ext <;> rename_i c2 <;> simp only [c2, ↓reduceIte, Bool.false_eq_true]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at c2
      exact (alu32_finish hd _ (fun e => alu_word hd
        (.of_step fun _ => stepSpec_subImm32 _ _ _ _ _ h1) h e (by
          rw [hda32, imm32Neg imm c2.1 c2.2, uint32_toUInt64_toBitVec, UInt32.toBitVec_add,
            zeroExtend_eq_setWidth]
          congr 1; trjitt_bv_arith)) ext).cast (Nat.add_assoc _ _ _)
    · exact (alu32_finish hd _ (fun e => alu_tmp hd _ (word_addReg32 h1 h1 ht1) h e
        (fun t e1 e2 => by
          rw [e1, e2, hda32, low32_u64, uint32_toUInt64_toBitVec, UInt32.toBitVec_add])) ext).cast
        (by omega)
  case sub =>
    rw [ite_not_sx] at hv; subst hv
    cases hsw : ver.swapSubImm <;> simp only [hsw, Bool.false_eq_true, ↓reduceIte] at ext ⊢
    · split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
      · rw [imm32Zero (by simpa using c0), UInt32.sub_zero]
        exact zero _ ext
      split at ext <;> rename_i c1 <;> simp only [c1, ↓reduceIte, Bool.false_eq_true]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
        exact (alu32_finish hd _ (fun e => alu_word hd
          (.of_step fun _ => stepSpec_subImm32 _ _ _ _ _ h1) h e (by
            rw [hda32, imm32Pos imm c1.1 c1.2, uint32_toUInt64_toBitVec, UInt32.toBitVec_sub])) ext).cast (Nat.add_assoc _ _ _)
      split at ext <;> rename_i c2 <;> simp only [c2, ↓reduceIte, Bool.false_eq_true]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at c2
        exact (alu32_finish hd _ (fun e => alu_word hd
          (.of_step fun _ => stepSpec_addImm32 _ _ _ _ _ h1) h e (by
            rw [hda32, imm32Neg imm c2.1 c2.2, uint32_toUInt64_toBitVec, UInt32.toBitVec_sub,
              zeroExtend_eq_setWidth]
            congr 1; trjitt_bv_arith)) ext).cast (Nat.add_assoc _ _ _)
      · exact (alu32_finish hd _ (fun e => alu_tmp hd _ (word_subReg32 h1 h1 ht1) h e
          (fun t e1 e2 => by
            rw [e1, e2, hda32, low32_u64, uint32_toUInt64_toBitVec, UInt32.toBitVec_sub])) ext).cast
          (by omega)
    · exact (alu32_finish hd _ (fun e => alu_tmp hd _ (word_subReg32 h1 ht1 h1) h e
        (fun t e1 e2 => by
          rw [e1, e2, hda32, low32_u64, uint32_toUInt64_toBitVec, UInt32.toBitVec_sub])) ext).cast
        (by omega)
  case mul =>
    have key := alu32_finish hd (alu32NeedsSext ver .mul true) (fun e =>
      alu_tmp (v := (a.toUInt32 * imm.toUInt32).toUInt64) hd _ (word_mul32 h1 h1 ht1) h e
        (fun t e1 e2 => by
          rw [e1, e2, hda32, low32_u64, uint32_toUInt64_toBitVec, UInt32.toBitVec_mul])) ext
    have e : (if alu32NeedsSext ver .mul true = true then
        sext32To64 (Int32.ofUInt32 (a.toUInt32 * imm.toUInt32)) else (a.toUInt32 * imm.toUInt32).toUInt64) = v := by
      cases h3 : ver.enablePqr <;> cases h4 : ver.explicitSignExt <;>
        simpa [alu32NeedsSext, h3, h4] using hv
    rw [e] at key
    exact key.cast (by omega)
  all_goals subst hv
  case or => exact alu_tmp hd _ (word_orr32 h1 h1 ht1) h ext (fun t e1 e2 => by
      rw [e1, e2, hda32, low32_u64, uint32_toUInt64_toBitVec, UInt32.toBitVec_or])
  case and => exact alu_tmp hd _ (word_and32 h1 h1 ht1) h ext (fun t e1 e2 => by
      rw [e1, e2, hda32, low32_u64, uint32_toUInt64_toBitVec, UInt32.toBitVec_and])
  case xor => exact alu_tmp hd _ (word_eor32 h1 h1 ht1) h ext (fun t e1 e2 => by
      rw [e1, e2, hda32, low32_u64, uint32_toUInt64_toBitVec, UInt32.toBitVec_xor])
  case neg => exact alu_word hd (word_neg32 h1 h1) h ext (by
      rw [hda32, uint32_toUInt64_toBitVec, UInt32.toBitVec_sub]; rfl)
  case mov => exact alu_mov hd _ h ext
  case lsh =>
    split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
    · exact alu_word hd (.of_step fun _ => stepSpec_movReg32 _ _ _ _ h1 h1) h ext (by
        rw [hda, shl32Imm, eq_of_beq c0]; simp)
    · exact alu_word hd (word_lslImm32 _ (by simp only [beq_iff_eq] at c0; omega)
        (shiftImm32_lt imm) h1 h1) h ext (by rw [hda, shl32Imm])
  case rsh =>
    split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
    · exact alu_word hd (.of_step fun _ => stepSpec_movReg32 _ _ _ _ h1 h1) h ext (by
        rw [hda, shr32Imm, eq_of_beq c0]; simp)
    · exact alu_word hd (word_lsrImm32 _ h1 h1) h ext (by
        rw [hda, shr32Imm, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (shiftImm32_lt imm)])
  case arsh =>
    split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
    · exact alu_word hd (.of_step fun _ => stepSpec_movReg32 _ _ _ _ h1 h1) h ext (by
        rw [hda, arsh32_toBitVec, shiftAmt32_eq, eq_of_beq c0]; simp)
    · exact alu_word hd (word_asrImm32 _ h1 h1) h ext (by
        rw [hda, arsh32_toBitVec, shiftAmt32_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (shiftImm32_lt imm)])

/-! ### Byte order -/

/-- **Every byte-order op.** -/
theorem endian_host (k : EndianKind) {a : UInt64} (hd : dst.toNat < 10)
    (hda : r (.GPR (gprOf dst)) s = a.toBitVec) (h : Here base img b i s)
    (ext : CodeBufExtends (emitEndianToBuf b k dst) cb) :
    AluHost base img dst s (emitEndianToBuf b k dst) (i + measureEndianWords k) (evalEndian k a) := by
  have h1 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  cases k <;> unfold emitEndianToBuf at ext ⊢ <;> unfold measureEndianWords evalEndian <;>
    dsimp only at ext ⊢
  case le16 => exact alu_word hd (.of_step fun _ => stepSpec_uxth64 _ _ _ _ h1 h1) h ext (by
      rw [hda]; trjitt_bv_arith)
  case le32 => exact alu_word hd (.of_step fun _ => stepSpec_movReg32 _ _ _ _ h1 h1) h ext (by
      rw [hda]; trjitt_bv_arith)
  case le64 => exact alu_nop h hda
  case be16 =>
    exact AluHost.word hd (v₁ := UInt64.ofBitVec _) (fun e => alu_word hd (word_rev16 h1 h1) h e rfl)
      (.of_step fun _ => stepSpec_uxth64 _ _ _ _ h1 h1) ext
      (fun t ht => by rw [ht, UInt64.toBitVec_ofBitVec, hda]; exact rev16_low a)
  case be32 => exact alu_word hd (word_rev32 h1 h1) h ext (by rw [hda, rev32_eq, bswap32_toBitVec])
  case be64 => exact alu_word hd (word_rev64 h1 h1) h ext (by rw [hda, rev64_eq, bswap64_toBitVec])

end Alu

/-! ## Slots -/

/-- The ALU fragment of an operand-well-formed program. -/
def aluFrag : Frag := fun ir env _ op => OperandWf ir ∧ env.ver = ir.version ∧ aluSlot op = true

/-- **No ALU slot of a verified program writes `r10`.** -/
theorem aluSlot_dst {ver : Version} {n pc : Nat} {op : IrOpView}
    (hwf : op.operandOk ver n pc = true) (ha : aluSlot op = true) :
    match op with
    | .alu64Imm _ dst _ | .alu32Imm _ dst _ | .endian _ dst | .lddw dst _ => dst.toNat < 10
    | .alu64Reg aop dst src => dst.toNat < 10 ∧ src.toNat < 11 ∧ alu64RegOpOk aop = true
    | .alu32Reg _ dst src => dst.toNat < 10 ∧ src.toNat < 11
    | _ => True := by
  cases op <;> simp only [aluSlot, IrOpView.operandOk, wregOk, rregOk, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.false_eq_true] at hwf ha ⊢
  case alu64Imm aop dst imm =>
    rcases hwf with h | ⟨h, _⟩
    · exact h
    · rw [h.1, h.2] at ha; exact absurd ha.2 (by decide)
  all_goals first | exact hwf | exact hwf.1 | exact hwf.1.1 | exact ⟨hwf.1.1, hwf.1.2, hwf.2⟩ | exact ⟨hwf.1.1, hwf.1.2⟩

section Guest
variable {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}

theorem guest_alu32Reg {aop : AluOp} {dst src : Reg} {v : UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu32Reg aop dst src)
    (hv : evalAlu32 ir.version aop false (st.vm.getReg dst) (st.vm.getReg src) = some v) :
    stepPackedIr ir sys st = .cont (wrote st dst v (st.vm.pc + 1)) := by
  have hv' : evalAlu32 ir.version aop false (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst)
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src) = some v := hv
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hv', IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_alu32Imm {aop : AluOp} {dst : Reg} {imm : Int32} {v : UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu32Imm aop dst imm)
    (hv : evalAlu32 ir.version aop true (st.vm.getReg dst) (sext32To64 imm) = some v) :
    stepPackedIr ir sys st = .cont (wrote st dst v (st.vm.pc + 1)) := by
  have hv' : evalAlu32 ir.version aop true (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst)
      (sext32To64 imm) = some v := hv
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hv', IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_endian {k : EndianKind} {dst : Reg}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .endian k dst) :
    stepPackedIr ir sys st = .cont (wrote st dst (evalEndian k (st.vm.getReg dst)) (st.vm.pc + 1)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
  rfl

end Guest

theorem evalAlu64_trapFree (ver : Version) {aop : AluOp} (h : trapFree aop = true) (isImm : Bool)
    (a b : UInt64) : ∃ v, evalAlu64 ver aop isImm a b = some v := by
  cases aop <;> first
    | (exfalso; revert h; decide)
    | (simp only [evalAlu64]; first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩))

theorem evalAlu32_trapFree (ver : Version) {aop : AluOp} (h : trapFree aop = true)
    (hop : alu32OpOk aop = true) (isImm : Bool) (a b : UInt64) :
    ∃ v, evalAlu32 ver aop isImm a b = some v := by
  cases aop <;> first
    | (exfalso; revert h; decide)
    | (exfalso; revert hop; decide)
    | (simp only [evalAlu32]; first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩))

/-- The host half of an ALU op and the guest step that writes the same value are one slot. -/
theorem slot_of_alu {base : BitVec 64} {img : ByteArray} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s : ArmState} {dst : Reg} {v : UInt64} {b' : CodeBuf} {n next j : Nat}
    (hd : dst.toNat < 10) (hsize : 11 ≤ st.vm.regs.size) (hrel : Boundary s st (n + 1))
    (guest : stepPackedIr ir sys st = .cont (wrote st dst v next))
    (host : AluHost base img dst s b' j v) : SlotStep Quiet base img ir sys st s n next j := by
  obtain ⟨m, t, ⟨⟨k, hrun⟩, hf, hhere⟩, hk, hv⟩ := host
  exact ⟨_, t, k, guest, rfl, rfl, by simp [wrote, PackedIrState.setReg, VmState.setReg], rfl, hrun,
    boundary_wrote (by omega) hsize hrel hf hk hv, hhere.at', quietFrame hf hk.2.2 rfl, rfl, rfl,
    vmState_getReg_setReg_ne _ dst 10 v (fun h => by rw [← h] at hd; exact absurd hd (by decide))⟩

/-- `alu64Imm` other than `add64 r10, imm`, which moves the frame. -/
theorem alu64Imm_emit {b : CodeBuf} {env : EmitEnv} {pc : Nat} {aop : AluOp} {dst : Reg} {imm : Int32} (h : (dst == 10 && aop == .add) = false) :
    emitOpToBuf b env pc (.alu64Imm aop dst imm) = emitAlu64ImmToBuf b env.ver aop dst imm (env.divZeroStubOf pc) (env.divOvfStubOf pc) ∧
      measureOpWords env pc (.alu64Imm aop dst imm) = measureAlu64ImmWords env.ver aop imm := by
  simp only [emitOpToBuf, measureOpWords, h, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, trivial⟩

/-- **Every trap-free ALU slot** of an operand-well-formed program, wherever its words sit in the
    relocated image: 64- and 32-bit register and immediate forms, `lddw`, and byte order. -/
theorem slotSim_alu (base : BitVec 64) : SlotSim Quiet base aluFrag := by
  intro b cb offs env i n ir sys st s hfrag hsize hcu hpc hcold hrel hw hsz ext hat
  obtain ⟨hwf, hver, ha⟩ := hfrag
  have hok := hwf _ hpc
  have here : Here base (applyArm64Fixups cb offs) b i s := ⟨hrel.1, hw, hsz, hat⟩
  generalize hop : ir.getSlot st.vm.pc = op at ha ext hok ⊢
  have hr := aluSlot_dst hok ha
  cases op <;> simp only [aluSlot, Bool.false_eq_true] at ha <;> dsimp only at hr
  case alu64Imm aop dst imm =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
    obtain ⟨em, mm⟩ := alu64Imm_emit (b := b) (env := env) (pc := st.vm.pc) (imm := imm) ha.2
    rw [em] at ext
    rw [mm]
    obtain ⟨v, hv⟩ := evalAlu64_trapFree ir.version ha.1 true (st.vm.getReg dst) (sext32To64 imm)
    exact slot_of_alu hr hsize hrel (guest_alu64Imm hcu hpc hcold hop hv)
      (alu64Imm_host _ _ hr ha.1 (boundaryReg hrel (by omega)) (by rw [hver]; exact hv) here ext)
  case alu64Reg aop dst src =>
    obtain ⟨v, hv⟩ := evalAlu64_trapFree ir.version ha false (st.vm.getReg dst) (st.vm.getReg src)
    exact slot_of_alu hr.1 hsize hrel (stepPackedIr_alu64Reg hcu hpc hcold hop hv)
      (alu64Reg_host _ _ hr.1 hr.2.1 hr.2.2 ha (boundaryReg hrel (by omega))
        (boundaryReg hrel hr.2.1) hv here ext)
  case alu32Imm aop dst imm =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok
    obtain ⟨v, hv⟩ := evalAlu32_trapFree ir.version ha hok.2 true (st.vm.getReg dst) (sext32To64 imm)
    exact slot_of_alu hr hsize hrel (guest_alu32Imm hcu hpc hcold hop hv)
      (alu32Imm_host _ _ hr ha (boundaryReg hrel (by omega)) (by rw [hver]; exact hv) here ext)
  case alu32Reg aop dst src =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok
    obtain ⟨v, hv⟩ := evalAlu32_trapFree ir.version ha hok.2 false (st.vm.getReg dst) (st.vm.getReg src)
    exact slot_of_alu hr.1 hsize hrel (guest_alu32Reg hcu hpc hcold hop hv)
      (alu32Reg_host _ _ hr.1 hr.2 ha (boundaryReg hrel (by omega)) (boundaryReg hrel hr.2)
        (by rw [hver]; exact hv) here ext)
  case endian k dst _ =>
    exact slot_of_alu hr hsize hrel (guest_endian hcu hpc hcold hop)
      (endian_host k hr (boundaryReg hrel (by omega)) here ext)
  case lddw dst imm _ =>
    exact slot_of_alu hr hsize hrel (guest_lddw hcu hpc hcold hop) (alu_mov hr imm here ext)

#trjitt_verify_axioms alu64Reg_host
#trjitt_verify_axioms alu64Imm_host
#trjitt_verify_axioms alu32Reg_host
#trjitt_verify_axioms alu32Imm_host
#trjitt_verify_axioms endian_host
#trjitt_verify_axioms aluSlot_dst
#trjitt_verify_axioms slotSim_alu

end Trjitt.Backend.Arm64OpSimAlu
