import Trjitt.Backend.X64OpSim

/-!
# The `and` latch on x86-64 (`Trjitt.Backend.X64FusedTest`)

A `fusedCmpBranch` whose ALU op is `and` is a test: the guest step decides the branch on
`a &&& b` and writes no register (`stepOpView_fusedCmpBranch_and_regs`). The emitter lowers it
with `emitX64FusedAndTest`. Against zero that is one `TEST`. The theorems here run that
instruction on `ZellicX86`: it changes the flags and nothing else, and afterwards the x86
condition of `cond` is the guest comparison of the conjunction with zero, for every `cond`
other than `set`, both widths, immediate and register operand.
-/

namespace Trjitt.Backend.X64FusedTest

open ZellicX86
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64OpSim

/-! ## Flags of `TEST` against zero -/

/-- The flags of a 64-bit `TEST` with result `r` decide every compare-based guest condition of
    `r` against zero. -/
theorem test64_cond (c : JmpCond) (hns : c ≠ .set) (r : UInt64) (f : Rflags) (af : Bool)
    (x : BitVec 64) (hx : x = r.toBitVec) :
    (f.arith x false false af).cond (jmpCondToX64 c).code = evalJcc64 c r 0 := by
  subst hx
  have h := test_self_rflags_cond_eq_evalJcc64_zero c hns r f af
  rwa [BitVec.and_self] at h

/-- The same for a 32-bit `TEST` and the low half of `r`. -/
theorem test32_cond (c : JmpCond) (hns : c ≠ .set) (r : UInt64) (f : Rflags) (af : Bool)
    (x : BitVec 32) (hx : x = r.toUInt32.toBitVec) :
    (f.arith x false false af).cond (jmpCondToX64 c).code = evalJcc32 c r 0 := by
  have h := test32_self_cond c hns r f af x hx
  rwa [BitVec.and_self] at h

theorem low32_toUInt64 (y : UInt32) : y.toUInt64.toUInt32.toBitVec = y.toBitVec := by
  rw [UInt64.toBitVec_toUInt32]
  apply BitVec.eq_of_toNat_eq
  have := y.toBitVec.isLt
  simp only [BitVec.toNat_setWidth, UInt32.toBitVec_toUInt64]
  omega

/-! ## The emitted instruction -/

theorem fusedAndTest_imm64 (b : CodeBuf) (cond : JmpCond) (hns : cond ≠ .set) (d : Fin 10)
    (src : Sbpf.Reg) (imm : Int32) :
    emitX64FusedAndTest b false true cond d.val.toUInt8 src imm 0 =
      emitTest64ri32 b (hostReg d) imm := by
  have hdm : d.val % 256 < 10 := by omega
  have hb : (cond != .set) = true := by
    cases cond <;> first | rfl | exact absurd rfl hns
  simp [emitX64FusedAndTest, hb, hostRegOf_fin10, hdm]

theorem fusedAndTest_imm32 (b : CodeBuf) (cond : JmpCond) (hns : cond ≠ .set) (d : Fin 10)
    (src : Sbpf.Reg) (imm : Int32) :
    emitX64FusedAndTest b true true cond d.val.toUInt8 src imm 0 =
      emitTest32ri32 b (hostReg d) imm.toUInt32 := by
  have hdm : d.val % 256 < 10 := by omega
  have hb : (cond != .set) = true := by
    cases cond <;> first | rfl | exact absurd rfl hns
  simp [emitX64FusedAndTest, hb, hostRegOf_fin10, hdm]

theorem fusedAndTest_reg64 (b : CodeBuf) (cond : JmpCond) (hns : cond ≠ .set) (d s : Fin 10)
    (imm : Int32) :
    emitX64FusedAndTest b false false cond d.val.toUInt8 s.val.toUInt8 imm 0 =
      emitTest64rr b (hostReg d) (hostReg s) := by
  have hdm : d.val % 256 < 10 := by omega
  have hsm : s.val % 256 < 10 := by omega
  have hb : (cond != .set) = true := by
    cases cond <;> first | rfl | exact absurd rfl hns
  simp [emitX64FusedAndTest, hb, resolveGuestSrc, hostRegOf_fin10, hdm, hsm]

theorem fusedAndTest_reg32 (b : CodeBuf) (cond : JmpCond) (hns : cond ≠ .set) (d s : Fin 10)
    (imm : Int32) :
    emitX64FusedAndTest b true false cond d.val.toUInt8 s.val.toUInt8 imm 0 =
      emitTest32rr b (hostReg d) (hostReg s) := by
  have hdm : d.val % 256 < 10 := by omega
  have hsm : s.val % 256 < 10 := by omega
  have hb : (cond != .set) = true := by
    cases cond <;> first | rfl | exact absurd rfl hns
  simp [emitX64FusedAndTest, hb, resolveGuestSrc, hostRegOf_fin10, hdm, hsm]

/-! ## One `TEST`, flags only -/

/-- **`and64 dst, imm` latch against zero.** One instruction with register footprint
    `flagsBit`; `X64SimRel vm` holds before and after, so no guest register moved. -/
theorem x64Spec_fusedAndTest_imm64 (prof : Profile) (zones : ZoneMap) (b : CodeBuf)
    (buf : ByteArray) (base : Addr) (off : Nat) (vm : VmState) (cond : JmpCond)
    (hns : cond ≠ .set) (d : Fin 10) (src : Sbpf.Reg) (imm : Int32)
    (hem : EmittedAt b (emitX64FusedAndTest b false true cond d.val.toUInt8 src imm 0) buf off) :
    X64StepSpec prof zones 1 flagsBit 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧
        X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off +
          ((emitX64FusedAndTest b false true cond d.val.toUInt8 src imm 0).bytes.size -
            b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧ X64SimRel vm s' ∧
        s'.cpu.rflags.cond (jmpCondToX64 cond).code =
          evalJcc64 cond (vm.getReg d.val.toUInt8 &&& sext32To64 imm) 0) := by
  rw [fusedAndTest_imm64 b cond hns d src imm] at hem ⊢
  exact x64Spec_flags1 prof zones b _ buf base off vm (test64ri32 (hostReg d) imm) _ _
    (fun (s : State) (f : Rflags) => ∃ af, f = { s.cpu.rflags with rf := false }.arith
      (s.cpu.gpr.get (hostReg d) &&& imm.toBitVec.signExtend 64) false false af)
    (emitTest64ri32_bytes b _ _)
    (fun s htf hb => by
      rw [show (test64ri32 (hostReg d) imm).length = 7 from rfl]
      exact step_test64ri32 prof s (hostReg d) imm htf hb)
    (fun s f hrel ⟨af, hf⟩ => by
      rw [hf]
      exact test64_cond cond hns _ _ af _
        (by rw [hrel.2.2 d, ← sext32To64_toBitVec, ← UInt64.toBitVec_and])) hem

/-- **`and64 dst, src` latch against zero.** -/
theorem x64Spec_fusedAndTest_reg64 (prof : Profile) (zones : ZoneMap) (b : CodeBuf)
    (buf : ByteArray) (base : Addr) (off : Nat) (vm : VmState) (cond : JmpCond)
    (hns : cond ≠ .set) (d s : Fin 10) (imm : Int32)
    (hem : EmittedAt b
      (emitX64FusedAndTest b false false cond d.val.toUInt8 s.val.toUInt8 imm 0) buf off) :
    X64StepSpec prof zones 1 flagsBit 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧
        X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off +
          ((emitX64FusedAndTest b false false cond d.val.toUInt8 s.val.toUInt8 imm 0).bytes.size -
            b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧ X64SimRel vm s' ∧
        s'.cpu.rflags.cond (jmpCondToX64 cond).code =
          evalJcc64 cond (vm.getReg d.val.toUInt8 &&& vm.getReg s.val.toUInt8) 0) := by
  rw [fusedAndTest_reg64 b cond hns d s imm] at hem ⊢
  exact x64Spec_flags1 prof zones b _ buf base off vm (test64rr (hostReg d) (hostReg s)) _ _
    (fun (st : State) (f : Rflags) => ∃ af, f = { st.cpu.rflags with rf := false }.arith
      (st.cpu.gpr.get (hostReg d) &&& st.cpu.gpr.get (hostReg s)) false false af)
    (emitTest64rr_bytes b _ _)
    (fun st htf hb => by
      rw [show (test64rr (hostReg d) (hostReg s)).length = 3 from rfl]
      exact step_test64rr prof st (hostReg d) (hostReg s) htf hb)
    (fun st f hrel ⟨af, hf⟩ => by
      rw [hf]
      exact test64_cond cond hns _ _ af _
        (by rw [hrel.2.2 d, hrel.2.2 s, ← UInt64.toBitVec_and])) hem

/-- **`and32 dst, imm` latch against zero.** The guest value is the zero-extended 32-bit
    conjunction; the 32-bit `TEST` reads the same low halves. -/
theorem x64Spec_fusedAndTest_imm32 (prof : Profile) (zones : ZoneMap) (b : CodeBuf)
    (buf : ByteArray) (base : Addr) (off : Nat) (vm : VmState) (cond : JmpCond)
    (hns : cond ≠ .set) (d : Fin 10) (src : Sbpf.Reg) (imm : Int32)
    (hem : EmittedAt b (emitX64FusedAndTest b true true cond d.val.toUInt8 src imm 0) buf off) :
    X64StepSpec prof zones 1 flagsBit 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧
        X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off +
          ((emitX64FusedAndTest b true true cond d.val.toUInt8 src imm 0).bytes.size -
            b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧ X64SimRel vm s' ∧
        s'.cpu.rflags.cond (jmpCondToX64 cond).code =
          evalJcc32 cond
            ((vm.getReg d.val.toUInt8).toUInt32 &&& (sext32To64 imm).toUInt32).toUInt64 0) := by
  rw [fusedAndTest_imm32 b cond hns d src imm] at hem ⊢
  exact x64Spec_flags1 prof zones b _ buf base off vm (test32ri32 (hostReg d) imm.toUInt32) _ _
    (fun (s : State) (f : Rflags) => ∃ af, f = { s.cpu.rflags with rf := false }.arith
      ((s.cpu.gpr.get (hostReg d)).setWidth 32 &&& imm.toUInt32.toBitVec) false false af)
    (emitTest32ri32_bytes b _ _)
    (fun s htf hb => step_test32ri32 prof s (hostReg d) imm.toUInt32 htf hb)
    (fun s f hrel ⟨af, hf⟩ => by
      rw [hf]
      exact test32_cond cond hns _ _ af _
        (by rw [low32_toUInt64, UInt32.toBitVec_and, hrel.2.2 d, UInt64.toBitVec_toUInt32,
              sext32_low]; rfl)) hem

/-- **`and32 dst, src` latch against zero.** -/
theorem x64Spec_fusedAndTest_reg32 (prof : Profile) (zones : ZoneMap) (b : CodeBuf)
    (buf : ByteArray) (base : Addr) (off : Nat) (vm : VmState) (cond : JmpCond)
    (hns : cond ≠ .set) (d s : Fin 10) (imm : Int32)
    (hem : EmittedAt b
      (emitX64FusedAndTest b true false cond d.val.toUInt8 s.val.toUInt8 imm 0) buf off) :
    X64StepSpec prof zones 1 flagsBit 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧
        X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off +
          ((emitX64FusedAndTest b true false cond d.val.toUInt8 s.val.toUInt8 imm 0).bytes.size -
            b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧ X64SimRel vm s' ∧
        s'.cpu.rflags.cond (jmpCondToX64 cond).code =
          evalJcc32 cond
            ((vm.getReg d.val.toUInt8).toUInt32 &&& (vm.getReg s.val.toUInt8).toUInt32).toUInt64
            0) := by
  rw [fusedAndTest_reg32 b cond hns d s imm] at hem ⊢
  exact x64Spec_flags1 prof zones b _ buf base off vm (test32rr (hostReg d) (hostReg s)) _ _
    (fun (st : State) (f : Rflags) => ∃ af, f = { st.cpu.rflags with rf := false }.arith
      ((st.cpu.gpr.get (hostReg d)).setWidth 32 &&& (st.cpu.gpr.get (hostReg s)).setWidth 32)
      false false af)
    (emitTest32rr_bytes b _ _)
    (fun st htf hb => step_test32rr prof st (hostReg d) (hostReg s) htf hb)
    (fun st f hrel ⟨af, hf⟩ => by
      rw [hf]
      exact test32_cond cond hns _ _ af _
        (by rw [low32_toUInt64, UInt32.toBitVec_and, hrel.2.2 d, hrel.2.2 s,
              UInt64.toBitVec_toUInt32, UInt64.toBitVec_toUInt32])) hem

/-- The conjunctions above are the guest's ALU results, and its comparison is against
    `sext32To64 0`. -/
theorem evalAlu_and (ver : Version) (isImm : Bool) (a b : UInt64) :
    evalAlu64 ver .and isImm a b = some (a &&& b) ∧
    evalAlu32 ver .and isImm a b = some (a.toUInt32 &&& b.toUInt32).toUInt64 ∧
    sext32To64 0 = 0 :=
  ⟨rfl, rfl, by decide⟩

#trjitt_verify_axioms test64_cond
#trjitt_verify_axioms test32_cond
#trjitt_verify_axioms fusedAndTest_imm64
#trjitt_verify_axioms fusedAndTest_imm32
#trjitt_verify_axioms fusedAndTest_reg64
#trjitt_verify_axioms fusedAndTest_reg32
#trjitt_verify_axioms x64Spec_fusedAndTest_imm64
#trjitt_verify_axioms x64Spec_fusedAndTest_reg64
#trjitt_verify_axioms x64Spec_fusedAndTest_imm32
#trjitt_verify_axioms x64Spec_fusedAndTest_reg32
#trjitt_verify_axioms evalAlu_and

end Trjitt.Backend.X64FusedTest
