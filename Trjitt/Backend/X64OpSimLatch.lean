import Trjitt.Backend.X64CondBranch

/-!
# Conditional branch slots and the fused latch of the x86-64 backend

`jcc_emitX64Op` is the slot simulation of every conditional branch: both widths, immediate and
register operands, operands in `r0..r10`, with and without a redirect, and any refund.

`fused_emitX64Op` is the simulation of `fusedCmpBranch`, for every ALU op an operand-well-formed
program can put in one. A writing op runs its ALU half (`AluSlot` or `DivSlot`), and then the
branch reads the compare that follows it, or the flags of the ALU instruction itself when
`fusedFlagsExact` holds. The test `and` writes no guest register. Both edges, and the two trap
edges of a dividing half, are covered.
-/

namespace Trjitt.Backend.X64OpSimLatch

open ZellicX86
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64Adequacy (load64)
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.CfgTraceSim
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64OpSim
open Trjitt.Backend.X64OpSimMacro
open Trjitt.Backend.X64OpSimTrap
open Trjitt.Backend.X64OpSimAlu32
open Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64ConstDivSeq
open Trjitt.Backend.X64OpSimDivMacro
open Trjitt.Backend.X64OpSimAluAll
open Trjitt.Backend.X64CondBranch
open Trjitt.Backend.X64FusedTest (low32_toUInt64)
open Trjitt.Emit.ConstDiv
open Trjitt.Backend.Arm64OpSim (stepPackedIr_alu64Reg cu_refund_step)
open Trjitt.Backend.Arm64SliceSim (wrote charged stepPackedIr_hot guest_alu64Imm)

/-! ## Flag-setting instructions and guest conditions -/

section Flags

variable (prof : Profile) {G : Gprs} {A B : X64Reg} {x y : UInt64}

theorem flag_cmp64rr (c : JmpCond) (hns : c ≠ .set) (hA : G.get A = x.toBitVec)
    (hB : G.get B = y.toBitVec) :
    FlagInsn prof (alu64rr .cmp A B) G (jmpCondToX64 c) (evalJcc64 c x y) := by
  intro s htf hg hb
  refine (step_cmp64rr prof s A B htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
  rw [h.flags, hg, hA, hB]
  exact rflags_cond_eq_evalJcc64 c hns x y _

theorem flag_cmp64ri (c : JmpCond) (hns : c ≠ .set) (imm : Int32) (hA : G.get A = x.toBitVec) :
    FlagInsn prof (alu64ri32 .cmp A imm) G (jmpCondToX64 c) (evalJcc64 c x (sext32To64 imm)) := by
  intro s htf hg hb
  refine (step_cmp64ri32 prof s A imm htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
  rw [h.flags, hg, hA, ← sext32To64_toBitVec]
  exact rflags_cond_eq_evalJcc64 c hns x (sext32To64 imm) _

/-- The flags of a 64-bit `TEST` decide the guest condition `set`. -/
theorem test64_set_cond (a b : UInt64) (f : Rflags) (af : Bool) :
    (f.arith (a.toBitVec &&& b.toBitVec) false false af).cond (jmpCondToX64 .set).code =
      evalJcc64 .set a b := by
  simp only [jmpCondToX64, X64Cond.code, Rflags.cond, Rflags.arith, evalJcc64]
  refine congrArg (!·) ?_
  rw [← UInt64.toBitVec_and]
  exact u64_beq_bv (a &&& b) 0

theorem flag_test64rr_set (hA : G.get A = x.toBitVec) (hB : G.get B = y.toBitVec) :
    FlagInsn prof (test64rr A B) G (jmpCondToX64 .set) (evalJcc64 .set x y) := by
  intro s htf hg hb
  refine (step_test64rr prof s A B htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
  obtain ⟨af, hf⟩ := h.flags
  rw [hf, hg, hA, hB]
  exact test64_set_cond x y _ af

theorem flag_test64ri_set (imm : Int32) (hA : G.get A = x.toBitVec) :
    FlagInsn prof (test64ri32 A imm) G (jmpCondToX64 .set) (evalJcc64 .set x (sext32To64 imm)) := by
  intro s htf hg hb
  refine (step_test64ri32 prof s A imm htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
  obtain ⟨af, hf⟩ := h.flags
  rw [hf, hg, hA, ← sext32To64_toBitVec]
  exact test64_set_cond x _ _ af

/-- `TEST` compares the conjunction of its operands with zero. -/
theorem flag_test64rr_zero (c : JmpCond) (hns : c ≠ .set) (hA : G.get A = x.toBitVec)
    (hB : G.get B = y.toBitVec) :
    FlagInsn prof (test64rr A B) G (jmpCondToX64 c) (evalJcc64 c (x &&& y) 0) := by
  intro s htf hg hb
  refine (step_test64rr prof s A B htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
  obtain ⟨af, hf⟩ := h.flags
  rw [hf, hg, hA, hB]
  exact X64FusedTest.test64_cond c hns _ _ af _ (UInt64.toBitVec_and _ _).symm

theorem flag_test64ri_zero (c : JmpCond) (hns : c ≠ .set) (imm : Int32)
    (hA : G.get A = x.toBitVec) :
    FlagInsn prof (test64ri32 A imm) G (jmpCondToX64 c)
      (evalJcc64 c (x &&& sext32To64 imm) 0) := by
  intro s htf hg hb
  refine (step_test64ri32 prof s A imm htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
  obtain ⟨af, hf⟩ := h.flags
  rw [hf, hg, hA, ← sext32To64_toBitVec]
  exact X64FusedTest.test64_cond c hns _ _ af _ (UInt64.toBitVec_and _ _).symm

theorem low_of {v : BitVec 64} (h : v = x.toBitVec) : v.setWidth 32 = x.toUInt32.toBitVec := by
  rw [h, UInt64.toBitVec_toUInt32]

theorem flag_cmp32rr (c : JmpCond) (hns : c ≠ .set) (hA : G.get A = x.toBitVec)
    (hB : G.get B = y.toBitVec) :
    FlagInsn prof (alu32rr .cmp A B) G (jmpCondToX64 c) (evalJcc32 c x y) := by
  intro s htf hg hb
  refine (step_cmp32rr prof s A B htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
  rw [h.flags, hg]
  exact cmp32_cond c hns x y _ _ _ (low_of hA) (low_of hB)

theorem flag_cmp32ri (c : JmpCond) (hns : c ≠ .set) (imm : Int32) (hA : G.get A = x.toBitVec) :
    FlagInsn prof (alu32ri32 .cmp A imm) G (jmpCondToX64 c) (evalJcc32 c x (sext32To64 imm)) := by
  intro s htf hg hb
  refine (step_cmp32ri32 prof s A imm htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
  rw [h.flags, hg]
  exact cmp32_cond c hns x _ _ _ _ (low_of hA) (sext32_low imm).symm

theorem flag_test32rr_set (hA : G.get A = x.toBitVec) (hB : G.get B = y.toBitVec) :
    FlagInsn prof (test32rr A B) G (jmpCondToX64 .set) (evalJcc32 .set x y) := by
  intro s htf hg hb
  refine (step_test32rr prof s A B htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
  obtain ⟨af, hf⟩ := h.flags
  rw [hf, hg]
  exact test32_set_cond x y _ af _ _ (low_of hA) (low_of hB)

theorem flag_test32ri_set (imm : Int32) (hA : G.get A = x.toBitVec) :
    FlagInsn prof (test32ri32 A imm.toUInt32) G (jmpCondToX64 .set)
      (evalJcc32 .set x (sext32To64 imm)) := by
  intro s htf hg hb
  refine (step_test32ri32 prof s A imm.toUInt32 htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
  obtain ⟨af, hf⟩ := h.flags
  rw [hf, hg]
  exact test32_set_cond x _ _ af _ _ (low_of hA) (sext32_low imm).symm

theorem flag_test32rr_zero (c : JmpCond) (hns : c ≠ .set) (hA : G.get A = x.toBitVec)
    (hB : G.get B = y.toBitVec) :
    FlagInsn prof (test32rr A B) G (jmpCondToX64 c)
      (evalJcc32 c (x.toUInt32 &&& y.toUInt32).toUInt64 0) := by
  intro s htf hg hb
  refine (step_test32rr prof s A B htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
  obtain ⟨af, hf⟩ := h.flags
  rw [hf, hg]
  exact X64FusedTest.test32_cond c hns _ _ af _
    (by rw [low32_toUInt64, UInt32.toBitVec_and, low_of hA, low_of hB])

theorem flag_test32ri_zero (c : JmpCond) (hns : c ≠ .set) (imm : Int32)
    (hA : G.get A = x.toBitVec) :
    FlagInsn prof (test32ri32 A imm.toUInt32) G (jmpCondToX64 c)
      (evalJcc32 c (x.toUInt32 &&& (sext32To64 imm).toUInt32).toUInt64 0) := by
  intro s htf hg hb
  refine (step_test32ri32 prof s A imm.toUInt32 htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
  obtain ⟨af, hf⟩ := h.flags
  rw [hf, hg]
  exact X64FusedTest.test32_cond c hns _ _ af _
    (by rw [low32_toUInt64, UInt32.toBitVec_and, low_of hA, sext32_toUInt32])

theorem flag_test32self (c : JmpCond) (hns : c ≠ .set) (hA : G.get A = x.toBitVec) :
    FlagInsn prof (test32rr A A) G (jmpCondToX64 c) (evalJcc32 c x 0) := by
  intro s htf hg hb
  refine (step_test32rr prof s A A htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
  obtain ⟨af, hf⟩ := h.flags
  rw [hf, hg]
  exact test32_self_cond c hns x _ af _ (low_of hA)

end Flags

/-! ## A slot prefix that decides a condition -/

/-- The registers a condition reads: guest `r0..r9`, and `r10` in `rax` once `rho` is loaded. -/
def Reads (vm : VmState) (rho : Sbpf.Reg) (G : Gprs) : Prop :=
  (∀ i : Fin 10, G.get (hostReg i) = (vm.getReg i.val.toUInt8).toBitVec) ∧
  (¬ rho.toNat < 10 → G.get rax = (vm.getReg rho).toBitVec)

/-- The registers and flags a compare may touch. -/
def raxMask : UInt32 := FrameSpec.regBit rax.val ||| flagsBit

/-- **The emission `b → b3` decides the condition `cc`.** It reads the operand `rho` as
    `resolveGuestSrc` does, computes in `rax`, and ends in one flag-setting instruction after
    which `cc` equals `tkn`. -/
def CondBuf (prof : Profile) (vm : VmState) (b b3 : CodeBuf) (rho : Sbpf.Reg) (cc : X64Cond)
    (tkn : Bool) : Prop :=
  ∃ (b2 : CodeBuf) (is : List (RegInsn prof)) (bs : List Byte),
    Emits (resolveGuestSrc b rho rax).1 b2 is ∧
    b3.bytes = CodeBuf.pushBytes b2.bytes (bs.map byteToU8) ∧ b3.fixups = b2.fixups ∧
    RegInsn.Within raxMask is ∧
    ∀ G, Reads vm rho G → RegInsn.Pre is G ∧ FlagInsn prof bs (RegInsn.run is G) cc tkn

theorem Reads.src {vm : VmState} {rho r : Sbpf.Reg} {G : Gprs} (h : Reads vm rho G)
    (hr : r.toNat < 10 ∨ (¬ rho.toNat < 10 ∧ r = rho)) :
    G.get (srcReg r rax) = (vm.getReg r).toBitVec := by
  unfold srcReg
  rcases hr with hr | ⟨h1, rfl⟩
  · simp only [hr, ↓reduceIte]
    rw [hostRegOf_lt hr]
    have := h.1 ⟨r.toNat, hr⟩
    rwa [reg_fin hr] at this
  · simp only [h1, ↓reduceIte]
    exact h.2 h1

/-- A condition decided by one instruction after the operand load. -/
theorem CondBuf.one {prof : Profile} {vm : VmState} {b b3 : CodeBuf} {rho : Sbpf.Reg}
    {cc : X64Cond} {tkn : Bool} (bs : List Byte)
    (hb : b3.bytes = CodeBuf.pushBytes (resolveGuestSrc b rho rax).1.bytes (bs.map byteToU8))
    (hf : b3.fixups = (resolveGuestSrc b rho rax).1.fixups)
    (h : ∀ G, Reads vm rho G → FlagInsn prof bs G cc tkn) : CondBuf prof vm b b3 rho cc tkn :=
  ⟨_, [], bs, Emits.nil _, hb, hf, trivial, fun G hG => ⟨trivial, h G hG⟩⟩

theorem alu32ri_fix (b : CodeBuf) (op : X64AluOp) (D : X64Reg) (imm : Int32) :
    (emitAlu32ri32 b op D imm).fixups = b.fixups := by unfold emitAlu32ri32; x64_fix

/-- `emitX64Cmp64Imm`, for `r0..r10`. -/
theorem condBuf_cmp64Imm (prof : Profile) (vm : VmState) (b : CodeBuf) (cond : JmpCond)
    (lhs : Sbpf.Reg) (imm : Int32) :
    CondBuf prof vm b (emitX64Cmp64Imm b cond lhs imm) lhs (jmpCondToX64 cond)
      (evalJcc64 cond (vm.getReg lhs) (sext32To64 imm)) := by
  obtain ⟨-, -, h3⟩ := resolve_emits b lhs rax
  have hr : ∀ {G}, Reads vm lhs G → G.get (srcReg lhs rax) = (vm.getReg lhs).toBitVec :=
    fun h => h.src (by by_cases h : lhs.toNat < 10 <;> simp [h])
  by_cases hs : cond = .set
  · subst hs
    have e : emitX64Cmp64Imm b .set lhs imm =
        emitTest64ri32 (resolveGuestSrc b lhs rax).1 (srcReg lhs rax) imm := by
      simp only [emitX64Cmp64Imm, h3]
    rw [e]
    exact .one _ (emitTest64ri32_bytes _ _ _) rfl (fun G hG => flag_test64ri_set prof imm (hr hG))
  · have e : emitX64Cmp64Imm b cond lhs imm = (if imm == 0
        then emitTest64rr (resolveGuestSrc b lhs rax).1 (srcReg lhs rax) (srcReg lhs rax)
        else emitAlu64ri32 (resolveGuestSrc b lhs rax).1 .cmp (srcReg lhs rax) imm) := by
      cases cond <;> first | exact absurd rfl hs | simp only [emitX64Cmp64Imm, h3]
    rw [e]
    split
    · rename_i h0
      rw [beq_iff_eq.mp h0, sext32_zero]
      refine .one _ (emitTest64rr_bytes _ _ _) rfl (fun G hG => ?_)
      have h := flag_test64rr_zero prof cond hs (hr hG) (hr hG)
      rwa [UInt64.and_self] at h
    · exact .one _ (emitAlu64ri32_bytes _ _ _ _) rfl
        (fun G hG => flag_cmp64ri prof cond hs imm (hr hG))

/-- `emitX64Cmp32Imm`, for `r0..r10`. -/
theorem condBuf_cmp32Imm (prof : Profile) (vm : VmState) (b : CodeBuf) (cond : JmpCond)
    (lhs : Sbpf.Reg) (imm : Int32) :
    CondBuf prof vm b (emitX64Cmp32Imm b cond lhs imm) lhs (jmpCondToX64 cond)
      (evalJcc32 cond (vm.getReg lhs) (sext32To64 imm)) := by
  obtain ⟨-, -, h3⟩ := resolve_emits b lhs rax
  have hr : ∀ {G}, Reads vm lhs G → G.get (srcReg lhs rax) = (vm.getReg lhs).toBitVec :=
    fun h => h.src (by by_cases h : lhs.toNat < 10 <;> simp [h])
  by_cases hs : cond = .set
  · subst hs
    have e : emitX64Cmp32Imm b .set lhs imm =
        emitTest32ri32 (resolveGuestSrc b lhs rax).1 (srcReg lhs rax) imm.toUInt32 := by
      simp only [emitX64Cmp32Imm, h3]
    rw [e]
    exact .one _ (emitTest32ri32_bytes _ _ _) rfl (fun G hG => flag_test32ri_set prof imm (hr hG))
  · have e : emitX64Cmp32Imm b cond lhs imm = (if imm == 0
        then emitTest32rr (resolveGuestSrc b lhs rax).1 (srcReg lhs rax) (srcReg lhs rax)
        else emitAlu32ri32 (resolveGuestSrc b lhs rax).1 .cmp (srcReg lhs rax) imm) := by
      cases cond <;> first | exact absurd rfl hs | simp only [emitX64Cmp32Imm, h3]
    rw [e]
    split
    · rename_i h0
      rw [beq_iff_eq.mp h0, sext32_zero]
      exact .one _ (X64OpSim.emitTest32rr_bytes _ _ _) rfl
        (fun G hG => flag_test32self prof cond hs (hr hG))
    · exact .one _ (emitAlu32ri32_bytes _ _ _ _) (alu32ri_fix _ _ _ _)
        (fun G hG => flag_cmp32ri prof cond hs imm (hr hG))

/-- The operand a register compare loads: `r10` when either side is `r10`. -/
def cmpRho (l r : Sbpf.Reg) : Sbpf.Reg := if l.toNat < 10 then r else l

theorem cmpRho_reads {vm : VmState} {l r : Sbpf.Reg} {G : Gprs}
    (hl : l.toNat < 10 ∨ l = 10) (hr : r.toNat < 10 ∨ r = 10) (h : Reads vm (cmpRho l r) G) :
    G.get (srcReg l rax) = (vm.getReg l).toBitVec ∧
      G.get (srcReg r rax) = (vm.getReg r).toBitVec := by
  have h10 : ¬ (10 : Sbpf.Reg).toNat < 10 := by decide
  rcases hl with hl | rfl <;> rcases hr with hr | rfl
  · exact ⟨h.src (Or.inl hl), h.src (Or.inl hr)⟩
  · exact ⟨h.src (Or.inl hl), h.src (Or.inr ⟨by simp [cmpRho, hl], by simp [cmpRho, hl]⟩)⟩
  · exact ⟨h.src (Or.inr ⟨by simp [cmpRho], by simp [cmpRho]⟩), h.src (Or.inl hr)⟩
  · exact ⟨h.src (Or.inr ⟨by simp [cmpRho], by simp [cmpRho]⟩),
      h.src (Or.inr ⟨by simp [cmpRho], by simp [cmpRho]⟩)⟩

theorem cmp64Reg_form (b : CodeBuf) (cond : JmpCond) {l r : Sbpf.Reg}
    (hl : l.toNat < 10 ∨ l = 10) (hr : r.toNat < 10 ∨ r = 10) :
    emitX64Cmp64Reg b cond l r = (if cond = .set
      then emitTest64rr (resolveGuestSrc b (cmpRho l r) rax).1 (srcReg l rax) (srcReg r rax)
      else emitAlu64rr (resolveGuestSrc b (cmpRho l r) rax).1 .cmp (srcReg l rax)
        (srcReg r rax)) := by
  have n1 : l.toNat < 10 → ¬ 10 ≤ l.toNat := Nat.not_le.mpr
  have n2 : r.toNat < 10 → ¬ 10 ≤ r.toNat := Nat.not_le.mpr
  rcases hl with hl | rfl <;> rcases hr with hr | rfl <;> cases cond <;>
    simp [emitX64Cmp64Reg, cmpRho, resolveGuestSrc, srcReg, *]

theorem cmp32Reg_form (b : CodeBuf) (cond : JmpCond) {l r : Sbpf.Reg}
    (hl : l.toNat < 10 ∨ l = 10) (hr : r.toNat < 10 ∨ r = 10) :
    emitX64Cmp32Reg b cond l r = (if cond = .set
      then emitTest32rr (resolveGuestSrc b (cmpRho l r) rax).1 (srcReg l rax) (srcReg r rax)
      else emitAlu32rr (resolveGuestSrc b (cmpRho l r) rax).1 .cmp (srcReg l rax)
        (srcReg r rax)) := by
  have n1 : l.toNat < 10 → ¬ 10 ≤ l.toNat := Nat.not_le.mpr
  have n2 : r.toNat < 10 → ¬ 10 ≤ r.toNat := Nat.not_le.mpr
  rcases hl with hl | rfl <;> rcases hr with hr | rfl <;> cases cond <;>
    simp [emitX64Cmp32Reg, cmpRho, resolveGuestSrc, srcReg, *]

theorem condBuf_cmp64Reg (prof : Profile) (vm : VmState) (b : CodeBuf) (cond : JmpCond)
    {l r : Sbpf.Reg} (hl : l.toNat < 10 ∨ l = 10) (hr : r.toNat < 10 ∨ r = 10) :
    CondBuf prof vm b (emitX64Cmp64Reg b cond l r) (cmpRho l r) (jmpCondToX64 cond)
      (evalJcc64 cond (vm.getReg l) (vm.getReg r)) := by
  rw [cmp64Reg_form b cond hl hr]
  split
  · rename_i h
    subst h
    exact .one _ (emitTest64rr_bytes _ _ _) rfl (fun G hG =>
      flag_test64rr_set prof (cmpRho_reads hl hr hG).1 (cmpRho_reads hl hr hG).2)
  · rename_i h
    exact .one _ (emitAlu64rr_bytes _ _ _ _) rfl (fun G hG =>
      flag_cmp64rr prof cond h (cmpRho_reads hl hr hG).1 (cmpRho_reads hl hr hG).2)

theorem condBuf_cmp32Reg (prof : Profile) (vm : VmState) (b : CodeBuf) (cond : JmpCond)
    {l r : Sbpf.Reg} (hl : l.toNat < 10 ∨ l = 10) (hr : r.toNat < 10 ∨ r = 10) :
    CondBuf prof vm b (emitX64Cmp32Reg b cond l r) (cmpRho l r) (jmpCondToX64 cond)
      (evalJcc32 cond (vm.getReg l) (vm.getReg r)) := by
  rw [cmp32Reg_form b cond hl hr]
  split
  · rename_i h
    subst h
    exact .one _ (X64OpSim.emitTest32rr_bytes _ _ _) rfl (fun G hG =>
      flag_test32rr_set prof (cmpRho_reads hl hr hG).1 (cmpRho_reads hl hr hG).2)
  · rename_i h
    exact .one _ (emitAlu32rr_bytes _ _ _ _) rfl (fun G hG =>
      flag_cmp32rr prof cond h (cmpRho_reads hl hr hG).1 (cmpRho_reads hl hr hG).2)

/-! ## The test `and` of a fused latch -/

/-- The comparison a fused latch makes, at its width. -/
def jccW (w32 : Bool) (c : JmpCond) (x y : UInt64) : Bool :=
  if w32 then evalJcc32 c x y else evalJcc64 c x y

/-- The conjunction, at its width. -/
def andW (w32 : Bool) (x y : UInt64) : UInt64 :=
  if w32 then (x.toUInt32 &&& y.toUInt32).toUInt64 else x &&& y

/-- Comparing `rax` with an immediate: the last instruction of the general form. -/
def cmpRaxBuf (w32 : Bool) (cond : JmpCond) (cmpImm : Int32) (b : CodeBuf) : CodeBuf :=
  if cond = .set then
    (if w32 then emitTest32ri32 b rax cmpImm.toUInt32 else emitTest64ri32 b rax cmpImm)
  else if cmpImm = 0 then (if w32 then emitTest32rr b rax rax else emitTest64rr b rax rax)
  else if w32 then emitAlu32ri32 b .cmp rax cmpImm else emitAlu64ri32 b .cmp rax cmpImm

theorem cmpRax (prof : Profile) (w32 : Bool) (cond : JmpCond) (cmpImm : Int32) (b : CodeBuf) :
    ∃ bs : List Byte, (cmpRaxBuf w32 cond cmpImm b).bytes =
        CodeBuf.pushBytes b.bytes (bs.map byteToU8) ∧
      (cmpRaxBuf w32 cond cmpImm b).fixups = b.fixups ∧
      ∀ (G : Gprs) (v : UInt64), G.get rax = v.toBitVec →
        FlagInsn prof bs G (jmpCondToX64 cond) (jccW w32 cond v (sext32To64 cmpImm)) := by
  unfold cmpRaxBuf
  by_cases hs : cond = .set
  · subst hs
    cases w32
    · exact ⟨test64ri32 rax cmpImm, emitTest64ri32_bytes _ _ _, rfl,
        fun G v hv => flag_test64ri_set prof cmpImm hv⟩
    · exact ⟨test32ri32 rax cmpImm.toUInt32, emitTest32ri32_bytes _ _ _, rfl,
        fun G v hv => flag_test32ri_set prof cmpImm hv⟩
  · simp only [hs, ↓reduceIte]
    by_cases h0 : cmpImm = 0
    · subst h0
      simp only [↓reduceIte]
      cases w32
      · refine ⟨test64rr rax rax, emitTest64rr_bytes _ _ _, rfl, fun G v hv => ?_⟩
        have h := flag_test64rr_zero prof cond hs hv hv
        rwa [UInt64.and_self] at h
      · exact ⟨test32rr rax rax, X64OpSim.emitTest32rr_bytes _ _ _, rfl,
          fun G v hv => flag_test32self prof cond hs hv⟩
    · simp only [h0, ↓reduceIte]
      cases w32
      · exact ⟨alu64ri32 .cmp rax cmpImm, emitAlu64ri32_bytes _ _ _ _, rfl,
          fun G v hv => flag_cmp64ri prof cond hs cmpImm hv⟩
      · exact ⟨alu32ri32 .cmp rax cmpImm, emitAlu32ri32_bytes _ _ _ _, alu32ri_fix _ _ _ _,
          fun G v hv => flag_cmp32ri prof cond hs cmpImm hv⟩

/-- The conjunction the general form leaves in `rax`. -/
def andRaxBuf (b : CodeBuf) (w32 isImm : Bool) (dst src : Sbpf.Reg) (aluImm : Int32) : CodeBuf :=
  if isImm then
    let b := emitLoadGuestReg b rax dst
    if w32 then emitAlu32ri32 b .and rax aluImm else emitAlu64ri32 b .and rax aluImm
  else if src.toNat < 10 then
    let b := emitLoadGuestReg b rax dst
    if w32 then emitAlu32rr b .and rax (hostRegOf src) else emitAlu64rr b .and rax (hostRegOf src)
  else
    let b := emitLoadGuestReg b rax src
    if dst.toNat < 10 then
      if w32 then emitAlu32rr b .and rax (hostRegOf dst) else emitAlu64rr b .and rax (hostRegOf dst)
    else b

theorem andTest_slow {b : CodeBuf} {w32 isImm : Bool} {cond : JmpCond} {dst src : Sbpf.Reg}
    {aluImm cmpImm : Int32}
    (hf : (cmpImm == 0 && cond != .set && decide (dst.toNat < 10)) = false) :
    emitX64FusedAndTest b w32 isImm cond dst src aluImm cmpImm =
      cmpRaxBuf w32 cond cmpImm (andRaxBuf b w32 isImm dst src aluImm) := by
  unfold emitX64FusedAndTest
  rw [hf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases cond <;> first
    | rfl
    | (simp only [cmpRaxBuf, beq_iff_eq, reduceCtorEq, ↓reduceIte]; rfl)

theorem resolve_id {b : CodeBuf} {r : Sbpf.Reg} (h : r.toNat < 10) (scratch : X64Reg) :
    (resolveGuestSrc b r scratch).1 = b := by
  unfold resolveGuestSrc
  simp only [h, ↓reduceIte]

theorem within_rax : ((FrameSpec.regBit rax.val &&& raxMask) == FrameSpec.regBit rax.val) = true := by
  decide

/-- `emitX64FusedAndTest`, every form, for a destination in `r0..r9` and a source in
    `r0..r10`. -/
theorem condBuf_and (prof : Profile) (vm : VmState) (b : CodeBuf) (w32 isImm : Bool)
    (cond : JmpCond) (d : Fin 10) {src : Sbpf.Reg} (aluImm cmpImm : Int32)
    (hsrc : isImm = false → src.toNat < 10 ∨ src = 10) :
    CondBuf prof vm b
      (emitX64FusedAndTest b w32 isImm cond d.val.toUInt8 src aluImm cmpImm)
      (if isImm then d.val.toUInt8 else src) (jmpCondToX64 cond)
      (jccW w32 cond (andW w32 (vm.getReg d.val.toUInt8)
        (if isImm then sext32To64 aluImm else vm.getReg src)) (sext32To64 cmpImm)) := by
  have hdl := fin10_lt10 d
  have hdh := hostRegOf_fin10 d
  have hD : ∀ {rho G}, Reads vm rho G → G.get (hostReg d) = (vm.getReg d.val.toUInt8).toBitVec :=
    fun h => h.1 d
  have hid : (resolveGuestSrc b d.val.toUInt8 rax).1 = b := resolve_id hdl rax
  by_cases hfast : (cmpImm == 0 && cond != .set && decide (d.val.toUInt8.toNat < 10)) = true
  · -- one `TEST`
    simp only [Bool.and_eq_true, beq_iff_eq] at hfast
    obtain ⟨⟨h0, hb⟩, -⟩ := hfast
    subst h0
    have hs : cond ≠ .set := fun h => by subst h; cases hb
    cases isImm
    · obtain ⟨-, -, h3⟩ := resolve_emits b src rax
      have hS : ∀ {G}, Reads vm src G → G.get (srcReg src rax) = (vm.getReg src).toBitVec :=
        fun h => h.src (by by_cases h : src.toNat < 10 <;> simp [h])
      cases w32
      · have e : emitX64FusedAndTest b false false cond d.val.toUInt8 src aluImm 0 =
            emitTest64rr (resolveGuestSrc b src rax).1 (hostReg d) (srcReg src rax) := by
          simp only [emitX64FusedAndTest, hb, hdl, hdh, h3, beq_self_eq_true, decide_true,
            Bool.and_self, Bool.false_eq_true, ↓reduceIte]
        rw [e, sext32_zero]
        exact .one _ (emitTest64rr_bytes _ _ _) rfl
          (fun G hG => flag_test64rr_zero prof cond hs (hD hG) (hS hG))
      · have e : emitX64FusedAndTest b true false cond d.val.toUInt8 src aluImm 0 =
            emitTest32rr (resolveGuestSrc b src rax).1 (hostReg d) (srcReg src rax) := by
          simp only [emitX64FusedAndTest, hb, hdl, hdh, h3, beq_self_eq_true, decide_true,
            Bool.and_self, Bool.false_eq_true, ↓reduceIte]
        rw [e, sext32_zero]
        exact .one _ (X64OpSim.emitTest32rr_bytes _ _ _) rfl
          (fun G hG => flag_test32rr_zero prof cond hs (hD hG) (hS hG))
    · cases w32
      · rw [X64FusedTest.fusedAndTest_imm64 b cond hs d src aluImm, sext32_zero]
        exact .one (rho := d.val.toUInt8) _ (by rw [hid]; exact emitTest64ri32_bytes _ _ _)
          (by rw [hid]; rfl) (fun G hG => flag_test64ri_zero prof cond hs aluImm (hD hG))
      · rw [X64FusedTest.fusedAndTest_imm32 b cond hs d src aluImm, sext32_zero]
        exact .one (rho := d.val.toUInt8) _ (by rw [hid]; exact emitTest32ri32_bytes _ _ _)
          (by rw [hid]; rfl) (fun G hG => flag_test32ri_zero prof cond hs aluImm (hD hG))
  · -- the conjunction in `rax`, then a compare
    have hf : (cmpImm == 0 && cond != .set && decide (d.val.toUInt8.toNat < 10)) = false := by
      simpa using hfast
    have hload : emitLoadGuestReg b rax d.val.toUInt8 = emitMov64rr b rax (hostReg d) := by
      have hne : (hostReg d == rax) = false := beq_eq_false_iff_ne.mpr (hostReg_ne_rax d)
      simp only [emitLoadGuestReg, hdl, ↓reduceIte, hdh, hne, Bool.false_eq_true]
    rw [andTest_slow hf]
    unfold andRaxBuf
    dsimp only
    cases isImm
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hsrc rfl with hs | rfl
      · -- `mov rax, dst; and rax, src`
        simp only [hs, ↓reduceIte, hload]
        have hSh := hostRegOf_lt hs
        have hSne := (hostRegOf_ne hs).1
        have hsid : (resolveGuestSrc b src rax).1 = b := resolve_id hs rax
        obtain ⟨bs, hbs⟩ := cmpRax prof w32 cond cmpImm
          (if w32 then emitAlu32rr (emitMov64rr b rax (hostReg d)) .and rax (hostRegOf src)
            else emitAlu64rr (emitMov64rr b rax (hostReg d)) .and rax (hostRegOf src))
        obtain ⟨q1, q2, q3⟩ := hbs
        refine ⟨_, [iMov64rr prof rax (hostReg d), if w32 then iAlu32rr prof .and (by decide) rax
          (hostRegOf src) else iAlu64rr prof .and (by decide) rax (hostRegOf src)], bs, ?_, q1, q2,
          ⟨within_rax, by cases w32 <;> exact within_rax, trivial⟩, fun G hG => ⟨⟨trivial,
            by cases w32 <;> trivial, trivial⟩, q3 _ _ ?_⟩⟩
        · rw [hsid]
          cases w32
          · exact (emits_mov64rr prof b _ _).cons (emits_alu64rr prof _ .and (by decide) _ _)
          · exact (emits_mov64rr prof b _ _).cons (emits_alu32rr prof _ .and (by decide) _ _)
        · have hSv : G.get (hostRegOf src) = (vm.getReg src).toBitVec := by
            have h := hG.src (r := src) (Or.inl hs)
            simpa [srcReg, hs] using h
          cases w32
          · simp only [RegInsn.run_cons, RegInsn.run_nil, iMov64rr, iAlu64rr, RegInsn.set1,
              Bool.false_eq_true, ↓reduceIte, gprs_get_set_self, gprs_get_set_ne _ hSne.symm,
              hD hG, hSv, evalX64Alu, andW]
            exact (UInt64.toBitVec_and _ _).symm
          · simp only [RegInsn.run_cons, RegInsn.run_nil, iMov64rr, iAlu32rr, RegInsn.set1,
              ↓reduceIte, gprs_get_set_self, gprs_get_set_ne _ hSne.symm,
              hD hG, hSv, evalX64Alu, andW]
            rw [uint32_toUInt64_toBitVec, UInt32.toBitVec_and, UInt64.toBitVec_toUInt32,
              UInt64.toBitVec_toUInt32]
      · -- `mov rax, [rsp + 32]; and rax, dst`
        have h10 : ¬ (10 : Sbpf.Reg).toNat < 10 := by decide
        have hl10 : emitLoadGuestReg b rax 10 = (resolveGuestSrc b 10 rax).1 := rfl
        simp only [h10, ↓reduceIte, hdl, hdh, hl10]
        obtain ⟨bs, hbs⟩ := cmpRax prof w32 cond cmpImm
          (if w32 then emitAlu32rr (resolveGuestSrc b 10 rax).1 .and rax (hostReg d)
            else emitAlu64rr (resolveGuestSrc b 10 rax).1 .and rax (hostReg d))
        obtain ⟨q1, q2, q3⟩ := hbs
        refine ⟨_, [if w32 then iAlu32rr prof .and (by decide) rax (hostReg d)
          else iAlu64rr prof .and (by decide) rax (hostReg d)], bs, ?_, q1, q2,
          ⟨by cases w32 <;> exact within_rax, trivial⟩, fun G hG => ⟨⟨by cases w32 <;> trivial,
            trivial⟩, q3 _ _ ?_⟩⟩
        · cases w32
          · exact emits_alu64rr prof _ .and (by decide) _ _
          · exact emits_alu32rr prof _ .and (by decide) _ _
        · have hSv : G.get rax = (vm.getReg 10).toBitVec := hG.2 h10
          cases w32
          · simp only [RegInsn.run_cons, RegInsn.run_nil, iAlu64rr, RegInsn.set1,
              Bool.false_eq_true, ↓reduceIte, gprs_get_set_self, hD hG, hSv, evalX64Alu, andW]
            rw [UInt64.toBitVec_and, BitVec.and_comm]
          · simp only [RegInsn.run_cons, RegInsn.run_nil, iAlu32rr, RegInsn.set1,
              ↓reduceIte, gprs_get_set_self, hD hG, hSv, evalX64Alu, andW]
            rw [uint32_toUInt64_toBitVec, UInt32.toBitVec_and, UInt64.toBitVec_toUInt32,
              UInt64.toBitVec_toUInt32, BitVec.and_comm]
    · -- `mov rax, dst; and rax, imm`
      simp only [↓reduceIte, hload]
      obtain ⟨bs, hbs⟩ := cmpRax prof w32 cond cmpImm
        (if w32 then emitAlu32ri32 (emitMov64rr b rax (hostReg d)) .and rax aluImm
          else emitAlu64ri32 (emitMov64rr b rax (hostReg d)) .and rax aluImm)
      obtain ⟨q1, q2, q3⟩ := hbs
      refine ⟨_, [iMov64rr prof rax (hostReg d), if w32 then iAlu32ri prof .and (by decide) rax
        aluImm else iAlu64ri prof .and (by decide) rax aluImm], bs, ?_, q1, q2,
        ⟨within_rax, by cases w32 <;> exact within_rax, trivial⟩, fun G hG => ⟨⟨trivial,
          by cases w32 <;> trivial, trivial⟩, q3 _ _ ?_⟩⟩
      · rw [hid]
        cases w32
        · exact (emits_mov64rr prof b _ _).cons (emits_alu64ri prof _ .and (by decide) _ _)
        · exact (emits_mov64rr prof b _ _).cons (emits_alu32ri prof _ .and (by decide) _ _)
      · cases w32
        · simp only [RegInsn.run_cons, RegInsn.run_nil, iMov64rr, iAlu64ri, RegInsn.set1,
            Bool.false_eq_true, ↓reduceIte, gprs_get_set_self, hD hG, evalX64Alu, andW]
          rw [UInt64.toBitVec_and, sext32To64_toBitVec]
        · simp only [RegInsn.run_cons, RegInsn.run_nil, iMov64rr, iAlu32ri, RegInsn.set1,
            ↓reduceIte, gprs_get_set_self, hD hG, evalX64Alu, andW]
          rw [uint32_toUInt64_toBitVec, UInt32.toBitVec_and, UInt64.toBitVec_toUInt32,
            sext32_toUInt32]
          rfl

/-! ## Running a condition and its branch -/

/-- The registers a condition and its branch may write. -/
def condMask : UInt32 := FrameSpec.regBit rax.val ||| FrameSpec.regBit x64Cu.val ||| flagsBit

/-- The emission `b → b3` decides `cc` and ends with registers related by `post` to those the
    operand load left. `CondBuf` is the case that changes nothing outside `rax`. -/
def DecBuf (prof : Profile) (vm : VmState) (b b3 : CodeBuf) (rho : Sbpf.Reg) (cc : X64Cond)
    (tkn : Bool) (post : Gprs → Gprs → Prop) : Prop :=
  ∃ (b2 : CodeBuf) (is : List (RegInsn prof)) (n : Nat) (bs : List Byte),
    Emits (resolveGuestSrc b rho rax).1 b2 is ∧
    b3.bytes = CodeBuf.pushBytes b2.bytes (bs.map byteToU8) ∧ b3.fixups = b2.fixups ∧
    ∀ G, Reads vm rho G → RegInsn.Pre is G ∧
      ∃ G', FlagUpd prof n bs (RegInsn.run is G) G' cc tkn ∧ post G G'

theorem CondBuf.dec {prof : Profile} {vm : VmState} {b b3 : CodeBuf} {rho : Sbpf.Reg}
    {cc : X64Cond} {tkn : Bool} (h : CondBuf prof vm b b3 rho cc tkn) :
    DecBuf prof vm b b3 rho cc tkn (fun G G' => ∀ r, r ≠ rax → G'.get r = G.get r) := by
  obtain ⟨b2, is, bs, h1, h2, h3, h4, h5⟩ := h
  refine ⟨b2, is, 1, bs, h1, h2, h3, fun G hG => ⟨(h5 G hG).1, _, FlagInsn.upd (h5 G hG).2, fun r hr => ?_⟩⟩
  exact RegInsn.run_frame is h4 G r ((by decide : ∀ r : X64Reg, r ≠ rax →
    ((raxMask &&& FrameSpec.regBit r.val) == 0) = true) r hr)

theorem DecBuf.ext {prof : Profile} {vm : VmState} {b b3 : CodeBuf} {rho : Sbpf.Reg}
    {cc : X64Cond} {tkn : Bool} {post : Gprs → Gprs → Prop}
    (h : DecBuf prof vm b b3 rho cc tkn post) :
    X64Ext b b3 ∧ (CodeBufFixupsWf b → CodeBufFixupsWf b3) := by
  obtain ⟨b2, is, n, bs, h1, h2, h3, -⟩ := h
  have x3 := X64Ext.of_pure (b := b2) (by rw [h2]; exact CodeBuf.isPrefix_pushBytes _ _) h3
  have x2 := ext_of_seq h1 x3
  obtain ⟨x1, w1⟩ := resolve_ext b rho rax x2
  exact ⟨x1, fun hw => wf_of_ext_count (wf_of_seq h1 (w1 hw)) x3 (by rw [h3])⟩

/-- A run that decides the condition, from the first byte of the emission. -/
theorem DecBuf.run {a : X64Arch} {base : Addr} {b b3 cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {rho : Sbpf.Reg} {cc : X64Cond} {tkn : Bool} {st : PackedIrState}
    {m : X64Arch.MachineState} {n : Nat} {post : Gprs → Gprs → Prop}
    (h : DecBuf a.profile st.vm b b3 rho cc tkn post)
    (hsrc : SrcOk a.profile.feat m.1 st.vm rho) (hrel : X64Boundary m.1 st n)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (ext : X64Ext b3 cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) m.1) :
    ∃ k G0 G, CondRun a.profile base m.1 k (x64RemapOff cb offs b3.bytes.size) G cc tkn ∧
      (∀ r, r ≠ rax → G0.get r = m.1.cpu.gpr.get r) ∧ post G0 G := by
  obtain ⟨b2, is, n', bs, h1, h2, h3, h5⟩ := h
  have x2 := (X64Ext.of_pure (b := b2)
    (by rw [h2]; exact CodeBuf.isPrefix_pushBytes _ _) h3).trans ext
  have x1 := ext_of_seq h1 x2
  obtain ⟨-, w1⟩ := resolve_ext b rho rax x1
  obtain ⟨e1, e2, -⟩ := resolve_emits b rho rax
  obtain ⟨p1, o1⟩ := lay_bytes offs ptid hw wf e1 e2 x1
  obtain ⟨p2, o2⟩ := lay_bytes offs ptid (w1 hw) wf h1.1 h1.2 x2
  obtain ⟨p3, o3⟩ := lay_bytes offs ptid (wf_of_seq h1 (w1 hw)) wf h2 h3 ext
  obtain ⟨k, G, r, hS, hk, -⟩ := src_run a rax hsrc hrel hat p1
  rw [← o1] at r
  have hR : Reads st.vm rho G := by
    refine ⟨fun i => (hk _ (hostReg_ne_rax i)).trans (hrel.1.2.2 i), fun hr => ?_⟩
    simpa [srcReg, hr] using hS
  obtain ⟨hpre, G', hflag, hpost⟩ := h5 G hR
  have r2 := r.seq hat.2 is p2 hpre
  rw [← o2] at r2
  have r3 := CondRun.of_run r2 hat.2 hflag p3
  rw [← o3] at r3
  exact ⟨_, G, G', r3, hk, hpost⟩

/-- `emitBranchWithOptionalRefund` extends its cursor. -/
theorem ext_condBranch (offs : Array UInt32) (ptid : UInt32) {c cb : CodeBuf} {cc : X64Cond}
    {tid target : UInt32} {refund : Nat} (hw : CodeBufFixupsWf c) (wf : X64RelaxFixupsWf cb)
    (hsize : cb.bytes.size < 2 ^ 31)
    (ext : X64Ext (emitBranchWithOptionalRefund c (some cc) tid refund target) cb)
    (ht : TargetOk cb offs ptid tid target) : X64Ext c cb := by
  cases hz : (refund == 0)
  · exact (refundExit_layout offs ptid hw wf hz ext ht.lt ht.valid ht.bound).1
  · have h0 : refund = 0 := beq_iff_eq.mp hz
    subst h0
    have hform : emitBranchWithOptionalRefund c (some cc) tid 0 target =
        emitLocalBranch c (some cc) tid target := rfl
    rw [hform] at ext
    by_cases h : c.bytes.size + 2 < 2 ^ 32
    · exact (ext_emitLocalBranch c (some cc) tid target h).trans ext
    · exfalso
      have hs : c.bytes.size + 2 ≤ (emitLocalBranch c (some cc) tid target).bytes.size := by
        rw [emitLocalBranch_some]
        split
        · rw [emitBackEdge_size]; exact Nat.le_refl _
        · exact jccRelax_size c cc tid
      have := ext.bytes.1
      omega

/-- What a host state reached through a condition and its branch satisfies. -/
structure CondEnd (feat : Features) (base : Addr) (img : ByteArray) (vm : VmState)
    (s : State) (off back : Nat) (t : State) : Prop where
  at_   : X64At feat base img off t
  sim   : X64SimRel vm t
  meter : t.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + BitVec.ofNat 64 back
  frame : X64Frame feat defaultZoneMap condMask 0 s t

theorem condEnd_of_run {a : X64Arch} {base : Addr} {img : ByteArray} {m : X64Arch.MachineState}
    {vm : VmState} {k off back : Nat} {G : Gprs} (hsim : X64SimRel vm m.1)
    (hload : CodeBuf.LoadedX64 a.profile.feat m.1 base img)
    (hrun : Run a.profile base m.1 k off G)
    (hk : ∀ r, r ≠ rax → r ≠ x64Cu → G.get r = m.1.cpu.gpr.get r)
    (hcu : G.get x64Cu = m.1.cpu.gpr.get x64Cu + BitVec.ofNat 64 back) :
    ∃ mt, StepN a.machine k m mt ∧ CondEnd a.profile.feat base img vm m.1 off back mt.1 := by
  obtain ⟨mt, hstep, hst⟩ := a.of_execSteps hrun m.2
  refine ⟨mt, hstep, ⟨hst.rip_eq,
    loadedX64_of_same_mem_pkru hload (by rw [hst.proc_eq]) hst.pkru_eq⟩,
    ⟨hst.tf_false, hsim.2.1, fun i => ?_⟩, by rw [hst.gprs_eq]; exact hcu, ?_⟩
  · rw [hst.gprs_eq, hk _ (hostReg_ne_rax i) (hostReg_ne_x64Cu i)]
    exact hsim.2.2 i
  · refine x64Frame_of_stateAt_mask hst (fun r hr => hk r ?_ ?_) (by decide)
    · intro h; subst h; revert hr; decide
    · intro h; subst h; revert hr; decide

/-- **A condition and its branch, from the first byte of the compare.** -/
theorem cond_host {a : X64Arch} {base : Addr} {b b3 cb : CodeBuf} {offs : Array UInt32}
    {ptid tid target : UInt32} {rho : Sbpf.Reg} {cc : X64Cond} {tkn : Bool} {st : PackedIrState}
    {m : X64Arch.MachineState} {n refund : Nat}
    (h : CondBuf a.profile st.vm b b3 rho cc tkn)
    (hsrc : SrcOk a.profile.feat m.1 st.vm rho) (hrel : X64Boundary m.1 st n)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hrefund : refund < 2 ^ 31) (hsize : cb.bytes.size < 2 ^ 31)
    (ext : X64Ext (emitBranchWithOptionalRefund b3 (some cc) tid refund target) cb)
    (ht : TargetOk cb offs ptid tid target)
    (hnext : x64RemapOff cb offs (emitBranchWithOptionalRefund b3 (some cc) tid refund
      target).bytes.size < (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) m.1) :
    ∃ mt k, StepN a.machine k m mt ∧
      CondEnd a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1 st.vm m.1
        (if tkn then x64RemapOff cb offs offs[tid.toNat]!.toNat
         else x64RemapOff cb offs
          (emitBranchWithOptionalRefund b3 (some cc) tid refund target).bytes.size)
        (if tkn then refund else 0) mt.1 := by
  have hw3 := h.dec.ext.2 hw
  obtain ⟨k, G0, G, r, hk0, hk1⟩ := h.dec.run hsrc hrel hw wf
    (ext_condBranch offs ptid hw3 wf hsize ext ht) hat
  have hk : ∀ r, r ≠ rax → G.get r = m.1.cpu.gpr.get r := fun r hr => (hk1 r hr).trans (hk0 r hr)
  obtain ⟨k', G', r', hk', hcu⟩ := condBranch_run hw3 wf hat.2 r hrefund hsize ext ht hnext
  obtain ⟨mt, h1, h2⟩ := condEnd_of_run (vm := st.vm) hrel.1 hat.2 r'
    (fun r h0 h1 => (hk' r h1).trans (hk r h0))
    (by rw [hcu, hk _ (by decide)])
  exact ⟨mt, k', h1, h2⟩

/-! ## Conditional branch slots -/

/-- A register an operand-well-formed program reads. -/
def RegOk (r : Sbpf.Reg) : Prop := r.toNat < 10 ∨ r = 10

/-- A conditional branch slot over `r0..r10`: its condition, offset, compare emitter, the operand
    the compare loads and the guest's verdict. -/
inductive JccAny (vm : VmState) :
    IrOpView → JmpCond → Int16 → (CodeBuf → CodeBuf) → Sbpf.Reg → Bool → Prop
  | imm64 (cond : JmpCond) (l : Sbpf.Reg) (off : Int16) (imm : Int32) :
      JccAny vm (.jcc64Imm cond l off imm) cond off (fun b => emitX64Cmp64Imm b cond l imm) l
        (evalJcc64 cond (vm.getReg l) (sext32To64 imm))
  | imm32 (cond : JmpCond) (l : Sbpf.Reg) (off : Int16) (imm : Int32) :
      JccAny vm (.jcc32Imm cond l off imm) cond off (fun b => emitX64Cmp32Imm b cond l imm) l
        (evalJcc32 cond (vm.getReg l) (sext32To64 imm))
  | reg64 (cond : JmpCond) (l r : Sbpf.Reg) (off : Int16) : RegOk l → RegOk r →
      JccAny vm (.jcc64Reg cond l r off) cond off (fun b => emitX64Cmp64Reg b cond l r)
        (cmpRho l r) (evalJcc64 cond (vm.getReg l) (vm.getReg r))
  | reg32 (cond : JmpCond) (l r : Sbpf.Reg) (off : Int16) : RegOk l → RegOk r →
      JccAny vm (.jcc32Reg cond l r off) cond off (fun b => emitX64Cmp32Reg b cond l r)
        (cmpRho l r) (evalJcc32 cond (vm.getReg l) (vm.getReg r))

theorem JccAny.cond {vm : VmState} {op : IrOpView} {cond : JmpCond} {off : Int16}
    {cmp : CodeBuf → CodeBuf} {rho : Sbpf.Reg} {tkn : Bool}
    (h : JccAny vm op cond off cmp rho tkn) (prof : Profile) (b : CodeBuf) :
    CondBuf prof vm b (cmp b) rho (jmpCondToX64 cond) tkn := by
  cases h with
  | imm64 cond l off imm => exact condBuf_cmp64Imm prof vm b cond _ imm
  | imm32 cond l off imm => exact condBuf_cmp32Imm prof vm b cond _ imm
  | reg64 cond l r off hl hr => exact condBuf_cmp64Reg prof vm b cond hl hr
  | reg32 cond l r off hl hr => exact condBuf_cmp32Reg prof vm b cond hl hr

theorem JccAny.guest {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {op : IrOpView} {cond : JmpCond} {off : Int16} {cmp : CodeBuf → CodeBuf} {rho : Sbpf.Reg}
    {tkn : Bool} (h : JccAny st.vm op cond off cmp rho tkn)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = op) :
    stepPackedIr ir sys st = .cont (charged st
      (if tkn then jumpTargetPc st.vm.pc off else st.vm.pc + 1)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  cases h <;>
    (simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
     rfl)

theorem JccAny.emit_none {vm : VmState} {op : IrOpView} {cond : JmpCond} {off : Int16}
    {cmp : CodeBuf → CodeBuf} {rho : Sbpf.Reg} {tkn : Bool}
    (h : JccAny vm op cond off cmp rho tkn) {ir : PackedIrProg} {plan : MachPlan}
    {tk : EmitTasks} {b : CodeBuf} {pc bmax cuB : Nat} {w0 w1 slow : Bool} :
    (emitX64Op ir plan ⟨tk, b⟩ pc op bmax cuB w0 w1 slow none).cb =
      emitBranchWithOptionalRefund (cmp b) (some (jmpCondToX64 cond))
        (resolveJumpTarget tk.targets (jumpTargetPc pc off)) (bmax - min bmax (cuB + 1))
        (boundOffset ⟨tk, b⟩ (resolveJumpTarget tk.targets (jumpTargetPc pc off))) := by
  cases h <;> rfl

theorem JccAny.emit_redirect {vm : VmState} {op : IrOpView} {cond : JmpCond} {off : Int16}
    {cmp : CodeBuf → CodeBuf} {rho : Sbpf.Reg} {tkn : Bool}
    (h : JccAny vm op cond off cmp rho tkn) {ir : PackedIrProg} {plan : MachPlan}
    {tk : EmitTasks} {b : CodeBuf} {pc bmax cuB : Nat} {w0 w1 slow : Bool} {dest : UInt32}
    {inv : Bool} :
    (emitX64Op ir plan ⟨tk, b⟩ pc op bmax cuB w0 w1 slow (some (dest, inv))).cb =
      emitJccRelaxFixup (cmp b)
        (if inv then invertCond (jmpCondToX64 cond) else jmpCondToX64 cond) dest := by
  cases h <;> rfl

theorem condMask_facts : ((condMask &&& hotMask) == condMask) = true ∧
    ((condMask &&& FrameSpec.regBit x64Win0.val) == 0) = true ∧
    ((condMask &&& FrameSpec.regBit x64Win1.val) == 0) = true := by decide

/-- The effect of a condition and its branch: neither window register moves. -/
theorem CondEnd.kept {feat : Features} {base : Addr} {img : ByteArray} {vm : VmState}
    {s t : State} {off back : Nat} (h : CondEnd feat base img vm s off back t)
    {st st' : PackedIrState} (hm : st'.vm.mem = st.vm.mem) (hf : st'.vm.frames = st.vm.frames)
    (h10 : st'.vm.getReg 10 = st.vm.getReg 10) (w0 w1 : Bool) :
    WinsKept feat false false w0 w1 st s st' t := by
  have hq := quietFrame h.frame condMask_facts.1
  have h0 := h.frame.gpr _ condMask_facts.2.1
  have h1 := h.frame.gpr _ condMask_facts.2.2
  have hv : ∀ x, xmmLo t x = xmmLo s x := fun x => by unfold xmmLo; rw [hq.vec (by decide)]
  exact ⟨⟨hq, hm, hf, h10⟩, fun _ => h0, fun _ => h1, fun _ h => by rw [h0, h, hv],
    fun _ h => by rw [h1, h, hv]⟩

/-- The meter after a step of `c` units with `back` of the remaining `r` returned. -/
theorem meter_back (cu : Int64) (c r back : Nat) (hb : back ≤ r) :
    cu.toBitVec - BitVec.ofNat 64 (r + c) + BitVec.ofNat 64 back =
      (cu - Int64.ofInt (c : Int)).toBitVec - BitVec.ofNat 64 (r - back) := by
  rw [cu_span_step cu r c]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **Every conditional branch at the bytes `emitX64Op` emits without a redirect.** On the taken
    edge the block's unconsumed debit has been returned and the host is at the bound target; on
    the other the debit is still held and the host is at the end of the slot. -/
theorem jcc_emitX64Op (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {tk : EmitTasks} {plan : MachPlan} {bmax cuB : Nat} {w0 w1 slow : Bool}
    {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {op : IrOpView} {cond : JmpCond} {off : Int16}
    {cmp : CodeBuf → CodeBuf} {rho : Sbpf.Reg} {tkn : Bool}
    (hj : JccAny st.vm op cond off cmp rho tkn)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = op) (hsrc : SrcOk a.profile.feat ms.1 st.vm rho)
    (hrefund : bmax - min bmax (cuB + 1) < 2 ^ 31)
    (hrel : X64Boundary ms.1 st (bmax - min bmax (cuB + 1) + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc op bmax cuB w0 w1 slow none).cb cb)
    (ht : TargetOk cb offs ptid (resolveJumpTarget tk.targets (jumpTargetPc st.vm.pc off))
      (boundOffset ⟨tk, b⟩ (resolveJumpTarget tk.targets (jumpTargetPc st.vm.pc off))))
    (hnext : x64RemapOff cb offs
        (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc op bmax cuB w0 w1 slow none).cb.bytes.size <
      (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (WinsKept a.profile.feat false false w0 w1) base
      (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms
      (if tkn then 0 else bmax - min bmax (cuB + 1))
      (if tkn then jumpTargetPc st.vm.pc off else st.vm.pc + 1)
      (if tkn then x64RemapOff cb offs
          offs[(resolveJumpTarget tk.targets (jumpTargetPc st.vm.pc off)).toNat]!.toNat
       else x64RemapOff cb offs
        (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc op bmax cuB w0 w1 slow none).cb.bytes.size) := by
  rw [hj.emit_none] at ext hnext ⊢
  obtain ⟨mt, k, hstep, he⟩ := cond_host (st := st) (hj.cond a.profile b) hsrc hrel hw wf hrefund
    hsize ext ht hnext hat
  refine ⟨_, mt, k, hj.guest hcu hpc hcold hop, rfl, rfl, rfl, rfl, hstep,
    ⟨x64SimRel_of_regs he.sim rfl, ?_⟩, he.at_, he.kept rfl rfl rfl w0 w1⟩
  rw [he.meter, hrel.2]
  have h := meter_back st.vm.cu 1 (bmax - min bmax (cuB + 1))
    (if tkn then bmax - min bmax (cuB + 1) else 0) (by split <;> omega)
  rw [h]
  cases tkn
  · rfl
  · simp only [↓reduceIte, Nat.sub_self]
    rfl

/-- **Every conditional branch with a redirect**: the compare and one relaxable branch to the
    redirect's label, on the condition or its inverse. The debit stays held on both edges. -/
theorem jcc_emitX64Op_redirect (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {ptid : UInt32} {tk : EmitTasks} {plan : MachPlan} {bmax cuB n : Nat}
    {w0 w1 slow : Bool} {dest : UInt32} {inv : Bool} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {op : IrOpView} {cond : JmpCond}
    {off : Int16} {cmp : CodeBuf → CodeBuf} {rho : Sbpf.Reg} {tkn : Bool}
    (hj : JccAny st.vm op cond off cmp rho tkn)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = op) (hsrc : SrcOk a.profile.feat ms.1 st.vm rho)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc op bmax cuB w0 w1 slow
      (some (dest, inv))).cb cb)
    (hlt : dest.toNat < offs.size) (hv : ValidX64TargetOff cb offs[dest.toNat]!.toNat)
    (hin : x64RemapOff cb offs offs[dest.toNat]!.toNat <
      (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (WinsKept a.profile.feat false false w0 w1) base
      (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms n
      (if tkn then jumpTargetPc st.vm.pc off else st.vm.pc + 1)
      (if (tkn != inv) then x64RemapOff cb offs offs[dest.toNat]!.toNat
       else x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc op bmax cuB w0 w1 slow
        (some (dest, inv))).cb.bytes.size) := by
  rw [hj.emit_redirect] at ext ⊢
  have hc := hj.cond a.profile b
  have hw3 := hc.dec.ext.2 hw
  have hle := jccRelax_size (cmp b)
    (if inv then invertCond (jmpCondToX64 cond) else jmpCondToX64 cond) dest
  have hb2 := ext.bytes.1
  have x3 := (X64Ext.emitJccRelaxFixup (cmp b)
    (if inv then invertCond (jmpCondToX64 cond) else jmpCondToX64 cond) dest (by omega)).trans ext
  obtain ⟨k, G0, G, r, hk0, hk1⟩ := hc.dec.run hsrc hrel hw wf x3 hat
  have site := jccSite (ptid := ptid) (if inv then invertCond (jmpCondToX64 cond)
    else jmpCondToX64 cond) hw3 wf ext hlt hv
  have small : ∀ o, x64RemapOff cb offs o ≤ o := fun o => x64RemapOff_le_self _ _ _
  have r2 : Run a.profile base ms.1 (k + 1) (if (tkn != inv) then x64RemapOff cb offs
      offs[dest.toNat]!.toNat else x64RemapOff cb offs (emitJccRelaxFixup (cmp b)
        (if inv then invertCond (jmpCondToX64 cond) else jmpCondToX64 cond) dest).bytes.size) G := by
    refine ExecSteps.trans r (fun t h => ?_)
    have hl := loadedX64_of_same_mem_pkru hat.2 (by rw [h.1.proc_eq]) h.1.pkru_eq
    refine (jcc_either_rel8_or_rel32_spec a.profile t base _ _ _ _ _ hl h.1.rip_eq h.1.tf_false
      (fun _ => (hl _ hin).1) (Nat.lt_of_le_of_lt (Nat.le_trans (small _) hb2) hsize)
      (Nat.lt_of_le_of_lt (Nat.le_trans (small _) hv.1) hsize) site).mono (fun t' h2 => ?_)
    have h3 := h.1.trans h2
    have hc' : ({ t.cpu.rflags with rf := false } : Rflags).cond
        (if inv then invertCond (jmpCondToX64 cond) else jmpCondToX64 cond).code =
        (tkn != inv) := by
      rw [rflags_cond_rf_false]
      cases inv
      · simp [h.2]
      · simp [rflags_cond_invertCond, h.2]
    rw [hc', h.1.gprs_eq] at h3
    cases hx : (tkn != inv) <;> (rw [hx] at h3; exact h3)
  obtain ⟨mt, hstep, he⟩ := condEnd_of_run (back := 0) hrel.1 hat.2 r2
    (fun r h0 _ => (hk1 r h0).trans (hk0 r h0))
    (by rw [hk1 _ (by decide), hk0 _ (by decide)]; exact (BitVec.add_zero _).symm)
  refine ⟨_, mt, _, hj.guest hcu hpc hcold hop, rfl, rfl, rfl, rfl, hstep,
    ⟨x64SimRel_of_regs he.sim rfl, ?_⟩, he.at_, he.kept rfl rfl rfl w0 w1⟩
  rw [he.meter, hrel.2]
  have h := cu_refund_step st.vm.cu n
  rw [h]
  exact BitVec.add_zero _

#trjitt_verify_axioms condBuf_cmp64Imm
#trjitt_verify_axioms condBuf_cmp32Imm
#trjitt_verify_axioms condBuf_cmp64Reg
#trjitt_verify_axioms condBuf_cmp32Reg
#trjitt_verify_axioms condBuf_and
#trjitt_verify_axioms DecBuf.run
#trjitt_verify_axioms cond_host
#trjitt_verify_axioms jcc_emitX64Op
#trjitt_verify_axioms jcc_emitX64Op_redirect

end Trjitt.Backend.X64OpSimLatch
