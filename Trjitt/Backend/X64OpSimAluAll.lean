import Trjitt.Backend.X64OpSimDivMacro

/-!
# Every ALU slot of the x86-64 backend

`alu_emitX64Op` is the slot simulation of every ALU slot that cannot trap, together with `lddw`
and `endian`: 32- and 64-bit, register and immediate, sources in `r0..r10`, any spill flags. Its
effect is `WinsKept` at the bound `opClobbersWinRegs` gives. With
`X64OpSimDivMacro.div_emitX64Op` it covers every ALU form an operand-well-formed program holds,
except `add64 r10, imm`.
-/

namespace Trjitt.Backend.X64OpSimAluAll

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
open Trjitt.Backend.X64FusedTest (low32_toUInt64)
open Trjitt.Emit.ConstDiv
open Trjitt.Backend.Arm64OpSim (stepPackedIr_alu64Reg)
open Trjitt.Backend.Arm64SliceSim (wrote charged stepPackedIr_hot guest_alu64Imm)

/-! ## Reading the source operand from the middle of a run -/

/-- Appending what `resolveGuestSrc` emits to a run that has not moved `rsp` or, for a source in
    `r0..r9`, that source's register. -/
theorem Run.src {a : X64Arch} {base : Addr} {img : ByteArray} {st : PackedIrState}
    {ms : X64Arch.MachineState} {n : Int} {k off : Nat} {G : Gprs} {src : Sbpf.Reg}
    (h : Run a.profile base ms.1 k off G) (scratch : X64Reg)
    (hsrc : SrcOk a.profile.feat ms.1 st.vm src) (hrel : X64Boundary ms.1 st n)
    (hload : CodeBuf.LoadedX64 a.profile.feat ms.1 base img)
    (hsp : G.get rsp = ms.1.cpu.gpr.get rsp)
    (hreg : src.toNat < 10 → G.get (hostRegOf src) = ms.1.cpu.gpr.get (hostRegOf src))
    (hb : X64BytesAt img off ((srcBytes src scratch).map byteToU8)) :
    ∃ k' G', Run a.profile base ms.1 k' (off + (srcBytes src scratch).length) G' ∧
      G'.get (srcReg src scratch) = (st.vm.getReg src).toBitVec ∧
      (∀ r, r ≠ scratch → G'.get r = G.get r) ∧ (src.toNat < 10 → G' = G) := by
  unfold srcBytes srcReg at *
  rcases hsrc with hlt | ⟨rfl, hac, sp, o, hperm, hin, hea, hval⟩
  · simp only [hlt, ↓reduceIte] at hb ⊢
    refine ⟨k, G, h, ?_, fun _ _ => rfl, fun _ => rfl⟩
    rw [hreg hlt, hostRegOf_lt hlt]
    exact x64SimRel_read hrel.1 hlt
  · have h10 : ¬ (10 : Sbpf.Reg).toNat < 10 := by decide
    simp only [h10, ↓reduceIte] at hb ⊢
    refine ⟨k + 1, G.set scratch (load64 ms.1.proc.mm.mem (Addr.add sp.base o)), ?_, ?_,
      fun r hr => gprs_get_set_ne _ (Ne.symm hr) _, fun h => absurd h (by decide)⟩
    · refine ExecSteps.trans h (fun s1 h1 => ?_)
      have hl1 := loadedX64_of_same_mem_pkru hload (by rw [h1.proc_eq]) h1.pkru_eq
      refine (step_mov64rm_ac a.profile s1 scratch rsp frameOffGuestR10 sp o h1.tf_false
        (by rw [h1.ac_eq]; exact hac)
        (x86_spanPerm_of_same_mem_pkru hperm (by rw [h1.proc_eq]) h1.pkru_eq) hin
        (by rw [← hea, h1.gprs_eq, hsp]; rfl)
        (by rw [h1.rip_eq]; exact zellic_bytesAt_of_x64BytesAt_enc hl1 hb)).mono (fun t ht => ?_)
      have h3 := h1.trans ht.base
      rw [h1.rip_eq, addr_add_add, h1.gprs_eq, h1.proc_eq] at h3
      exact h3
    · rw [gprs_get_set_self]
      exact hval

theorem hostRegOf_ne {src : Sbpf.Reg} (h : src.toNat < 10) :
    hostRegOf src ≠ rax ∧ hostRegOf src ≠ rcx ∧ hostRegOf src ≠ rdx ∧ hostRegOf src ≠ rsp := by
  rw [hostRegOf_lt h]
  exact ⟨hostReg_ne_rax _, hostReg_ne_rcx _, hostReg_ne_rdx _, X64IsaLemmas.hostReg_ne_rsp _⟩

/-! ## 64-bit register forms -/

section Seqs

variable (prof : Profile)

def iShift64cl (op : X64ShiftOp) (dst : X64Reg) : RegInsn prof :=
  .set1 (shift64cl op dst) dst
    (fun g => evalX64Shift op (g.get dst) (((g.get rcx).setWidth 8).toNat % 64))
    (fun s htf hb => step_shift64cl prof s op dst htf hb)

theorem emits_shift64cl (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) :
    Emits b (emitShift64cl b op dst) [iShift64cl prof op dst] :=
  .one _ (emitShift64cl_bytes b op dst) rfl

/-- The instructions `emitX64Alu64RegPure` appends. -/
def alu64RegSeq (op : AluOp) (D S : X64Reg) : List (RegInsn prof) :=
  match op with
  | .add => [iAlu64rr prof .add (by decide) D S]
  | .sub => [iAlu64rr prof .sub (by decide) D S]
  | .mul => [iImul64rr prof D S]
  | .or => [iAlu64rr prof .or (by decide) D S]
  | .and => [iAlu64rr prof .and (by decide) D S]
  | .xor => [iAlu64rr prof .xor (by decide) D S]
  | .mov => if D == S then [] else [iMov64rr prof D S]
  | .neg => [iNeg64 prof D]
  | .lsh => [iMov64rr prof rcx S, iShift64cl prof .shl D]
  | .rsh => [iMov64rr prof rcx S, iShift64cl prof .shr D]
  | .arsh => [iMov64rr prof rcx S, iShift64cl prof .sar D]
  | .uhmul => [iMov64rr prof rax D, iMul64 prof S, iMov64rr prof D rdx]
  | .shmul => [iMov64rr prof rax D, iImul64Wide prof S, iMov64rr prof D rdx]
  | _ => []

theorem emits_alu64Reg (b : CodeBuf) {op : AluOp} (hok : IsPureAlu64Reg op) (D S : X64Reg) :
    Emits b (emitX64Alu64RegPure b op D S).1 (alu64RegSeq prof op D S) ∧
    (emitX64Alu64RegPure b op D S).2 = (isHiMul op, isVarShift op) := by
  cases op with
  | add => exact ⟨emits_alu64rr prof b .add (by decide) D S, rfl⟩
  | sub => exact ⟨emits_alu64rr prof b .sub (by decide) D S, rfl⟩
  | or => exact ⟨emits_alu64rr prof b .or (by decide) D S, rfl⟩
  | and => exact ⟨emits_alu64rr prof b .and (by decide) D S, rfl⟩
  | xor => exact ⟨emits_alu64rr prof b .xor (by decide) D S, rfl⟩
  | mul => exact ⟨emits_imul64rr prof b D S, rfl⟩
  | neg => exact ⟨emits_neg64 prof b D, rfl⟩
  | lsh => exact ⟨(emits_mov64rr prof b rcx S).cons (emits_shift64cl prof _ .shl D), rfl⟩
  | rsh => exact ⟨(emits_mov64rr prof b rcx S).cons (emits_shift64cl prof _ .shr D), rfl⟩
  | arsh => exact ⟨(emits_mov64rr prof b rcx S).cons (emits_shift64cl prof _ .sar D), rfl⟩
  | uhmul => exact ⟨(emits_mov64rr prof b rax D).cons ((emits_mul64 prof _ S).cons
        (emits_mov64rr prof _ D rdx)), rfl⟩
  | shmul => exact ⟨(emits_mov64rr prof b rax D).cons ((emits_imul64Wide prof _ S).cons
        (emits_mov64rr prof _ D rdx)), rfl⟩
  | mov =>
    simp only [emitX64Alu64RegPure, alu64RegSeq]
    split
    · exact ⟨Emits.nil b, rfl⟩
    · exact ⟨emits_mov64rr prof b D S, rfl⟩
  | hor64 | div | mod | sdiv | smod => exact hok.elim

theorem alu64Reg_pre (op : AluOp) (D S : X64Reg) (g : Gprs) :
    RegInsn.Pre (alu64RegSeq prof op D S) g := by
  cases op <;> simp only [alu64RegSeq] <;> first
    | trivial
    | exact ⟨trivial, trivial⟩
    | exact ⟨trivial, trivial, trivial⟩
    | exact ⟨trivial, trivial, trivial, trivial⟩
    | (split <;> first | trivial | exact ⟨trivial, trivial⟩)

theorem alu64Reg_within (op : AluOp) (d : Fin 10) (S : X64Reg) (c1 : Bool)
    (h1 : isVarShift op = true → c1 = true) :
    RegInsn.Within (footprint d (isHiMul op) c1) (alu64RegSeq prof op (hostReg d) S) := by
  cases op <;> simp only [alu64RegSeq, isHiMul] <;> first
    | trivial
    | exact ⟨fp_dst d _ _, trivial⟩
    | (rw [h1 rfl]; exact ⟨fp_rcx d _, fp_dst d _ _, trivial⟩)
    | exact ⟨fp_rax d _ _, fp_rax_rdx d _, fp_dst d _ _, trivial⟩
    | (split <;> first | trivial | exact ⟨fp_dst d _ _, trivial⟩)

/-- **The register sequence computes `evalAlu64`** for a source operand in any host register the
    sequence does not overwrite before reading it. -/
theorem alu64Reg_val (ver : Version) {op : AluOp} (hok : IsPureAlu64Reg op) (d : Fin 10)
    {S : X64Reg} (hS : isHiMul op = true → S ≠ rax) (x y v : UInt64)
    (hv : evalAlu64 ver op false x y = some v) (g : Gprs)
    (hgd : g.get (hostReg d) = x.toBitVec) (hgs : g.get S = y.toBitVec) :
    (RegInsn.run (alu64RegSeq prof op (hostReg d) S) g).get (hostReg d) = v.toBitVec := by
  have n0 := (hostReg_ne_rax d).symm
  have n1 := (hostReg_ne_rcx d).symm
  cases op <;> first
    | exact hok.elim
    | skip
  case uhmul =>
    have hS' := (hS rfl).symm
    cases hv
    simp only [alu64RegSeq, RegInsn.run_cons, RegInsn.run_nil, iMov64rr, iMul64, RegInsn.set1,
      RegInsn.set2, gprs_get_set_self, gprs_get_set_ne _ hS', hgd, hgs]
    exact (uhmul_toBitVec x y).symm
  case shmul =>
    have hS' := (hS rfl).symm
    rw [eval64_shmul] at hv
    cases hv
    simp only [alu64RegSeq, RegInsn.run_cons, RegInsn.run_nil, iMov64rr, iImul64Wide, RegInsn.set1,
      RegInsn.set2, gprs_get_set_self, gprs_get_set_ne _ hS', hgd, hgs]
    exact (shmul_toBitVec x y).symm
  case mov =>
    cases hv
    simp only [alu64RegSeq]
    split
    · rename_i h
      rw [beq_iff_eq.mp h]
      exact hgs
    · simp only [RegInsn.run_cons, RegInsn.run_nil, iMov64rr, RegInsn.set1, gprs_get_set_self, hgs]
  case sub =>
    have hv' : some (x - y) = some v := by simpa [evalAlu64] using hv
    cases hv'
    simp only [alu64RegSeq, RegInsn.run_cons, RegInsn.run_nil, iAlu64rr, RegInsn.set1,
      gprs_get_set_self, hgd, hgs]
    rfl
  case lsh =>
    cases hv
    simp only [alu64RegSeq, RegInsn.run_cons, RegInsn.run_nil, iMov64rr, iShift64cl, RegInsn.set1,
      gprs_get_set_self, gprs_get_set_ne _ n1, hgd, hgs]
    exact (uint64_shl_and63_toBitVec x y).symm
  case rsh =>
    cases hv
    simp only [alu64RegSeq, RegInsn.run_cons, RegInsn.run_nil, iMov64rr, iShift64cl, RegInsn.set1,
      gprs_get_set_self, gprs_get_set_ne _ n1, hgd, hgs]
    exact (uint64_shr_and63_toBitVec x y).symm
  case arsh =>
    cases hv
    simp only [alu64RegSeq, RegInsn.run_cons, RegInsn.run_nil, iMov64rr, iShift64cl, RegInsn.set1,
      gprs_get_set_self, gprs_get_set_ne _ n1, hgd, hgs]
    exact (arsh64_toBitVec x y).symm
  all_goals
    cases hv
    simp only [alu64RegSeq, RegInsn.run_cons, RegInsn.run_nil, iAlu64rr, iImul64rr, iNeg64,
      RegInsn.set1, gprs_get_set_self, hgd, hgs]
    rfl

/-! ## 64-bit immediate forms -/

/-- The instructions `emitX64Alu64Imm` appends for an operation that cannot trap. -/
def alu64ImmAll (ver : Version) (op : AluOp) (D : X64Reg) (imm : Int32) : List (RegInsn prof) :=
  let shift (sop : X64ShiftOp) : List (RegInsn prof) :=
    if (imm.toUInt32.toUInt8 &&& 63) == 0 then []
    else [iShift64imm prof sop D (imm.toUInt32.toUInt8 &&& 63)]
  match op with
  | .add => if imm == 0 then [] else [iAlu64ri prof .add (by decide) D imm]
  | .sub => if ver.swapSubImm then alu64ImmSeq prof .sub D imm
      else if imm == 0 then [] else [iAlu64ri prof .sub (by decide) D imm]
  | .or => if imm == 0 then [] else [iAlu64ri prof .or (by decide) D imm]
  | .xor => if imm == 0 then [] else [iAlu64ri prof .xor (by decide) D imm]
  | .and => [iAlu64ri prof .and (by decide) D imm]
  | .mul => [iImul64rri prof D D imm]
  | .mov => sext32Seq prof D imm
  | .neg => [iNeg64 prof D]
  | .lsh => shift .shl
  | .rsh => shift .shr
  | .arsh => shift .sar
  | op => alu64ImmSeq prof op D imm

theorem emits_alu64ImmAll (ver : Version) (b : CodeBuf) {op : AluOp} (hok : NoTrap op)
    (d : Fin 10) (imm : Int32) :
    Emits b (emitX64Alu64Imm ver b op d.val.toUInt8 imm 0 0).1
      (alu64ImmAll prof ver op (hostReg d) imm) ∧
    (emitX64Alu64Imm ver b op d.val.toUInt8 imm 0 0).2 = (isHiMul op, false) := by
  cases op
  case div => exact hok.elim
  case mod => exact hok.elim
  case sdiv => exact hok.elim
  case smod => exact hok.elim
  case hor64 => exact emits_alu64ImmRest prof ver b (op := .hor64) trivial d imm
  case uhmul => exact emits_alu64ImmRest prof ver b (op := .uhmul) trivial d imm
  case shmul => exact emits_alu64ImmRest prof ver b (op := .shmul) trivial d imm
  case sub =>
    by_cases hsw : ver.swapSubImm = true
    · have h := emits_alu64ImmRest prof ver b (op := .sub) hsw d imm
      simp only [alu64ImmAll, hsw, ↓reduceIte]
      exact h
    · simp only [emitX64Alu64Imm, emitX64Alu64ImmPure, fin10_not_ge10 d, ↓reduceIte, hsw,
        hostRegOf_fin10, alu64ImmAll, isHiMul, Bool.false_eq_true]
      split
      · exact ⟨Emits.nil b, trivial⟩
      · exact ⟨emits_alu64ri prof b .sub (by decide) _ imm, trivial⟩
  all_goals
    simp only [emitX64Alu64Imm, emitX64Alu64ImmPure, fin10_not_ge10 d, ↓reduceIte,
      hostRegOf_fin10, alu64ImmAll, isHiMul]
  case mul => exact ⟨emits_imul64rri prof b _ _ imm, trivial⟩
  case and => exact ⟨emits_alu64ri prof b .and (by decide) _ imm, trivial⟩
  case mov => exact ⟨emits_sext32 prof b _ imm, trivial⟩
  case neg => exact ⟨emits_neg64 prof b _, trivial⟩
  all_goals split
  all_goals first
    | exact ⟨Emits.nil b, trivial⟩
    | exact ⟨emits_alu64ri prof b _ (by decide) _ imm, trivial⟩
    | exact ⟨emits_shift64imm prof b _ _ _, trivial⟩

theorem alu64ImmAll_pre (ver : Version) (op : AluOp) (D : X64Reg) (imm : Int32) (g : Gprs) :
    RegInsn.Pre (alu64ImmAll prof ver op D imm) g := by
  have h := pre_alu64ImmRest prof
  cases op <;> simp only [alu64ImmAll] <;> first
    | exact h _ D imm g
    | exact pre_sext32 prof D imm g
    | exact ⟨trivial, trivial⟩
    | (split <;> first | trivial | exact ⟨trivial, trivial⟩)
    | (split
       · exact h _ D imm g
       · split <;> first | trivial | exact ⟨trivial, trivial⟩)

theorem alu64ImmSeq_within (op : AluOp) (d : Fin 10) (imm : Int32) (c1 : Bool) :
    RegInsn.Within (footprint d (isHiMul op) c1) (alu64ImmSeq prof op (hostReg d) imm) := by
  cases op <;> simp only [alu64ImmSeq, isHiMul] <;> first
    | trivial
    | exact ⟨fp_rax d _ _, fp_rax_rdx d _, fp_dst d _ _, trivial⟩
    | exact RegInsn.within_append _ _ (within_sext32 prof rax imm (fp_rax d _ _))
        ⟨fp_rax_rdx d _, fp_dst d _ _, trivial⟩
    | (split
       · exact ⟨fp_dst d _ _, trivial⟩
       · exact RegInsn.within_append _ _ (within_sext32 prof rax imm (fp_rax d _ _))
          ⟨fp_rax d _ _, fp_dst d _ _, trivial⟩)
    | (split
       · trivial
       · exact ⟨fp_rax d _ _, fp_rax d _ _, fp_dst d _ _, trivial⟩)

theorem alu64ImmAll_within (ver : Version) (op : AluOp) (d : Fin 10) (imm : Int32) (c1 : Bool) :
    RegInsn.Within (footprint d (isHiMul op) c1) (alu64ImmAll prof ver op (hostReg d) imm) := by
  cases op <;> simp only [alu64ImmAll] <;> first
    | exact alu64ImmSeq_within prof _ d imm c1
    | exact within_sext32 prof _ imm (fp_dst d _ _)
    | exact ⟨fp_dst d _ _, trivial⟩
    | (split <;> first | trivial | exact ⟨fp_dst d _ _, trivial⟩)
    | (split
       · exact alu64ImmSeq_within prof .sub d imm c1
       · split <;> first | trivial | exact ⟨fp_dst d _ _, trivial⟩)

theorem noTrap64_some (ver : Version) {op : AluOp} (h : NoTrap op) (isImm : Bool) (x y : UInt64) :
    ∃ v, evalAlu64 ver op isImm x y = some v := by
  cases op <;> first
    | exact h.elim
    | exact ⟨_, rfl⟩
    | (simp only [evalAlu64]; split <;> exact ⟨_, rfl⟩)

theorem alu64ImmAll_val (ver : Version) {op : AluOp} (hok : NoTrap op) (d : Fin 10)
    (imm : Int32) (x v : UInt64) (hv : evalAlu64 ver op true x (sext32To64 imm) = some v)
    (g : Gprs) (hg : g.get (hostReg d) = x.toBitVec) :
    (RegInsn.run (alu64ImmAll prof ver op (hostReg d) imm) g).get (hostReg d) = v.toBitVec := by
  have hsx := sext32To64_toBitVec imm
  have h0 : ∀ {w : UInt64}, (imm == 0) = true → w = x → g.get (hostReg d) = w.toBitVec :=
    fun _ h => by rw [h]; exact hg
  have hz : (imm == 0) = true → sext32To64 imm = 0 := fun h => by
    rw [beq_iff_eq.mp h]; exact sext32_zero
  have hsh : ∀ {aop : AluOp} {sop : X64ShiftOp} {f : UInt64 → UInt64 → UInt64},
      immShiftForm aop sop f → evalAlu64 ver aop true x (sext32To64 imm) = some v →
      (RegInsn.run (if (imm.toUInt32.toUInt8 &&& 63) == 0 then []
        else [iShift64imm prof sop (hostReg d) (imm.toUInt32.toUInt8 &&& 63)]) g).get
        (hostReg d) = v.toBitVec := by
    intro aop sop f hf hv
    obtain ⟨e1, e2⟩ := immShift_eval ver hf x imm
    have e3 := Option.some.inj (e1.symm.trans hv)
    rw [← e3, e2]
    split
    · rename_i h
      rw [beq_iff_eq.mp h]
      exact hg.trans (evalX64Shift_zero sop _).symm
    · simp only [RegInsn.run_cons, RegInsn.run_nil, iShift64imm, RegInsn.set1, gprs_get_set_self,
        hg]
  cases op
  case div => exact hok.elim
  case mod => exact hok.elim
  case sdiv => exact hok.elim
  case smod => exact hok.elim
  case hor64 => exact alu64ImmSeq_val prof ver (op := .hor64) trivial d imm x v hv g hg
  case uhmul => exact alu64ImmSeq_val prof ver (op := .uhmul) trivial d imm x v hv g hg
  case shmul => exact alu64ImmSeq_val prof ver (op := .shmul) trivial d imm x v hv g hg
  case lsh => exact hsh (Or.inl ⟨rfl, rfl, rfl⟩) hv
  case rsh => exact hsh (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hv
  case arsh => exact hsh (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hv
  case sub =>
    by_cases hsw : ver.swapSubImm = true
    · simp only [alu64ImmAll, hsw, ↓reduceIte]
      exact alu64ImmSeq_val prof ver (op := .sub) hsw d imm x v hv g hg
    · have hv' : some (x - sext32To64 imm) = some v := by simpa [evalAlu64, hsw] using hv
      cases hv'
      simp only [alu64ImmAll, hsw, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i h
        exact h0 h (by rw [hz h]; exact UInt64.sub_zero x)
      · simp only [RegInsn.run_cons, RegInsn.run_nil, iAlu64ri, RegInsn.set1, gprs_get_set_self,
          hg, ← hsx]
        rfl
  case mov =>
    cases hv
    simp only [alu64ImmAll, sext32Seq_run, gprs_get_set_self]
  case add =>
    cases hv
    simp only [alu64ImmAll]
    split
    · rename_i h
      exact h0 h (by rw [hz h]; exact UInt64.add_zero x)
    · simp only [RegInsn.run_cons, RegInsn.run_nil, iAlu64ri, RegInsn.set1, gprs_get_set_self, hg,
        ← hsx]
      rfl
  case or =>
    cases hv
    simp only [alu64ImmAll]
    split
    · rename_i h
      exact h0 h (by rw [hz h]; exact UInt64.or_zero)
    · simp only [RegInsn.run_cons, RegInsn.run_nil, iAlu64ri, RegInsn.set1, gprs_get_set_self, hg,
        ← hsx]
      rfl
  case xor =>
    cases hv
    simp only [alu64ImmAll]
    split
    · rename_i h
      exact h0 h (by rw [hz h]; exact UInt64.xor_zero)
    · simp only [RegInsn.run_cons, RegInsn.run_nil, iAlu64ri, RegInsn.set1, gprs_get_set_self, hg,
        ← hsx]
      rfl
  all_goals
    cases hv
    simp only [alu64ImmAll, RegInsn.run_cons, RegInsn.run_nil, iAlu64ri, iImul64rri, iNeg64,
      RegInsn.set1, gprs_get_set_self, hg, ← hsx]
    rfl

end Seqs

/-! ## Slots -/

/-- **A slot that ends in a register sequence.** A run reached cursor `b1` with registers that
    differ from the start only in scratch registers the footprint allows; the sequence `is` and
    the window reload finish the slot. -/
theorem slot_of_tail (a : X64Arch) (base : Addr) {b1 b2 cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {n : Int} {next k : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {d : Fin 10} {v : UInt64} {G : Gprs}
    (c0 c1 w0 w1 : Bool) (is : List (RegInsn a.profile))
    (hrel : X64Boundary ms.1 st (n + 1))
    (guest : stepPackedIr ir sys st = .cont (wrote st d.val.toUInt8 v next))
    (hload : CodeBuf.LoadedX64 a.profile.feat ms.1 base (finalizeX64CodeBuf cb offs ptid).1)
    (hrun : Run a.profile base ms.1 k (x64RemapOff cb offs b1.bytes.size) G)
    (hkeep : ∀ r : X64Reg, ((footprint d c0 c1 &&& FrameSpec.regBit r.val) == 0) = true →
      G.get r = ms.1.cpu.gpr.get r)
    (hemit : Emits b1 b2 is) (hwithin : RegInsn.Within (footprint d c0 c1) is)
    (hpre : RegInsn.Pre is G) (hval : (RegInsn.run is G).get (hostReg d) = v.toBitVec)
    (hw : CodeBufFixupsWf b1) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (reloadWindows b2 c0 c1 w0 w1) cb) :
    SlotStep a (QuietWins a.profile.feat c0 c1 w0 w1) base (finalizeX64CodeBuf cb offs ptid).1 ir
      sys st ms n next (x64RemapOff cb offs (reloadWindows b2 c0 c1 w0 w1).bytes.size) := by
  obtain ⟨e2b, e2f⟩ := reloadWindows_emits b2 c0 c1 w0 w1
  have x1 := (X64Ext.of_pure (b := b2)
    (by rw [e2b]; exact CodeBuf.isPrefix_pushBytes _ _) e2f).trans ext
  obtain ⟨p1, o1⟩ := lay_bytes offs ptid hw wf hemit.1 hemit.2 x1
  obtain ⟨p2, o2⟩ := lay_bytes offs ptid (wf_of_seq hemit hw) wf e2b e2f ext
  have r1 := hrun.seq hload is p1 hpre
  rw [← o1] at r1
  rw [o2]
  exact slot_of_run a c0 c1 w0 w1 hrel guest hload r1
    (fun r hr => (RegInsn.run_frame is hwithin _ r hr).trans (hkeep r hr)) hval p2

/-- The cursor after `resolveGuestSrc`, for the layout lemmas. -/
theorem resolve_ext (b : CodeBuf) (src : Sbpf.Reg) (scratch : X64Reg) {cb : CodeBuf}
    (ext : X64Ext (resolveGuestSrc b src scratch).1 cb) :
    X64Ext b cb ∧ (CodeBufFixupsWf b → CodeBufFixupsWf (resolveGuestSrc b src scratch).1) := by
  obtain ⟨h1, h2, -⟩ := resolve_emits b src scratch
  have x := X64Ext.of_pure (b := b) (by rw [h1]; exact CodeBuf.isPrefix_pushBytes _ _) h2
  exact ⟨x.trans ext, fun h => wf_of_ext_count h x (by rw [h2])⟩

/-- **A register-operand slot**: the source operand through `rax`, then a sequence reading it. -/
theorem slot_of_src (a : X64Arch) (base : Addr) {b b2 cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {n : Int} {next : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {d : Fin 10} {src : Sbpf.Reg} {v : UInt64}
    (c0 c1 w0 w1 : Bool) (is : List (RegInsn a.profile))
    (hsrc : SrcOk a.profile.feat ms.1 st.vm src)
    (hrel : X64Boundary ms.1 st (n + 1))
    (guest : stepPackedIr ir sys st = .cont (wrote st d.val.toUInt8 v next))
    (hemit : Emits (resolveGuestSrc b src rax).1 b2 is)
    (hwithin : RegInsn.Within (footprint d c0 c1) is)
    (hpre : ∀ g, RegInsn.Pre is g)
    (hval : ∀ g : Gprs, g.get (hostReg d) = (st.vm.getReg d.val.toUInt8).toBitVec →
      g.get (srcReg src rax) = (st.vm.getReg src).toBitVec →
      (RegInsn.run is g).get (hostReg d) = v.toBitVec)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (reloadWindows b2 c0 c1 w0 w1) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (QuietWins a.profile.feat c0 c1 w0 w1) base (finalizeX64CodeBuf cb offs ptid).1 ir
      sys st ms n next (x64RemapOff cb offs (reloadWindows b2 c0 c1 w0 w1).bytes.size) := by
  obtain ⟨e2b, e2f⟩ := reloadWindows_emits b2 c0 c1 w0 w1
  have x2 := (X64Ext.of_pure (b := b2)
    (by rw [e2b]; exact CodeBuf.isPrefix_pushBytes _ _) e2f).trans ext
  have x1 := ext_of_seq hemit x2
  obtain ⟨-, hw1⟩ := resolve_ext b src rax x1
  obtain ⟨h1, h2, -⟩ := resolve_emits b src rax
  obtain ⟨p1, o1⟩ := lay_bytes offs ptid hw wf h1 h2 x1
  obtain ⟨k, G, r, hS, hk, -⟩ := src_run a rax hsrc hrel hat p1
  rw [← o1] at r
  exact slot_of_tail a base c0 c1 w0 w1 is hrel guest hat.2 r
    (fun r hr => hk r (footprint_ne_rax d _ _ r hr)) hemit hwithin (hpre G)
    (hval G ((hk _ (hostReg_ne_rax d)).trans (hrel.1.2.2 d)) hS) (hw1 hw) wf ext

/-- The ALU slots that cannot trap, `lddw` and `endian`, with a destination in `r0..r9` and any
    source register. -/
inductive AluSlot : IrOpView → Prop
  | reg64 (op : AluOp) (d : Fin 10) (src : Sbpf.Reg) : IsPureAlu64Reg op →
      AluSlot (.alu64Reg op d.val.toUInt8 src)
  | reg32 (op : AluOp) (d : Fin 10) (src : Sbpf.Reg) : Alu32Pure op →
      AluSlot (.alu32Reg op d.val.toUInt8 src)
  | imm64 (op : AluOp) (d : Fin 10) (imm : Int32) : NoTrap op →
      AluSlot (.alu64Imm op d.val.toUInt8 imm)
  | imm32 (op : AluOp) (d : Fin 10) (imm : Int32) : Alu32Pure op →
      AluSlot (.alu32Imm op d.val.toUInt8 imm)
  | lddw (d : Fin 10) (imm : UInt64) : AluSlot (.lddw d.val.toUInt8 imm)
  | endian (k : EndianKind) (d : Fin 10) : AluSlot (.endian k d.val.toUInt8)
  /-- Unsigned division by a constant other than zero, `q` for the quotient. -/
  | udiv64 (q : Bool) (d : Fin 10) (imm : Int32) : imm ≠ 0 → AluSlot (.alu64Imm (divOp false q) d.val.toUInt8 imm)
  | udiv32 (q : Bool) (d : Fin 10) (imm : Int32) : imm ≠ 0 → AluSlot (.alu32Imm (divOp false q) d.val.toUInt8 imm)

theorem emits_alu32RegG (prof : Profile) (ver : Version) (b : CodeBuf) {op : AluOp}
    (hok : Alu32Pure op) (d : Fin 10) (src : Sbpf.Reg) (z o : UInt32) :
    Emits (resolveGuestSrc b src rax).1 (emitX64Alu32Reg ver b op d.val.toUInt8 src z o).1
      (alu32RegSeq prof ver op (hostReg d) (srcReg src rax)) ∧
    (emitX64Alu32Reg ver b op d.val.toUInt8 src z o).2 = (false, isVarShift op) := by
  obtain ⟨-, -, h3⟩ := resolve_emits b src rax
  cases op <;> first
    | exact hok.elim
    | (simp only [emitX64Alu32Reg, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, h3]
       generalize (resolveGuestSrc b src rax).1 = b1
       generalize srcReg src rax = S
       simp only [alu32RegSeq, isVarShift])
  case add => exact ⟨(emits_alu32rr prof b1 .add (by decide) _ S).cons (emits_ext32 prof ver _ _), trivial⟩
  case sub => exact ⟨(emits_alu32rr prof b1 .sub (by decide) _ S).cons (emits_ext32 prof ver _ _), trivial⟩
  case mul =>
    refine ⟨(emits_imul32rr prof b1 _ S).cons ?_, trivial⟩
    split
    · exact Emits.nil _
    · exact emits_ext32 prof ver _ _
  case or => exact ⟨emits_alu32rr prof b1 .or (by decide) _ S, trivial⟩
  case and => exact ⟨emits_alu32rr prof b1 .and (by decide) _ S, trivial⟩
  case xor => exact ⟨emits_alu32rr prof b1 .xor (by decide) _ S, trivial⟩
  case mov =>
    split
    · exact ⟨emits_movsxd prof b1 _ S, rfl⟩
    · exact ⟨emits_mov32rr prof b1 _ S, rfl⟩
  case neg => exact ⟨emits_neg32 prof b1 _, trivial⟩
  case lsh => exact ⟨(emits_mov64rr prof b1 rcx S).cons (emits_shift32cl prof _ .shl _), trivial⟩
  case rsh => exact ⟨(emits_mov64rr prof b1 rcx S).cons (emits_shift32cl prof _ .shr _), trivial⟩
  case arsh => exact ⟨(emits_mov64rr prof b1 rcx S).cons (emits_shift32cl prof _ .sar _), trivial⟩

theorem alu32Reg_within (prof : Profile) (ver : Version) (op : AluOp) (d : Fin 10) (S : X64Reg) :
    RegInsn.Within (footprint d false (isVarShift op)) (alu32RegSeq prof ver op (hostReg d) S) := by
  have he : ∀ c1, RegInsn.Within (footprint d false c1) (ext32Seq prof ver (hostReg d)) := by
    intro c1
    unfold ext32Seq
    split
    · trivial
    · exact ⟨fp_dst d _ _, trivial⟩
  cases op <;> simp only [alu32RegSeq, isVarShift] <;> first
    | trivial
    | exact ⟨fp_dst d _ _, trivial⟩
    | exact ⟨fp_dst d _ _, he _⟩
    | exact ⟨fp_rcx d _, fp_dst d _ _, trivial⟩
    | (split <;> exact ⟨fp_dst d _ _, trivial⟩)
    | (refine ⟨fp_dst d _ _, ?_⟩; split <;> first | trivial | exact he _)

theorem alu32Imm_within (prof : Profile) (ver : Version) (op : AluOp) (d : Fin 10) (imm : Int32) :
    RegInsn.Within (footprint d false false) (alu32ImmSeq prof ver op (hostReg d) imm) := by
  have he : RegInsn.Within (footprint d false false) (ext32Seq prof ver (hostReg d)) := by
    unfold ext32Seq
    split
    · trivial
    · exact ⟨fp_dst d _ _, trivial⟩
  cases op <;> simp only [alu32ImmSeq, shift32ImmSeq] <;> first
    | trivial
    | exact ⟨fp_dst d _ _, trivial⟩
    | exact ⟨fp_dst d _ _, he⟩
    | (split <;> exact ⟨fp_dst d _ _, trivial⟩)
    | (refine ⟨fp_dst d _ _, ?_⟩; split <;> first | trivial | exact he)
    | (refine RegInsn.within_append _ _ ?_ he
       split
       · split
         · exact ⟨fp_dst d _ _, trivial⟩
         · exact ⟨fp_rax d _ _, fp_rax d _ _, fp_dst d _ _, trivial⟩
       · exact ⟨fp_dst d _ _, trivial⟩)

/-- What `emitX64Alu64Reg` appends for an operation that is not a high multiply. -/
theorem alu64Reg_form (b : CodeBuf) {op : AluOp} (hok : IsPureAlu64Reg op)
    (hhi : isHiMul op = false) (d : Fin 10) (src : Sbpf.Reg) (z o : UInt32) :
    emitX64Alu64Reg b op d.val.toUInt8 src z o =
      emitX64Alu64RegPure (resolveGuestSrc b src rax).1 op (hostReg d) (srcReg src rax) := by
  obtain ⟨-, -, h3⟩ := resolve_emits b src rax
  cases op <;> first
    | exact hok.elim
    | exact absurd hhi (by decide)
    | simp only [emitX64Alu64Reg, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, h3]

/-- For a high multiply it reads the source into `rax` and then into `rcx`. -/
theorem alu64Reg_hiForm (b : CodeBuf) {op : AluOp} (hhi : isHiMul op = true) (d : Fin 10)
    (src : Sbpf.Reg) (z o : UInt32) :
    let p := emitX64Alu64RegPure (resolveGuestSrc (resolveGuestSrc b src rax).1 src rcx).1 op
      (hostReg d) (srcReg src rcx)
    emitX64Alu64Reg b op d.val.toUInt8 src z o = (p.1, p.2.1, decide (src.toNat ≥ 10)) := by
  obtain ⟨-, -, h3⟩ := resolve_emits (resolveGuestSrc b src rax).1 src rcx
  cases op <;> first
    | exact absurd hhi (by decide)
    | simp only [emitX64Alu64Reg, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, h3]

/-- Compose the register loads and a supplied sequence with the guest step. The
    caller proves that the sequence computes the same value the guest writes. This
    composition is independent of the particular high-product operation. -/
theorem hiMul_slot (a : X64Arch) (base : Addr) {b b2 cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {n : Int} {next : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {d : Fin 10} {src : Sbpf.Reg} {v : UInt64}
    (w0 w1 : Bool) (is : List (RegInsn a.profile))
    (hsrc : SrcOk a.profile.feat ms.1 st.vm src)
    (hrel : X64Boundary ms.1 st (n + 1))
    (guest : stepPackedIr ir sys st = .cont (wrote st d.val.toUInt8 v next))
    (hemit : Emits (resolveGuestSrc (resolveGuestSrc b src rax).1 src rcx).1 b2 is)
    (hwithin : ∀ c1, RegInsn.Within (footprint d true c1) is)
    (hpre : ∀ g, RegInsn.Pre is g)
    (hval : ∀ g : Gprs, g.get (hostReg d) = (st.vm.getReg d.val.toUInt8).toBitVec →
      g.get (srcReg src rcx) = (st.vm.getReg src).toBitVec →
      (RegInsn.run is g).get (hostReg d) = v.toBitVec)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (reloadWindows b2 true (decide (src.toNat ≥ 10)) w0 w1) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (QuietWins a.profile.feat true (decide (src.toNat ≥ 10)) w0 w1) base
      (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms n next
      (x64RemapOff cb offs (reloadWindows b2 true (decide (src.toNat ≥ 10)) w0 w1).bytes.size) := by
  obtain ⟨e2b, e2f⟩ := reloadWindows_emits b2 true (decide (src.toNat ≥ 10)) w0 w1
  have x2 := (X64Ext.of_pure (b := b2)
    (by rw [e2b]; exact CodeBuf.isPrefix_pushBytes _ _) e2f).trans ext
  have x1' := ext_of_seq hemit x2
  obtain ⟨x1, hw1'⟩ := resolve_ext _ src rcx x1'
  obtain ⟨-, hw1⟩ := resolve_ext b src rax x1
  obtain ⟨h1, h2, -⟩ := resolve_emits b src rax
  obtain ⟨h1', h2', -⟩ := resolve_emits (resolveGuestSrc b src rax).1 src rcx
  obtain ⟨p1, o1⟩ := lay_bytes offs ptid hw wf h1 h2 x1
  obtain ⟨p2, o2⟩ := lay_bytes offs ptid (hw1 hw) wf h1' h2' x1'
  obtain ⟨k, G, r, -, hk, hG⟩ := src_run a rax hsrc hrel hat p1
  rw [← o1] at r
  obtain ⟨k', G', r', hS, hk', hG'⟩ := Run.src r rcx hsrc hrel hat.2 (hk _ (by decide))
    (fun h => by rw [hG h]) p2
  rw [← o2] at r'
  refine slot_of_tail a base true (decide (src.toNat ≥ 10)) w0 w1 is hrel guest hat.2 r'
    (fun r hr => ?_) hemit (hwithin _) (hpre G')
    (hval G' ?_ hS) (hw1' (hw1 hw)) wf ext
  · by_cases hlt : src.toNat < 10
    · rw [hG' hlt, hG hlt]
    · have hc : decide (src.toNat ≥ 10) = true := decide_eq_true (by omega)
      have h1 := footprint_ne_rax d _ _ r hr
      rw [hc] at hr
      rw [hk' r (footprint_ne_win1 d true r hr).symm, hk r h1]
  · rw [hk' _ (hostReg_ne_rcx d), hk _ (hostReg_ne_rax d)]
    exact hrel.1.2.2 d

/-- An emitter's result, then the window reload its clobber bits ask for. -/
def withReload (p : CodeBuf × Bool × Bool) (w0 w1 : Bool) : CodeBuf :=
  reloadWindows (Prod.fst p) (Prod.fst (Prod.snd p)) (Prod.snd (Prod.snd p)) w0 w1

theorem withReload_of {p : CodeBuf × Bool × Bool} {c0 c1 : Bool} (h : p.2 = (c0, c1))
    (w0 w1 : Bool) : withReload p w0 w1 = reloadWindows p.1 c0 c1 w0 w1 := by
  obtain ⟨b, x, y⟩ := p
  cases h
  rfl

/-- **Every ALU slot that cannot trap, `lddw` and `endian`, at the bytes `emitX64Op` emits**, for
    any block debit, consumed-debit count, spill flags, slow-window mode and redirect. -/
theorem alu_emitX64Op (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat} {w0 w1 slow : Bool}
    {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {op : IrOpView} (hs : AluSlot op)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = op)
    (hsrc : ∀ src, aluSrc op = some src → SrcOk a.profile.feat ms.1 st.vm src)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc op paid cuB w0 w1 slow redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (WinsKept a.profile.feat (opClobbersWinRegs op).1 (opClobbersWinRegs op).2 w0 w1)
      base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms n (st.vm.pc + op.slotSpan)
      (x64RemapOff cb offs
        (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc op paid cuB w0 w1 slow redirect).cb.bytes.size) := by
  cases hs with
  | reg64 aop d src hok =>
    obtain ⟨v, hv⟩ := pureAlu64Reg_some ir.version aop hok (st.vm.getReg d.val.toUInt8)
      (st.vm.getReg src)
    have guest := stepPackedIr_alu64Reg (sys := sys) hcu hpc hcold hop hv
    rw [emitX64Op_alu64Reg (pure_noTrap hok)] at ext ⊢
    dsimp only at ext ⊢
    rw [show ∀ dst, emitX64Alu64RegToBuf b aop dst src 0 0 w0 w1 =
      withReload (emitX64Alu64Reg b aop dst src 0 0) w0 w1 from fun _ => rfl] at ext ⊢
    cases hhi : isHiMul aop with
    | false =>
      rw [alu64Reg_form b hok hhi] at ext ⊢
      obtain ⟨hemit, hcl⟩ := emits_alu64Reg a.profile (resolveGuestSrc b src rax).1 hok
        (hostReg d) (srcReg src rax)
      rw [withReload_of (hcl.trans (by rw [hhi]))] at ext ⊢
      have hwi := alu64Reg_within a.profile aop d (srcReg src rax) (isVarShift aop) id
      rw [hhi] at hwi
      refine SlotStep.weaken (fun _ _ _ _ h => h.kept.mono (fun h => by cases h) (fun h => ?_))
        (slot_of_src a base false (isVarShift aop) w0 w1 _ (hsrc src rfl) hrel guest hemit hwi
          (alu64Reg_pre a.profile aop _ _)
          (fun g h1 h2 => alu64Reg_val a.profile ir.version hok d
            (fun h => by rw [hhi] at h; cases h) _ _ v hv g h1 h2) hw wf ext hat)
      cases aop <;> first | rfl | cases h
    | true =>
      rw [alu64Reg_hiForm b hhi] at ext ⊢
      obtain ⟨hemit, hcl⟩ := emits_alu64Reg a.profile
        (resolveGuestSrc (resolveGuestSrc b src rax).1 src rcx).1 hok (hostReg d) (srcReg src rcx)
      have hcl0 : (emitX64Alu64RegPure (resolveGuestSrc (resolveGuestSrc b src rax).1 src rcx).1
          aop (hostReg d) (srcReg src rcx)).2.1 = true := by rw [hcl, hhi]
      rw [hcl0, withReload_of rfl] at ext ⊢
      have hvs : isVarShift aop = false := by cases aop <;> first | rfl | cases hhi
      have hwi : ∀ c1, RegInsn.Within (footprint d true c1)
          (alu64RegSeq a.profile aop (hostReg d) (srcReg src rcx)) := fun c1 => by
        have h := alu64Reg_within a.profile aop d (srcReg src rcx) c1
          (fun h => by rw [hvs] at h; cases h)
        rwa [hhi] at h
      have hne : srcReg src rcx ≠ rax := by
        rcases srcReg_cases src rcx with ⟨i, hi⟩ | hi
        · rw [hi]; exact hostReg_ne_rax i
        · rw [hi]; decide
      have hc : opClobbersWinRegs (.alu64Reg aop d.val.toUInt8 src) = (true, true) := by
        cases aop <;> first | rfl | cases hhi
      rw [hc]
      exact SlotStep.weaken (fun _ _ _ _ h => h.kept.mono (fun _ => rfl) (fun _ => rfl))
        (hiMul_slot a base w0 w1 _ (hsrc src rfl) hrel guest hemit hwi
          (alu64Reg_pre a.profile aop _ _)
          (fun g h1 h2 => alu64Reg_val a.profile ir.version hok d (fun _ => hne) _ _ v hv g h1 h2)
          hw wf ext hat)
  | reg32 aop d src hok =>
    obtain ⟨v, hv⟩ := alu32Pure_some ir.version hok false (st.vm.getReg d.val.toUInt8)
      (st.vm.getReg src)
    have guest := guest_alu32Reg (sys := sys) hcu hpc hcold hop hv
    rw [emitX64Op_alu32Reg (alu32Pure_noTrap hok)] at ext ⊢
    dsimp only at ext ⊢
    rw [show ∀ dst, emitX64Alu32RegToBuf ir.version b aop dst src 0 0 w0 w1 =
      withReload (emitX64Alu32Reg ir.version b aop dst src 0 0) w0 w1 from fun _ => rfl] at ext ⊢
    obtain ⟨hemit, hcl⟩ := emits_alu32RegG a.profile ir.version b hok d src 0 0
    rw [withReload_of hcl] at ext ⊢
    refine SlotStep.weaken (fun _ _ _ _ h => h.kept.mono (fun h => by cases h) (fun h => ?_))
      (slot_of_src a base false (isVarShift aop) w0 w1 _ (hsrc src rfl) hrel guest hemit
        (alu32Reg_within a.profile ir.version aop d _) (pre_alu32Reg a.profile ir.version aop _ _)
        (fun g h1 h2 => alu32RegSeq_val a.profile ir.version hok d _ _ _ v hv g h1 h2)
        hw wf ext hat)
    cases aop <;> first | rfl | cases h
  | imm64 aop d imm hok =>
    obtain ⟨v, hv⟩ := noTrap64_some ir.version hok true (st.vm.getReg d.val.toUInt8)
      (sext32To64 imm)
    have guest := guest_alu64Imm (sys := sys) hcu hpc hcold hop hv
    rw [emitX64Op_alu64Imm hok] at ext ⊢
    dsimp only at ext ⊢
    rw [show ∀ dst, emitX64Alu64ImmToBuf ir.version b aop dst imm 0 0 w0 w1 =
      withReload (emitX64Alu64Imm ir.version b aop dst imm 0 0) w0 w1 from fun _ => rfl] at ext ⊢
    obtain ⟨hemit, hcl⟩ := emits_alu64ImmAll a.profile ir.version b hok d imm
    rw [withReload_of hcl] at ext ⊢
    refine SlotStep.weaken (fun _ _ _ _ h => h.kept.mono (fun h => ?_) (fun h => by cases h))
      (slot_of_seq a base (isHiMul aop) false w0 w1 _ hrel guest hemit
        (alu64ImmAll_within a.profile ir.version aop d imm false)
        (alu64ImmAll_pre a.profile ir.version aop _ imm _)
        (alu64ImmAll_val a.profile ir.version hok d imm _ v hv _ (hrel.1.2.2 d)) hw wf ext hat)
    cases aop <;> first | rfl | cases h
  | imm32 aop d imm hok =>
    obtain ⟨v, hv⟩ := alu32Pure_some ir.version hok true (st.vm.getReg d.val.toUInt8)
      (sext32To64 imm)
    have guest := guest_alu32Imm (sys := sys) hcu hpc hcold hop hv
    rw [emitX64Op_alu32Imm (alu32Pure_noTrap hok)] at ext ⊢
    dsimp only at ext ⊢
    rw [show ∀ dst, emitX64Alu32ImmToBuf ir.version b aop dst imm 0 0 w0 w1 =
      withReload (emitX64Alu32Imm ir.version b aop dst imm 0 0) w0 w1 from fun _ => rfl] at ext ⊢
    obtain ⟨hemit, hcl⟩ := emits_alu32Imm a.profile ir.version b hok d imm
    rw [withReload_of hcl] at ext ⊢
    exact SlotStep.weaken (fun _ _ _ _ h => h.kept.mono (fun h => by cases h)
        (fun h => by cases h))
      (slot_of_seq a base false false w0 w1 _ hrel guest hemit
        (alu32Imm_within a.profile ir.version aop d imm)
        (pre_alu32Imm a.profile ir.version aop _ imm _)
        (alu32ImmSeq_val a.profile ir.version hok d imm _ v hv _ (hrel.1.2.2 d)) hw wf ext hat)
  | lddw d imm =>
    have guest := Arm64SliceSim.guest_lddw (sys := sys) hcu hpc hcold hop
    have hf : (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.lddw d.val.toUInt8 imm) paid cuB w0 w1 slow
        redirect).cb = reloadWindows (emitImm64Compact b (hostReg d) imm) false false w0 w1 := by
      rw [emitX64Op_lddw]
      simp only [emitX64Lddw, fin10_lt10 d, ↓reduceIte, hostRegOf_fin10, reload_ff]
    rw [hf] at ext ⊢
    exact SlotStep.weaken (fun _ _ _ _ h => h.kept)
      (slot_of_seq a base false false w0 w1 _ hrel guest (emits_imm64 a.profile b _ imm)
        (imm64_within a.profile _ imm (fp_dst d _ _)) (imm64_pre a.profile _ imm _)
        (by rw [imm64_run, gprs_get_set_self]) hw wf ext hat)
  | endian k d =>
    rw [emitX64Op_endian] at ext ⊢
    obtain ⟨hem, hoff⟩ := emittedAt_final offs ptid hw (pure_endian _ _ _).1 (pure_endian _ _ _).2
      ext wf
    obtain ⟨mt, hstep, hf, hrip, hload, hsim⟩ := a.of_execSteps
      ((x64Spec_emitX64Endian a.profile defaultZoneMap b _ base _ st.vm k d hem).sound ms.1
        hrel.1.1 ⟨hat.1, hat.2, hrel.1⟩) ms.2
    have hq := quietFrame hf (mask_dstf_hot d)
    have hv : ∀ x, xmmLo mt.1 x = xmmLo ms.1 x := fun x => by unfold xmmLo; rw [hq.vec (by decide)]
    have h0 := hf.gpr x64Win0 ((by decide : ∀ d : Fin 10, (((regBit (hostReg d).val |||
      flagsBit) &&& regBit x64Win0.val) == 0) = true) d)
    have h1 := hf.gpr x64Win1 ((by decide : ∀ d : Fin 10, (((regBit (hostReg d).val |||
      flagsBit) &&& regBit x64Win1.val) == 0) = true) d)
    refine ⟨_, mt, _, guest_endian hcu hpc hcold hop, rfl, rfl,
      by simp [wrote, PackedIrState.setReg, VmState.setReg], rfl, hstep,
      boundary_wrote hrel hsim (hf.gpr x64Cu (mask_dstf_cu d)), ⟨by rw [hoff]; exact hrip, hload⟩,
      ⟨hq, rfl, rfl, ?_⟩, fun _ => h0, fun _ => h1, fun _ h => by rw [h0, h, hv],
      fun _ h => by rw [h1, h, hv]⟩
    exact vmState_getReg_setReg_ne _ d.val.toUInt8 10 _ (fun h => fin10_ne10 d (by rw [← h]; rfl))
  | udiv64 q d imm h0 =>
    have hc : opClobbersWinRegs (.alu64Imm (divOp false q) d.val.toUInt8 imm) = (true, true) := by cases q <;> rfl
    rw [hc, emitX64Op_alu64Imm_trap (divOp_trap false q)] at *
    exact udivImm_slot a base false q w0 w1 hcu hpc hcold hop h0 hrel hw wf rfl ext hat
  | udiv32 q d imm h0 =>
    have hc : opClobbersWinRegs (.alu32Imm (divOp false q) d.val.toUInt8 imm) = (true, true) := by cases q <;> rfl
    rw [hc, emitX64Op_alu32Imm_trap (divOp_trap false q)] at *
    exact udivImm_slot a base true q w0 w1 hcu hpc hcold hop h0 hrel hw wf rfl ext hat

#trjitt_verify_axioms alu64Reg_val
#trjitt_verify_axioms alu64ImmAll_val
#trjitt_verify_axioms slot_of_tail
#trjitt_verify_axioms slot_of_src
#trjitt_verify_axioms hiMul_slot
#trjitt_verify_axioms alu_emitX64Op

end Trjitt.Backend.X64OpSimAluAll
