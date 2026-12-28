-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64ColdForkStep

/-!
# The run of a macro with two prices

`fork_step`: from the host in front of `forkCode`, holding the guest's meter, over the macro or to the guest's halt inside it.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ProofBase Trjitt.Backend.BitVecBridges Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64MemCallProofs (AtWord Boundary)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 sbpfGpr)
open Trjitt.Backend.X64ColdMacro (HaltsAt Alike)
open Trjitt.Backend.X64OpSimMacro (SpanSucc guest_cond_of_eq)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)

open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64BlockRun (Took)
open Trjitt.Backend.Arm64Driver hiding set_size set_get set_get_ne

open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64BlockRun (Took)
open Trjitt.Backend.Arm64Driver hiding set_size set_get set_get_ne
open Trjitt.Backend.Arm64OpSimMacro Trjitt.Backend.Arm64Relocation Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.RegMacro (stopAt nextJcc)
open Trjitt.Backend.X64OpSimMacro (MacroCond spanSucc_wroteSpan spanSucc_setReg2)

open Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64IsaLemmas (sbpfGpr_inj)
open Trjitt.Backend.X64SymRun (cu_lt)

set_option maxHeartbeats 400000
set_option autoImplicit false

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

theorem grew_codeOf : ∀ {l : List L}, plain l = true → ∀ b : CodeBuf, Grew b (codeOf l b)
  | [], _, b => by show Grew b b; infer_instance
  | x :: l, h, b => by
    cases x with
    | w op => exact Grew.trans (inferInstance : Grew b (b.emitArm64Word op)) (grew_codeOf (l := l) h _)
    | fx op t k => exact Grew.trans (inferInstance : Grew b (emitFixupWord b op t k)) (grew_codeOf (l := l) h _)
    | mv rd u => exact Grew.trans (inferInstance : Grew b (emitMovImm64ToBuf b rd u)) (grew_codeOf (l := l) h _)
    | _ => simp only [plain, Bool.false_eq_true] at h

theorem spares_out {m : UInt32} (h : Scratch m) {rn : BitVec 5} (a : rn ∉ slotRegs) (b : rn ≠ 31#5) : Spares m rn := by
  have key : ∀ f : Fin 32, BitVec.ofFin f ∉ slotRegs → BitVec.ofFin f ≠ 31#5 → ((scratchMask &&& regBit f.val) == 0) = true := by decide
  exact h.spares (key rn.toFin a b)

theorem scratch_wide {r0 r1 : UInt8} (h0 : r0.toNat < 10) (h1 : r1.toNat < 10) : Scratch (wideMask r0 r1) :=
  scratch_or (scratch_or (scratch_or (scratch_or scratch_tmp1 (scratch_dst (by omega) (by omega))) scratch_flags) (scratch_dst (by omega) (by omega)))
    (scratch_or scratch_cu (by unfold Scratch; decide))

theorem fork_step (X : Setting ir plan H base fb) {st : PackedIrState} {i : Nat} {s : ArmState} {k : MacroKind} {sp' ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32} {e : EmitEnv} {b : CodeBuf}
    {ooc : UInt32} (L : Live ir plan env base sp ra fb st 0 i s) (hop : ir.getSlot st.vm.pc = .macroOp k sp' ct ca r0 r1 r2 r3 a0 a1) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hk : (condSlot (.macroOp k sp' ct ca r0 r1 r2 r3 a0 a1) || wideSlot (.macroOp k sp' ct ca r0 r1 r2 r3 a0 a1)) = true)
    (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * i) (ext : CodeBufExtends (forkCode ir e st.vm.pc k sp' ct ca r0 r1 r2 r3 a0 a1 ooc b) (fin ir plan).1) :
    Go s fun u => (∃ c next, Took ir sys c st next ∧ next.vm.pc = st.vm.pc + spanOf sp' ∧ next.vm.mem = st.vm.mem ∧
        Live ir plan env base sp ra fb next 0 ((forkCode ir e st.vm.pc k sp' ct ca r0 r1 r2 r3 a0 a1 ooc b).bytes.size / 4) u) ∨
      ∃ vm vm', HaltsAt ir sys .outOfCompute vm' st ∧ Alike .outOfCompute vm vm' ∧ Leaving env (r (.GPR 31#5) s) fb (r (.GPR 30#5) s) (r (.GPR 19#5) s) base (image ir plan) vm s.mem
        (wordOf (fin ir plan).2 ooc) u := by
  have R := X.cov.reloc
  have F := X.cov.fits
  have hok := X.cov.wf.operands _ hpc
  rw [hop] at hok
  simp only [IrOpView.operandOk, Bool.and_eq_true] at hok
  obtain ⟨hok1, hk1⟩ := fork_costs (ver := ir.version) (n := 0) (pc := 0) hk hok.1.1
  have hsm := F.code
  have hpl := plain_price (decodeMacroCu ct) (decodeMacroCu ca) (forkRungs ir st.vm.pc k sp' ct ca) ooc
  have hzs : (forkCode ir e st.vm.pc k sp' ct ca r0 r1 r2 r3 a0 a1 ooc b).bytes.size =
      (emitOpToBuf (b.emitArm64Word (movR 16#5 12#5).op) e st.vm.pc (.macroOp k sp' 1 2 r0 r1 r2 r3 a0 a1)).bytes.size +
        4 * len (priceL (decodeMacroCu ct) (decodeMacroCu ca) (forkRungs ir st.vm.pc k sp' ct ca) ooc) := emitL_size 0 _ (_, #[])
  have g1 : Grew b (b.emitArm64Word (movR 16#5 12#5).op) := inferInstance
  have g2 : Grew (b.emitArm64Word (movR 16#5 12#5).op) (emitOpToBuf (b.emitArm64Word (movR 16#5 12#5).op) e st.vm.pc (.macroOp k sp' 1 2 r0 r1 r2 r3 a0 a1)) := inferInstance
  have hle := ext.bytesPrefix.1
  have ext2 := ((grew_codeOf hpl _).ext (Nat.lt_of_le_of_lt hle hsm)).trans ext
  have ext1 := (g2.ext (Nat.lt_of_le_of_lt ext2.bytesPrefix.1 hsm)).trans ext2
  have w1 := g1.wf (Nat.lt_of_le_of_lt ext1.bytesPrefix.1 hsm) hw
  have w2 := g2.wf (Nat.lt_of_le_of_lt ext2.bytesPrefix.1 hsm) w1
  have z1 : (b.emitArm64Word (movR 16#5 12#5).op).bytes.size = 4 * (i + 1) := by rw [emitArm64Word_size]; omega
  have z2 : (emitOpToBuf (b.emitArm64Word (movR 16#5 12#5).op) e st.vm.pc (.macroOp k sp' 1 2 r0 r1 r2 r3 a0 a1)).bytes.size =
      4 * (i + 1 + measureOpWords e st.vm.pc (.macroOp k sp' 1 2 r0 r1 r2 r3 a0 a1)) := by rw [emitOpToBuf_size, z1]; omega
  have C1 : LAt base (image ir plan) (wordOf (fin ir plan).2) (fin ir plan).2.size i (ws [movR 16#5 12#5]) := placed_plain R F.ids rfl hw hz ext1
  have C2 := placed_plain (base := base) R F.ids hpl w2 z2 ext
  have hct := cu_lt ct
  have hca := cu_lt ca
  have pct := X64OpSim.decodeMacroCu_pos ct
  have pca := X64OpSim.decodeMacroCu_pos ca
  have hsz := L.size
  refine Go.trans ((On.start L.rel.1 L.at').run _ C1 ⟨trivial, trivial⟩) fun u hu => ?_
  have o : ∀ rn, rn ≠ 16#5 → r (.GPR rn) u = r (.GPR rn) s := fun rn h => (hu.gpr rn).trans (up_ne _ _ h)
  have o16 : r (.GPR 16#5) u = st.vm.cu.toBitVec := (hu.gpr _).trans (show r (.GPR 12#5) s = _ from L.rel.2.1.trans (BitVec.sub_zero _))
  have key : ∀ q : Fin 11, sbpfGpr q.val ≠ 16#5 := by decide
  have B1 : Boundary u st 0 := ⟨hu.err, (o _ (by decide)).trans L.rel.2.1, fun q => (o _ (key q)).trans (L.rel.2.2 q)⟩
  -- behind the macro's words
  have rest : ∀ {t : Bool} {m : UInt32} {x : ArmState} {next : PackedIrState} {vmR : VmState}, Scratch m → Arm64Frame defaultZoneMap m 0 u x →
      AtWord base (image ir plan) (i + 1 + measureOpWords e st.vm.pc (.macroOp k sp' 1 2 r0 r1 r2 r3 a0 a1)) x → r (.GPR xCu) x = r (.GPR xCu) u + Arm64CoreSpecs.expectedCuRefund t 1 2 →
      (∀ q : Fin 11, r (.GPR (sbpfGpr q.val)) x = (vmR.getReg q.val.toUInt8).toBitVec) →
      stepPackedIr ir sys st = stepMacroCond { st with coldMidBlock := false } (if t then decodeMacroCu ct else decodeMacroCu ca) (forkStops ir st.vm.pc k sp' ct t) next →
      SpanSucc st next (if t then decodeMacroCu ct else decodeMacroCu ca) vmR → next.vm.pc = st.vm.pc + spanOf sp' →
      Go x fun u => (∃ c next, Took ir sys c st next ∧ next.vm.pc = st.vm.pc + spanOf sp' ∧ next.vm.mem = st.vm.mem ∧
        Live ir plan env base sp ra fb next 0 ((forkCode ir e st.vm.pc k sp' ct ca r0 r1 r2 r3 a0 a1 ooc b).bytes.size / 4) u) ∨
      ∃ vm vm', HaltsAt ir sys .outOfCompute vm' st ∧ Alike .outOfCompute vm vm' ∧ Leaving env (r (.GPR 31#5) s) fb (r (.GPR 30#5) s) (r (.GPR 19#5) s) base (image ir plan) vm s.mem
        (wordOf (fin ir plan).2 ooc) u := by
    intro t m x next vmR hs hf hat hc hr hstep S hp
    refine (priced (b := t) (stop := forkStops ir st.vm.pc k sp' ct) (m := max (decodeMacroCu ct) (decodeMacroCu ca) - 1) X L hat hf.err (hf.mem_eq_of_pure.trans hu.mem) (fun rn a b c => ?_) ?_ ?_ hr C2
      (short_len _ (by omega) _) hcu hstep (fun _ => rfl) S ⟨pct, by omega⟩ ⟨pca, by omega⟩ (by omega)).mono fun y h => ?_
    · by_cases h31 : rn = 31#5
      · subst h31; exact hf.sp.trans (o _ b)
      · exact (hf.gpr rn (spares_out hs a h31)).trans (o _ b)
    · exact (hf.gpr _ (spares_out hs (by decide) (by decide))).trans o16
    · refine hc.trans ?_
      rw [show r (.GPR xCu) u = st.vm.cu.toBitVec from (o _ (by decide)).trans (L.rel.2.1.trans (BitVec.sub_zero _))]
      cases t <;> rfl
    · rcases h with ⟨a, h⟩ | h
      · refine .inl ⟨_, next, a, hp, S.mem, ?_⟩
        rw [hzs, z2, ← Nat.mul_add, Nat.mul_div_cancel_left _ (by decide)]; exact h
      · exact .inr h
  have ten : ∀ {q : UInt8}, q.toNat < 10 → q.toNat ≠ 10 := fun h => by omega
  rcases hk1 with hc | hd
  · obtain ⟨v, t, m, x, run, Q⟩ := condMacro_run (n := 0) base hok1 hc B1 w1 z1 ext2 hu.at'
    refine Go.trans ⟨_, x, run, rfl⟩ fun x' e => ?_
    subst e
    refine rest Q.free Q.frame Q.at' Q.cu (fun q => ?_) (cond_guest Q.guest hcu hpc L.cold hop) (spanSucc_wroteSpan (ten Q.dst)) rfl
    rw [get_set (by have := Q.dst; omega) q]
    split
    · rename_i h; rw [h]; exact Q.value
    · rename_i h; exact (Q.frame.gpr _ (Q.keeps _ q.isLt h)).trans (B1.2.2 q)
  · obtain ⟨v, v', t, x, run, Q⟩ := wideMacro_run (n := 0) base hok1 hd B1 w1 z1 ext2 hu.at'
    obtain ⟨d0, d1, d01⟩ := Q.dst
    refine Go.trans ⟨_, x, run, rfl⟩ fun x' e => ?_
    subst e
    refine rest (scratch_wide d0 d1) Q.frame Q.at' Q.cu (fun q => ?_) (wide_guest Q.guest hcu hpc L.cold hop) (spanSucc_setReg2 (ten d0) (ten d1)) rfl
    rw [get_set (by simp [VmState.setReg]; omega) q, get_set (by omega) q]
    split
    · rename_i h; rw [h]; exact Q.high
    · rename_i h1
      split
      · rename_i h; rw [h]; exact Q.low
      · rename_i h0
        refine (Q.frame.gpr _ ?_).trans (B1.2.2 q)
        have g : ∀ {z : Reg}, z.toNat < 10 → q.val ≠ z.toNat → Spares (regBit (gprOf z).toNat) (sbpfGpr q.val) := fun hq h => spares_regBit fun e => h (sbpfGpr_inj q.isLt (by omega) e.symm)
        exact spares_or (spares_or (spares_or (spares_or (spares_regBit (Ne.symm (Arm64IsaLemmas.sbpfGpr_ne_xTmp1 q.isLt))) (g d0 h0)) (spares_flags (Arm64IsaLemmas.sbpfGpr_ne_31 q.isLt))) (g d1 h1))
          (spares_or (spares_regBit (Ne.symm (Arm64IsaLemmas.sbpfGpr_ne_xCu q.isLt))) (spares_regBit (Ne.symm (Arm64IsaLemmas.sbpfGpr_ne_xTmp2 q.isLt))))

end

#trjitt_verify_axioms fork_step

end Trjitt.Backend.Arm64Cold
