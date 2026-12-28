-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64PairSlot
import Trjitt.Backend.X64WindowCache

/-!
# Paired accesses behind a window check

A pair of 8-byte accesses is one slot of the program. The host makes it with one `ldp` or `stp`, or with two accesses where the displacement does not fit
one. Both ways it is told as two registers, or two stores, one after the other.
-/

set_option autoImplicit false

namespace Trjitt.Backend.Arm64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64Walk
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64OpSimMem (FramePos win_offset)
open Trjitt.Backend.Arm64OpSimFrame (frameSlot)
open Trjitt.Backend.Arm64IsaLemmas (sbpfGpr_ne_31 sbpfGpr_inj xFrameTop)
open Trjitt.Backend.GuestStore Trjitt.Backend.PlanFlow
open Trjitt.Backend.Reach (Strides)
open Trjitt.Backend.FrameGuest (frameFits store_stack)
open Trjitt.Backend.X64ColdMacro (Cacheless)
open Trjitt.Backend.Arm64OpSimAlu (Here)
open Trjitt.Backend.Arm64FrameHost (loadScaled_host storeScaled_host storeReg)
open Trjitt.Backend.Arm64IsaLemmas (sbpfGpr_ne_xTmp1)

/-- One register written, and nothing else. -/
theorem one_reg {s t : ArmState} {d : Reg} (hd : d.toNat < 10) (he : r .ERR t = .None) (ho : ∀ x, x ≠ gprOf d → r (.GPR x) t = r (.GPR x) s) (hm : t.mem = s.mem)
    (hp : t.program = s.program) : Arm64Frame defaultZoneMap (regBit (gprOf d).toNat ||| flagsBit) 0 s t ∧ Keeps (regBit (gprOf d).toNat ||| flagsBit) (· ≠ d.toNat) := by
  have h31 : gprOf d ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  have key1 : ∀ f : Fin 32, ((regBit f.val ||| flagsBit) &&& regBit f.val == 0) = false := by decide
  have key2 : ∀ f : Fin 32, ((regBit f.val ||| flagsBit) &&& flagsBit == 0) = false := by decide
  refine ⟨⟨he, hp, ho _ (Ne.symm h31), fun x hx => ho x ?_, fun h => ?_, fun a _ => congrFun hm a⟩, (keeps_dst (dst := d) (by omega) (by omega)).or (keeps_flags _)⟩
  · rintro rfl
    exact absurd (hx.symm.trans (key1 (gprOf d).toFin)) (by decide)
  · exact absurd (h.symm.trans (key2 (gprOf d).toFin)) (by decide)

/-- A register written on the way from `s` to `t`. -/
def Wrote1 (d : Reg) (v : UInt64) (s t : ArmState) : Prop :=
  ∃ m, Arm64Frame defaultZoneMap m 0 s t ∧ Keeps m (· ≠ d.toNat) ∧ r (.GPR (gprOf d)) t = v.toBitVec

section
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i : Nat} {s : ArmState}

theorem low16 (a : UInt32) (ha : a.toNat < 2 ^ 16) : (a &&& 0xFFFF).toNat = a.toNat := by
  rw [UInt32.toNat_and]
  show a.toNat &&& (2 ^ 16 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]

theorem winReg_kept {ws : UInt8} {m : UInt32} {t : ArmState} {P : Nat → Prop} (h : Arm64Frame defaultZoneMap m 0 s t) (hk : Keeps m P) :
    r (.GPR (winRegOf ws)) t = r (.GPR (winRegOf ws)) s :=
  (quietFrame h hk.2.2 rfl).gpr _ (by rcases winRegOf_cases ws with e | e <;> rw [e] <;> decide)

/-- **The host half of a paired load**: `v1` and `v2` are the words at the displacement and behind it. -/
theorem pairLoad_host {ws r1 r2 r3 c1 c2 : UInt8} {a a1 pt : UInt32} {pn : Bool} (h1 : r1.toNat < 10) (h2 : r2.toNat < 10) (ha : a.toNat < 2 ^ 16) (small : cb.bytes.size < 2 ^ 32)
    (h : Here base (applyArm64Fixups cb offs) b i s) (ext : CodeBufExtends (emitMacroToBuf b .winLoadPair64 c1 c2 ws r1 r2 r3 a a1 pt pn) cb) {v1 v2 : UInt64}
    (e1 : read_mem_bytes 8 (r (.GPR (winRegOf ws)) s + BitVec.ofNat 64 a.toNat) s = v1.toBitVec)
    (e2 : read_mem_bytes 8 (r (.GPR (winRegOf ws)) s + BitVec.ofNat 64 (a.toNat + 8)) s = v2.toBitVec) :
    ∃ (t1 t : ArmState) (k i1 : Nat), StepN arm64HostMachine k s t ∧ Wrote1 r1 v1 s t1 ∧ Wrote1 r2 v2 t1 t ∧ AtWord base (applyArm64Fixups cb offs) i1 t1 ∧
      AtWord base (applyArm64Fixups cb offs) (i + measureMacroWords .winLoadPair64 c1 c2 ws r1 r2 r3 a a1 pn) t := by
  obtain ⟨f1, -, -, f4⟩ := winRegOf_facts ws
  unfold emitMacroToBuf at ext
  unfold measureMacroWords
  dsimp only at ext ⊢
  rw [low16 a ha] at ext ⊢
  split at ext
  · rename_i c
    rw [ite_eq_left c]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at c
    have hne : gprOf r1 ≠ gprOf r2 := fun e => c.2 (UInt8.toNat_inj.mp (sbpfGpr_inj (by omega) (by omega) e))
    obtain ⟨t, R, x1, x2, o, m⟩ := ldp_host (offs := offs) c.1.2 c.1.1 hne (sbpfGpr_ne_31 (by omega)) (sbpfGpr_ne_31 (by omega)) f1 h ext
    have es : ∀ z, z ≠ gprOf r1 → r (.GPR z) (w (.GPR (gprOf r1)) v1.toBitVec s) = r (.GPR z) s := fun z hz => r_of_w_different (by simpa using hz)
    have ep : (w (.GPR (gprOf r1)) v1.toBitVec s).program = s.program := w_program ..
    have em : (w (.GPR (gprOf r1)) v1.toBitVec s).mem = s.mem := ArmState.mem_w_eq_mem _ _ _
    have p1 := one_reg h1 ((r_of_w_different (by simp)).trans h.err) es em ep
    have p2 := one_reg (s := w (.GPR (gprOf r1)) v1.toBitVec s) (t := t) h2 R.err (fun x hx => by
      by_cases hx1 : x = gprOf r1
      · subst hx1; rw [x1, e1, r_of_w_same]
      · rw [o x hx1 hx, es x hx1]) (m.trans em.symm) (R.prog.trans ep.symm)
    exact ⟨_, t, 1, i, R.run, ⟨_, p1.1, p1.2, r_of_w_same⟩, ⟨_, p2.1, p2.2, x2.trans e2⟩,
      ⟨loadedArm64_of_program_eq h.at'.1 ep, (r_of_w_different (by simp)).trans h.at'.2⟩, R.at'⟩
  · rename_i c
    rw [ite_eq_right c]
    have wide : ∀ {A : BitVec 64} {z : ArmState}, setWidth 64 (read_mem_bytes MemWidth.b8.bytes.toNat A z) = read_mem_bytes 8 A z := fun {A z} => BitVec.setWidth_eq _
    obtain ⟨m1, t1, R1, K1, q1⟩ := loadScaled_host (offs := offs) h1 f1 (f4 ⟨r1.toNat, by omega⟩) h (wide.trans e1) (.trans (Grew.ext (Nat.lt_of_le_of_lt ext.bytesPrefix.1 small)) ext)
    have hm := R1.frame.mem_eq_of_pure
    obtain ⟨m2, t2, R2, K2, q2⟩ := loadScaled_host (offs := offs) (mw := .b8) (d := a.toNat + 8) h2 f1 (f4 ⟨r2.toNat, by omega⟩) R1.here
      (wide.trans ((by rw [winReg_kept R1.frame K1]; exact read_mem_bytes_of_mem_eq hm 8 _ : _ = _).trans e2)) ext
    obtain ⟨k1, r1'⟩ := R1.run
    obtain ⟨k2, r2'⟩ := R2.run
    exact ⟨t1, t2, k1 + k2, _, r1'.trans r2', ⟨m1, R1.frame, K1, q1⟩, ⟨m2, R2.frame, K2, q2⟩, R1.here.at', by rw [← Nat.add_assoc]; exact R2.here.at'⟩

end

variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ir.version env sys} {base sp ra fb : BitVec 64}
  {isl : Arm64Island} {i si n : Nat} {t : HotSt} {u : SlotSt} {st : PackedIrState} {s : ArmState}

/-- A slot that wrote register `d`, as the host shows it. -/
theorem Live.wrote1 {m j k next : Nat} {t' : ArmState} {d : Reg} {v : UInt64} (L : Live ir plan env base sp ra fb st (m + 1) j s) (hd : d.toNat < 10) (h : Wrote1 d v s t')
    (ha : AtWord base (image ir plan) k t') : Quiet st s (Arm64SliceSim.wrote st d v next) t' ∧ Live ir plan env base sp ra fb (Arm64SliceSim.wrote st d v next) m k t' := by
  obtain ⟨_, hf, hk, hv⟩ := h
  have q : Quiet st s (Arm64SliceSim.wrote st d v next) t' :=
    ⟨quietFrame hf hk.2.2 rfl, rfl, rfl, vmState_getReg_setReg_ne _ d 10 v (fun h => by rw [← h] at hd; exact absurd hd (by decide))⟩
  exact ⟨q, L.quiet q (boundary_wrote (by omega) L.size L.rel hf hk hv) ha (by simp [Arm64SliceSim.wrote, PackedIrState.setReg, VmState.setReg]) rfl⟩

/-- The address `δ` bytes into a window, for a displacement that need not be one of an instruction. -/
theorem win_at {x : UInt64} {m e : Int} {δ span : Nat} (hnw : (x + sextInt64 m).toNat + span ≤ 2 ^ 64) (hδ : δ < span) (he : m + (δ : Int) = e) :
    (x + sextInt64 e).toNat = (x + sextInt64 m).toNat + δ := by
  have e1 : x + sextInt64 e = x + sextInt64 m + UInt64.ofNat δ := by
    apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_add, UInt64.toBitVec_add, UInt64.toBitVec_add]
    show x.toBitVec + BitVec.ofInt 64 e = x.toBitVec + BitVec.ofInt 64 m + BitVec.ofNat 64 δ
    rw [← he, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.add_assoc]
  rw [e1, UInt64.toNat_add, show (UInt64.ofNat δ).toNat = δ by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- What a slot of two registers leaves is what two slots leave that write one each. -/
theorem wrote_twice {d1 d2 : Reg} {v1 v2 : UInt64} {next : Nat} (hc : st.coldMidBlock = false) :
    ({ st with vm := { st.vm with cu := st.vm.cu - 2 } } : PackedIrState).setReg2 d1 v1 d2 v2 next = Arm64SliceSim.wrote (Arm64SliceSim.wrote st d1 v1 (st.vm.pc + 1)) d2 v2 next := by
  have e : st.vm.cu - 2 = st.vm.cu - 1 - 1 := by rw [Int64.sub_sub]; rfl
  unfold Arm64SliceSim.wrote PackedIrState.setReg2 PackedIrState.setReg VmState.setReg
  rw [e, hc]

theorem mask_split {x y z : UInt16} (h : (x ||| y) &&& z = 0) : x &&& z = 0 ∧ y &&& z = 0 := by
  have hb := congrArg UInt16.toBitVec h
  simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, UInt16.toBitVec_zero] at hb
  constructor <;> apply UInt16.toBitVec_inj.mp <;> simp only [UInt16.toBitVec_and, UInt16.toBitVec_zero] <;> apply BitVec.eq_of_getLsbD_eq <;> intro k hk <;>
    have hc := congrArg (·.getLsbD k) hb <;> simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hc ⊢ <;>
    rcases hc with hc | hc <;> simp [hc]

/-- **A paired load behind a check.** -/
theorem At.pairLoad (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) {gs : List WindowGuardPlan} {w : WindowGuardPlan}
    (hca : Cacheless ir st) (W : Held ir.version env gs st s) (hw : w ∈ gs) {r1 r2 r3 ws' t2 : UInt8} {a a1 : UInt32} {off : Int16} {dt : UInt16}
    (hop : ir.getSlot u.pc = .macroOp .winLoadPair64 2 2 2 w.winSlot r1 r2 r3 a a1) (hsec : ir.getSlot (u.pc + 1) = .fastWinLoad ws' .b8 t2 w.baseReg off dt)
    (ha : a.toNat < 2 ^ 16) (ho : w.minOff.toInt + (a.toNat : Int) + 8 = off.toInt) (hs : a.toNat + 16 ≤ w.span.toNat) :
    ∃ st' t' k, Took ir sys 2 st st' ∧ StepN arm64HostMachine k s t' ∧ st'.vm.mem = st.vm.mem ∧ st'.vm.pc = u.pc + 2 ∧ st'.vm.cu.toInt = st.vm.cu.toInt - 2 ∧
      Live ir plan env base sp ra fb st' n (word (after ir plan isl i si u)) t' ∧
      ((∀ g ∈ gs, (IrOpView.regBit r1 ||| IrOpView.regBit r2) &&& IrOpView.regBit g.baseReg = 0) → Held ir.version env gs st' t') := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have hc : (ir.getSlot u.pc).maxCu = 2 := by rw [hop]; rfl
  have hok := A.operand X
  rw [A.pc, hop] at hok
  simp only [IrOpView.operandOk, macroOperandOk, Bool.and_eq_true, wregOk, decide_eq_true_eq] at hok
  have h1 : r1.toNat < 10 := by omega
  have h2 : r2.toNat < 10 := by omega
  have fund := A.fund
  have L := A.live
  rw [hc] at fund L
  obtain ⟨M, hm, hW⟩ := W w hw
  obtain ⟨v1, g1, e1⟩ := winPtr_load (cfg := ir.cfg) (w := .b8) (δ := a.toNat) (addr := st.vm.getReg w.baseReg + sextInt64 (off.toInt - 8)) hW.2 hm X.cov.wf.noGaps
    (show a.toNat + 8 ≤ _ by omega) (win_at hW.1 (by omega) (by omega))
  obtain ⟨v2, g2, e2⟩ := winPtr_load (cfg := ir.cfg) (w := .b8) (δ := a.toNat + 8) (addr := st.vm.getReg w.baseReg + sextInt64 off.toInt) hW.2 hm X.cov.wf.noGaps
    (show a.toNat + 8 + 8 ≤ _ by omega) (win_at hW.1 (by omega) (by omega))
  have cold := A.live.cold
  have hcu : ¬ st.vm.cu ≤ 0 := A.funded (by omega)
  have hs1 : ({ st with coldMidBlock := false } : PackedIrState) = st := by rw [← cold]
  obtain ⟨sh, took⟩ : ∃ sh, stepPackedIr ir sys st = .contSpan 1 (Arm64SliceSim.wrote (Arm64SliceSim.wrote st r1 v1 (st.vm.pc + 1)) r2 v2 (st.vm.pc + 2)) sh := by
    rw [← A.pc] at hop hsec
    rw [stepPackedIr_hot (sys := sys) hcu (A.num X) cold hop, hs1, X64ColdMacro.pair_plain (hca.getWin (X64ColdMacro.windowless X.cov.wf) _) hsec sys, g1, g2]
    unfold X64ColdMacro.pairOut
    dsimp only
    rw [ite_eq_right (by omega), wrote_twice cold]
    exact ⟨_, rfl⟩
  have ext := H'.ext
  rw [hop] at ext
  have ext : CodeBufExtends (emitMacroToBuf u.buf .winLoadPair64 2 2 w.winSlot r1 r2 r3 a a1 0 true) (fin ir plan).1 := ext
  obtain ⟨t1, t', k, i1, run, w1, w2, a1', a2'⟩ := pairLoad_host h1 h2 ha (by have := X.cov.fits.code; omega) ⟨L.rel.1, A.blk.wf, H'.size, L.at'⟩ ext
    ((BitVec.setWidth_eq _).symm.trans e1) ((BitVec.setWidth_eq _).symm.trans e2)
  obtain ⟨q1, L1⟩ := L.wrote1 (next := st.vm.pc + 1) h1 w1 a1'
  obtain ⟨q2, L2⟩ := L1.wrote1 (next := st.vm.pc + 2) h2 w2 a2'
  refine ⟨_, t', k, .inr ⟨sh, took, by decide⟩, run, rfl, by show st.vm.pc + 2 = _; rw [A.pc], ?_, ?_, fun hb => ?_⟩
  · show (st.vm.cu - 1 - 1).toInt = _
    have e1 := cu_pred_toInt (cu := st.vm.cu) (by omega)
    rw [cu_pred_toInt (by omega), e1]; omega
  · rw [H'.next, hop]; exact L2
  · have key : ∀ {vm : VmState} {d : Reg} {v : UInt64} {r : Reg}, d.toNat < 10 → IrOpView.regBit d &&& IrOpView.regBit r = 0 → (vm.setReg d v).getReg r = vm.getReg r := fun hd h =>
      vmState_getReg_setReg_ne _ _ _ _ (Ne.symm (X64BlockRun.regBit_ne (by omega) h))
    exact (W.quiet X.wf q1 fun g hg => key h1 (mask_split (hb g hg)).1).quiet X.wf q2 fun g hg => key h2 (mask_split (hb g hg)).2

/-! ## Stores -/

/-- Eight bytes stored at `A` on the way from `s` to `u`. -/
def Stored1 (A : BitVec 64) (x : UInt64) (s u : ArmState) : Prop :=
  ∃ m z, Arm64Frame defaultZoneMap m 0 s z ∧ Keeps m (fun _ => True) ∧ r .ERR u = r .ERR z ∧ u.program = z.program ∧ (∀ rn, r (.GPR rn) u = r (.GPR rn) z) ∧
    u.mem = (write_mem_bytes 8 A x.toBitVec z).mem

theorem stored_after {A : BitVec 64} {x : UInt64} {z : ArmState} {q : BitVec 64} {m : UInt32} (h : Arm64Frame defaultZoneMap m 0 s z) (hk : Keeps m (fun _ => True)) :
    Stored1 A x s (w .PC q (write_mem_bytes 8 A x.toBitVec z)) :=
  ⟨m, z, h, hk, by rw [r_of_w_different (by simp), r_of_write_mem_bytes], by rw [w_program, write_mem_bytes_program],
    fun rn => by rw [r_of_w_different (by simp), r_of_write_mem_bytes], ArmState.mem_w_eq_mem _ _ _⟩

theorem Stored1.reg {A : BitVec 64} {x : UInt64} {u : ArmState} (h : Stored1 A x s u) {k : Reg} (hk : k.toNat < 11) : r (.GPR (gprOf k)) u = r (.GPR (gprOf k)) s := by
  obtain ⟨m, z, hf, hk', -, -, hr, -⟩ := h
  rw [hr]
  exact hf.gpr _ (hk'.2.1 k.toNat hk trivial)

theorem Stored1.win {A : BitVec 64} {x : UInt64} {u : ArmState} (h : Stored1 A x s u) (ws : UInt8) : r (.GPR (winRegOf ws)) u = r (.GPR (winRegOf ws)) s := by
  obtain ⟨m, z, hf, hk', -, -, hr, -⟩ := h
  rw [hr]; exact winReg_kept hf hk'

section
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i : Nat}

/-- **The host half of a paired store.** -/
theorem pairStore_host {ws r1 r2 r3 c1 c2 : UInt8} {a a1 pt : UInt32} {pn : Bool} (h1 : r1.toNat < 11) (h2 : r2.toNat < 11) (ha : a.toNat < 2 ^ 16) (small : cb.bytes.size < 2 ^ 32)
    (h : Here base (applyArm64Fixups cb offs) b i s) (ext : CodeBufExtends (emitMacroToBuf b .winStorePair64 c1 c2 ws r1 r2 r3 a a1 pt pn) cb) {v1 v2 : UInt64}
    (e1 : r (.GPR (gprOf r1)) s = v1.toBitVec) (e2 : r (.GPR (gprOf r2)) s = v2.toBitVec) :
    ∃ (t1 t : ArmState) (k i1 : Nat), StepN arm64HostMachine k s t ∧ Stored1 (r (.GPR (winRegOf ws)) s + BitVec.ofNat 64 a.toNat) v1 s t1 ∧
      Stored1 (r (.GPR (winRegOf ws)) s + BitVec.ofNat 64 (a.toNat + 8)) v2 t1 t ∧ AtWord base (applyArm64Fixups cb offs) i1 t1 ∧
      AtWord base (applyArm64Fixups cb offs) (i + measureMacroWords .winStorePair64 c1 c2 ws r1 r2 r3 a a1 pn) t := by
  obtain ⟨f1, f2, -, -⟩ := winRegOf_facts ws
  have n1 : gprOf r1 ≠ 31#5 := sbpfGpr_ne_31 h1
  have n2 : gprOf r2 ≠ 31#5 := sbpfGpr_ne_31 h2
  unfold emitMacroToBuf at ext
  unfold measureMacroWords
  dsimp only at ext ⊢
  rw [low16 a ha] at ext ⊢
  split at ext
  · rename_i c
    rw [ite_eq_left c]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
    obtain ⟨t, R, o, m⟩ := stp_host (offs := offs) c.2 c.1 n1 n2 f1 h ext
    let t1 : ArmState := write_mem_bytes 8 (r (.GPR (winRegOf ws)) s + BitVec.ofNat 64 a.toNat) v1.toBitVec s
    have rr : ∀ f : StateField, r f t1 = r f s := fun f => r_of_write_mem_bytes
    have ep : t1.program = s.program := write_mem_bytes_program ..
    have er : r .ERR t1 = .None := (rr _).trans h.err
    refine ⟨t1, t, 1, i, R.run, ⟨0, s, .refl _ s h.err, keeps_zero _, rr _, ep, fun rn => rr _, rfl⟩,
      ⟨0, t1, .refl _ t1 er, keeps_zero _, R.err.trans er.symm, R.prog.trans ep.symm, fun rn => (o rn).trans (rr _).symm, ?_⟩,
      ⟨loadedArm64_of_program_eq h.at'.1 ep, (rr _).trans h.at'.2⟩, R.at'⟩
    rw [m, e1, e2, Memory.write_mem_bytes_eq_mem_write_bytes]
    show _ = Memory.write_bytes 8 _ _ (write_mem_bytes 8 _ _ s).mem
    rw [Memory.write_mem_bytes_eq_mem_write_bytes]
  · rename_i c
    rw [ite_eq_right c]
    have reg : ∀ {k : Reg} {z : ArmState}, gprOf k ≠ 31#5 → setWidth (MemWidth.b8.bytes.toNat * 8) (storeReg (gprOf k) z) = r (.GPR (gprOf k)) z := fun {k z} hk => by
      unfold storeReg; rw [ite_eq_right hk]; exact BitVec.setWidth_eq _
    have g1 : Grew (emitFastWinStoreRegToBuf b (winRegOf ws) .b8 (gprOf r1) a.toNat)
        (emitFastWinStoreRegToBuf (emitFastWinStoreRegToBuf b (winRegOf ws) .b8 (gprOf r1) a.toNat) (winRegOf ws) .b8 (gprOf r2) (a.toNat + 8)) := inferInstance
    have g0 : Grew b (emitFastWinStoreRegToBuf b (winRegOf ws) .b8 (gprOf r1) a.toNat) := inferInstance
    have sm := Nat.lt_of_le_of_lt ext.bytesPrefix.1 small
    have ext1 := (g1.ext sm).trans ext
    obtain ⟨m1, k1, z1, run1, F1, K1, last1, at1⟩ := storeScaled_host (offs := offs) (mw := .b8) f1 f2 (sbpfGpr_ne_xTmp1 h1) h ext1
    rw [show setWidth (MemWidth.b8.bytes.toNat * 8) (storeReg (Arm64IsaLemmas.sbpfGpr r1.toNat) s) = v1.toBitVec from (reg n1).trans e1] at last1 at1
    obtain ⟨U, S1, last1, at1⟩ : ∃ U, Stored1 (r (.GPR (winRegOf ws)) s + BitVec.ofNat 64 a.toNat) v1 s U ∧ StepN arm64HostMachine 1 z1 U ∧
        AtWord base (applyArm64Fixups cb offs) (i + measureFastWinAccessWords .b8 a.toNat) U := ⟨_, stored_after F1 K1, last1, at1⟩
    have err1 : r .ERR U = .None := by obtain ⟨_, _, F, -, e, -⟩ := S1; exact e.trans F.err
    have here1 : Here base (applyArm64Fixups cb offs) (emitFastWinStoreRegToBuf b (winRegOf ws) .b8 (gprOf r1) a.toNat) (i + measureFastWinAccessWords .b8 a.toNat) U :=
      ⟨err1, g0.wf (Nat.lt_of_le_of_lt ext1.bytesPrefix.1 small) h.wf, by rw [emitFastWinStoreRegToBuf_size, h.pos]; omega, at1⟩
    obtain ⟨m2, k2, z2, run2, F2, K2, last2, at2⟩ := storeScaled_host (offs := offs) (mw := .b8) (d := a.toNat + 8) f1 f2 (sbpfGpr_ne_xTmp1 h2) here1 ext
    rw [show setWidth (MemWidth.b8.bytes.toNat * 8) (storeReg (Arm64IsaLemmas.sbpfGpr r2.toNat) U) = v2.toBitVec from (reg n2).trans ((S1.reg h2).trans e2), S1.win] at last2 at2
    exact ⟨U, _, _, _, (run1.trans last1).trans (run2.trans last2), S1, stored_after F2 K2, at1, by rw [← Nat.add_assoc]; exact at2⟩

end

/-- **One store through a held window**, as guest and host see it. -/
theorem Live.stored1 (X : Setting ir plan H base fb) {m j k : Nat} {t' : ArmState} {gs : List WindowGuardPlan} {w : WindowGuardPlan} {x : UInt64} {δ : Nat} {e : Int}
    (L : Live ir plan env base sp ra fb st (m + 1) j s) (W : Held ir.version env gs st s) (hw : w ∈ gs) (hwr : w.writable = true) (hs : δ + 8 ≤ w.span.toNat)
    (he : w.minOff.toInt + (δ : Int) = e) (h : Stored1 (r (.GPR (winRegOf w.winSlot)) s + BitVec.ofNat 64 δ) x s t') (ha : AtWord base (image ir plan) k t') :
    ∃ m', st.vm.mem.storeWithCfg ir.cfg .b8 (st.vm.getReg w.baseReg + sextInt64 e) x = some m' ∧ ExtMemLayoutEq st.vm.mem m' ∧
      Live ir plan env base sp ra fb (X64OpSimMem.storedTo st m') m k t' ∧ Held ir.version env gs (X64OpSimMem.storedTo st m') t' := by
  obtain ⟨μ, z, hf, hk, er, ep, hr, hm⟩ := h
  obtain ⟨arena, o, I, F⟩ := L.inv
  obtain ⟨HL, hL, hM⟩ := I.mapped
  have hsr := I.stackRoom
  have hW := W.at hw hM.mapped
  have h2 := hW.2
  rw [hwr] at h2
  have to := winPtr_store (w := .b8) h2 hM.mapped (show δ + 8 ≤ _ from hs) (win_at hW.1 (by omega) he)
  obtain ⟨m', hst⟩ : ∃ m', st.vm.mem.storeWithCfg ir.cfg .b8 (st.vm.getReg w.baseReg + sextInt64 e) x = some m' := by
    cases to with
    | flat _ _ _ _ _ hs => exact ⟨_, hs _ _ X.cov.wf.noGaps⟩
    | ext _ _ _ _ _ hs => exact ⟨_, hs _ _ X.cov.wf.noGaps⟩
  obtain ⟨hb, E⟩ := direct_lands (u := t') (by omega) X.cov.wf.noGaps L.rel I hM to hst hf hk er ep hr (by rw [hm]; congr 1)
  exact ⟨m', hst, E.layout, L.stored I F X.room hL E.toStoreEff hb ha rfl rfl, W.direct hM E fun g hg => rfl⟩

/-- **A paired store behind a check.** -/
theorem At.pairStore (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) {gs : List WindowGuardPlan} {w : WindowGuardPlan}
    (hca : Cacheless ir st) (W : Held ir.version env gs st s) (hw : w ∈ gs) (hwr : w.writable = true) {r1 r2 r3 ws' t2 : UInt8} {a a1 : UInt32} {off : Int16} {dt : UInt16}
    (hop : ir.getSlot u.pc = .macroOp .winStorePair64 2 2 2 w.winSlot r1 r2 r3 a a1) (hsec : ir.getSlot (u.pc + 1) = .fastWinStoreReg ws' .b8 w.baseReg t2 off dt)
    (ha : a.toNat < 2 ^ 16) (ho : w.minOff.toInt + (a.toNat : Int) + 8 = off.toInt) (hs : a.toNat + 16 ≤ w.span.toNat) :
    ∃ st' t' k, Took ir sys 2 st st' ∧ StepN arm64HostMachine k s t' ∧ ExtMemLayoutEq st.vm.mem st'.vm.mem ∧ st'.vm.pc = u.pc + 2 ∧ st'.vm.cu.toInt = st.vm.cu.toInt - 2 ∧
      Live ir plan env base sp ra fb st' n (word (after ir plan isl i si u)) t' ∧ Held ir.version env gs st' t' := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have hc : (ir.getSlot u.pc).maxCu = 2 := by rw [hop]; rfl
  have hok := A.operand X
  rw [A.pc, hop] at hok
  simp only [IrOpView.operandOk, macroOperandOk, Bool.and_eq_true, rregOk, decide_eq_true_eq] at hok
  have h1 : r1.toNat < 11 := by omega
  have h2 : r2.toNat < 11 := by omega
  have fund := A.fund
  have L := A.live
  rw [hc] at fund L
  have ext := H'.ext
  rw [hop] at ext
  have ext : CodeBufExtends (emitMacroToBuf u.buf .winStorePair64 2 2 w.winSlot r1 r2 r3 a a1 0 true) (fin ir plan).1 := ext
  obtain ⟨t1, t', k, i1, run, w1, w2, a1', a2'⟩ := pairStore_host h1 h2 ha (by have := X.cov.fits.code; omega) ⟨L.rel.1, A.blk.wf, H'.size, L.at'⟩ ext
    (boundaryReg L.rel h1) (boundaryReg L.rel h2)
  obtain ⟨m1, g1, y1, L1, W1⟩ := L.stored1 X W hw hwr (e := off.toInt - 8) (by omega) (by omega) w1 a1'
  rw [← w1.win w.winSlot] at w2
  obtain ⟨m2, g2, y2, L2, W2⟩ := L1.stored1 X W1 hw hwr (e := off.toInt) (by omega) (by omega) w2 a2'
  have cold := A.live.cold
  have hcu : ¬ st.vm.cu ≤ 0 := A.funded (by omega)
  have hs1 : ({ st with coldMidBlock := false } : PackedIrState) = st := by rw [← cold]
  have cu2 : st.vm.cu - 2 = st.vm.cu - 1 - 1 := by rw [Int64.sub_sub]; rfl
  obtain ⟨sh, took⟩ : ∃ sh, stepPackedIr ir sys st = .contSpan 1 (X64OpSimMem.storedTo (X64OpSimMem.storedTo st m1) m2) sh := by
    rw [← A.pc] at hop hsec
    rw [stepPackedIr_hot (sys := sys) hcu (A.num X) cold hop, hs1]
    show ∃ sh, stepMacroOp ir st .winStorePair64 2 2 2 w.winSlot r1 r2 r3 a a1 = _
    unfold stepMacroOp
    simp only [hca.getWin (X64ColdMacro.windowless X.cov.wf) w.winSlot, ite_self]
    unfold stepWinStorePairCold
    rw [hsec]
    dsimp only
    rw [g1]
    dsimp only
    rw [ite_eq_right (by omega), show m1.storeWithCfg ir.cfg .b8 (st.vm.getReg w.baseReg + sextInt64 off.toInt) (st.vm.getReg r2) = some m2 from g2]
    dsimp only
    unfold X64OpSimMem.storedTo
    rw [cu2, cold]
    exact ⟨_, rfl⟩
  refine ⟨_, t', k, .inr ⟨sh, took, by decide⟩, run, extMemLayoutEq_trans y1 y2, by show st.vm.pc + 1 + 1 = _; rw [A.pc], ?_, ?_, W2⟩
  · show (st.vm.cu - 1 - 1).toInt = _
    have e1 := cu_pred_toInt (cu := st.vm.cu) (by omega)
    rw [cu_pred_toInt (by omega), e1]; omega
  · rw [H'.next, hop]; exact L2

/-- **A paired access behind the checks of its slice.** -/
theorem At.pair (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) {gs : List WindowGuardPlan} (hca : Cacheless ir st) (W : Held ir.version env gs st s)
    (h : pairHeld ir gs u.pc = true) :
    ∃ st' t' k, Took ir sys 2 st st' ∧ StepN arm64HostMachine k s t' ∧ ExtMemLayoutEq st.vm.mem st'.vm.mem ∧ st'.vm.pc = u.pc + 2 ∧ st'.vm.cu.toInt = st.vm.cu.toInt - 2 ∧
      Live ir plan env base sp ra fb st' n (word (after ir plan isl i si u)) t' ∧
      ((∀ g ∈ gs, (ir.getSlot u.pc).defRegMask &&& IrOpView.regBit g.baseReg = 0) → Held ir.version env gs st' t') := by
  unfold pairHeld at h
  split at h
  · rename_i hop
    split at h
    · rename_i hsec
      rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      obtain ⟨ha, w, hw, h⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl, ho, hs⟩ := h
      obtain ⟨st', t', k, a, b, c, d, e, f, g⟩ := A.pairLoad X hca W hw hop hsec ha ho hs
      exact ⟨st', t', k, a, b, by rw [c]; exact extMemLayoutEq_refl _, d, e, f, fun hb => g fun g' hg => by have := hb g' hg; rw [hop] at this; exact this⟩
    · cases h
  · rename_i hop
    split at h
    · rename_i hsec
      rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      obtain ⟨ha, w, hw, h⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨hwr, rfl, rfl, ho, hs⟩ := h
      obtain ⟨st', t', k, a, b, c, d, e, f, g⟩ := A.pairStore X hca W hw hwr hop hsec ha ho hs
      exact ⟨st', t', k, a, b, c, d, e, f, fun _ => g⟩
    · cases h
  · cases h

#trjitt_verify_axioms At.pair

end Trjitt.Backend.Arm64ProgramSim
