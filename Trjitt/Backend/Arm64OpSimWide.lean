import Trjitt.Backend.Arm64PlanDefs
import Trjitt.Backend.Arm64OpSimCondMacro

/-!
# ARM64 simulation of the 128-bit macros

`u128Add` and `u128Sub` write two guest registers and cost less when there is no carry or borrow. The words are `ADDS`/`ADC` or
`SUBS`/`SBC`, behind a copy of the high source where the low destination overwrites it, and then the words that give back the difference
in price.
-/

namespace Trjitt.Backend.Arm64OpSimMacro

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
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64CoreSpecs
open Trjitt.Backend.Arm64MacroProofs
open Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.X64OpSim (decodeMacroCu_pos)
open Trjitt.Backend.X64OpSimMacro (guest_cond_of_eq macroCost_le macroCost_pos cu_refund_span ite_decide)
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64IsaLemmas (sbpfGpr xCu xTmp1 xTmp2 sbpfGpr_ne_31 sbpfGpr_ne_xTmp1 sbpfGpr_ne_xTmp2 sbpfGpr_ne_xCu sbpfGpr_inj)

set_option autoImplicit false

theorem wideSlot_meta {op : IrOpView} (h : wideSlot op = true) : opSlotStride op = op.slotSpan ∧ op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu := by
  cases op <;> simp only [wideSlot, Bool.false_eq_true] at h
  rename_i span cT cA _ _ _ _ _ _
  have e : (span.toNat == 0) = (span == 0) := by
    by_cases hs : span = 0
    · subst hs; rfl
    · have : span.toNat ≠ 0 := fun e => hs (UInt8.toNat_inj.mp e)
      rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr hs]
  refine ⟨?_, ?_, Nat.le_trans (decodeMacroCu_pos cT) (Nat.le_max_left _ _)⟩ <;>
  · show (if span.toNat == 0 then 1 else span.toNat) = if span == 0 then 1 else span.toNat
    rw [e]

/-- The guest behind a macro of `cost` units that wrote `x` to `r0` and `y` to `r1`. -/
abbrev wrote2 (st : PackedIrState) (r0 r1 : Reg) (x y : UInt64) (pc cost : Nat) : PackedIrState :=
  PackedIrState.setReg2 { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt (cost : Int) }, coldMidBlock := false } r0 x r1 y pc

section
variable {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {span cT cA r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}

/-- One guest step of `u128Add`. -/
theorem guest_wideAdd (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .u128Add span cT cA r0 r1 r2 r3 a0 a1) {t : Bool}
    (ht : t = decide (st.vm.getReg r0 + st.vm.getReg r2 ≥ st.vm.getReg r2))
    (hf : ((if t then decodeMacroCu cT else decodeMacroCu cA : Nat) : Int) ≤ st.vm.cu.toInt) :
    let c := if t then decodeMacroCu cT else decodeMacroCu cA
    let q := wrote2 st r0 r1 (st.vm.getReg r0 + st.vm.getReg r2) (st.vm.getReg r1 + st.vm.getReg r3 + if t then 0 else 1)
      (st.vm.pc + if span == 0 then 1 else span.toNat) c
    (stepPackedIr ir sys st = .cont q ∧ c = 1) ∨ ∃ short, stepPackedIr ir sys st = .contSpan (c - 1) q short ∧ 1 < c := by
  refine guest_cond_of_eq (st0 := { st with coldMidBlock := false }) (oocPc := fun k => if (match ir.getSlot (st.vm.pc + 1) with | .jcc64Reg _ _ _ _ => true | _ => false) &&
    decide (st.vm.getReg r0 + st.vm.getReg r2 ≥ st.vm.getReg r2) && k == 2 then st.vm.pc + 3 else st.vm.pc + k) ((stepPackedIr_hot (sys := sys) hcu hpc hcold hop).trans ?_) (macroCost_pos cT cA t) hf
  by_cases hc : st.vm.getReg r0 + st.vm.getReg r2 ≥ st.vm.getReg r2
  · rw [decide_eq_true hc] at ht ⊢
    subst ht
    show stepMacroCond _ (if st.vm.getReg r0 + st.vm.getReg r2 ≥ st.vm.getReg r2 then _ else _) _ (PackedIrState.setReg2 _ _ _ _ (_ + if st.vm.getReg r0 + st.vm.getReg r2 ≥ st.vm.getReg r2 then 0 else 1) _) = _
    simp only [hc, decide_true, ↓reduceIte]
    rfl
  · rw [decide_eq_false hc] at ht ⊢
    subst ht
    show stepMacroCond _ (if st.vm.getReg r0 + st.vm.getReg r2 ≥ st.vm.getReg r2 then _ else _) _ (PackedIrState.setReg2 _ _ _ _ (_ + if st.vm.getReg r0 + st.vm.getReg r2 ≥ st.vm.getReg r2 then 0 else 1) _) = _
    simp only [hc, decide_false, ↓reduceIte]
    rfl

/-- One guest step of `u128Sub`. -/
theorem guest_wideSub (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .u128Sub span cT cA r0 r1 r2 r3 a0 a1) {t : Bool}
    (ht : t = decide (st.vm.getReg r0 ≥ st.vm.getReg r2))
    (hf : ((if t then decodeMacroCu cT else decodeMacroCu cA : Nat) : Int) ≤ st.vm.cu.toInt) :
    let c := if t then decodeMacroCu cT else decodeMacroCu cA
    let q := wrote2 st r0 r1 (st.vm.getReg r0 - st.vm.getReg r2) (st.vm.getReg r1 - st.vm.getReg r3 - if t then 0 else 1)
      (st.vm.pc + if span == 0 then 1 else span.toNat) c
    (stepPackedIr ir sys st = .cont q ∧ c = 1) ∨ ∃ short, stepPackedIr ir sys st = .contSpan (c - 1) q short ∧ 1 < c := by
  subst ht
  exact guest_cond_of_eq (st0 := { st with coldMidBlock := false }) ((stepPackedIr_hot (sys := sys) hcu hpc hcold hop).trans rfl)
    (macroCost_pos cT cA _) hf

theorem ofNat_toUInt8 {k : Nat} (h : k < 11) {q : Reg} (e : k = q.toNat) : k.toUInt8 = q := by
  apply UInt8.toNat_inj.mp
  show (UInt8.ofNat k).toNat = q.toNat
  rw [UInt8.toNat_ofNat', e]
  exact Nat.mod_eq_of_lt (by omega)

/-- **From the host's result to the slot.** -/
theorem wide_finish {base : BitVec 64} {img : ByteArray} {s t : ArmState} {n i W : Nat} {x y : UInt64} {taken : Bool} {pc : Nat}
    (hsize : 11 ≤ st.vm.regs.size) (hrel : Boundary s st (n + max (decodeMacroCu cT) (decodeMacroCu cA)))
    (h0 : r0.toNat < 10) (h1 : r1.toNat < 10) (hne : r0 ≠ r1) (n1 : cT ≠ 0) (n2 : cA ≠ 0)
    (hg : let c := if taken then decodeMacroCu cT else decodeMacroCu cA
      (stepPackedIr ir sys st = .cont (wrote2 st r0 r1 x y pc c) ∧ c = 1) ∨ ∃ short, stepPackedIr ir sys st = .contSpan (c - 1) (wrote2 st r0 r1 x y pc c) short ∧ 1 < c)
    (run : StepN arm64HostMachine W s t)
    (hf : Arm64Frame defaultZoneMap ((regBit xTmp1.toNat ||| regBit (gprOf r0).toNat ||| flagsBit ||| regBit (gprOf r1).toNat) ||| (regBit xCu.toNat ||| regBit xTmp2.toNat)) 0 s t)
    (ht : AtWord base img (i + W) t) (hx : r (.GPR (gprOf r0)) t = x.toBitVec) (hy : r (.GPR (gprOf r1)) t = y.toBitVec)
    (hc : r (.GPR xCu) t = r (.GPR xCu) s + expectedCuRefund taken cT cA) :
    ShortStep base img ir sys st s (max (decodeMacroCu cT) (decodeMacroCu cA)) n pc (i + W) := by
  have hle := macroCost_le cT cA taken
  have hsc : Scratch ((regBit xTmp1.toNat ||| regBit (gprOf r0).toNat ||| flagsBit ||| regBit (gprOf r1).toNat) ||| (regBit xCu.toNat ||| regBit xTmp2.toNat)) :=
    scratch_or (scratch_or (scratch_or (scratch_or scratch_tmp1 (scratch_dst (by omega) (by omega))) scratch_flags) (scratch_dst (by omega) (by omega)))
      (scratch_or scratch_cu (by unfold Scratch; decide))
  refine ⟨_, hle, wrote2 st r0 r1 x y pc (if taken then decodeMacroCu cT else decodeMacroCu cA), t, W, hg, rfl, rfl,
    by simp [PackedIrState.setReg2, VmState.setReg], rfl, run, ⟨hf.err, ?_, fun k => ?_⟩, ht, quietFrame hf hsc rfl, rfl, rfl, ?_⟩
  · rw [hc, hrel.2.1, refund_eq n1 n2 taken]
    exact cu_refund_span st.vm.cu n _ _ hle
  · have hz0 : r0.toNat < st.vm.regs.size := by omega
    have hz1 : r1.toNat < (st.vm.setReg r0 x).regs.size := by simp [VmState.setReg]; omega
    by_cases k1 : k.val = r1.toNat
    · rw [ofNat_toUInt8 k.isLt k1, show (wrote2 st r0 r1 x y pc _).vm.getReg r1 = y from vmState_getReg_setReg_self _ r1 y hz1, k1]
      exact hy
    · have q1 : k.val.toUInt8 ≠ r1 := fun h => k1 (by rw [← h]; show k.val = (UInt8.ofNat k.val).toNat; rw [UInt8.toNat_ofNat']; exact (Nat.mod_eq_of_lt (by omega)).symm)
      by_cases k0 : k.val = r0.toNat
      · rw [ofNat_toUInt8 k.isLt k0, show (wrote2 st r0 r1 x y pc _).vm.getReg r0 = x from
          (vmState_getReg_setReg_ne _ r1 r0 y hne).trans (vmState_getReg_setReg_self _ r0 x hz0), k0]
        exact hx
      · have q0 : k.val.toUInt8 ≠ r0 := fun h => k0 (by rw [← h]; show k.val = (UInt8.ofNat k.val).toNat; rw [UInt8.toNat_ofNat']; exact (Nat.mod_eq_of_lt (by omega)).symm)
        rw [show (wrote2 st r0 r1 x y pc _).vm.getReg k.val.toUInt8 = st.vm.getReg k.val.toUInt8 from
          (vmState_getReg_setReg_ne _ r1 _ y q1).trans (vmState_getReg_setReg_ne _ r0 _ x q0)]
        refine (hf.gpr _ ?_).trans (hrel.2.2 k)
        have g : ∀ {q : Reg}, q.toNat < 10 → k.val ≠ q.toNat → Spares (regBit (gprOf q).toNat) (sbpfGpr k.val) := fun hq h =>
          spares_regBit fun e => h (sbpfGpr_inj k.isLt (by omega) e.symm)
        exact spares_or (spares_or (spares_or (spares_or (spares_regBit (Ne.symm (sbpfGpr_ne_xTmp1 k.isLt))) (g h0 k0)) (spares_flags (sbpfGpr_ne_31 k.isLt))) (g h1 k1))
          (spares_or (spares_regBit (Ne.symm (sbpfGpr_ne_xCu k.isLt))) (spares_regBit (Ne.symm (sbpfGpr_ne_xTmp2 k.isLt))))
  · exact (vmState_getReg_setReg_ne _ r1 10 y (fun h => by rw [← h] at h1; exact absurd h1 (by decide))).trans
      (vmState_getReg_setReg_ne _ r0 10 x (fun h => by rw [← h] at h0; exact absurd h0 (by decide)))

end

theorem add_carry (a b : UInt64) : (a + b ≥ b) ↔ ¬ 2 ^ 64 ≤ a.toBitVec.toNat + b.toBitVec.toNat := by
  show b.toNat ≤ (a + b).toNat ↔ ¬ 2 ^ 64 ≤ a.toNat + b.toNat
  rw [UInt64.toNat_add]
  have h1 := a.toNat_lt
  have h2 := b.toNat_lt
  omega

/-- What a 128-bit macro writes, and whether its low half passes without a carry or borrow. -/
inductive WideVal (vm : VmState) : MacroKind → UInt8 → UInt8 → UInt8 → UInt8 → UInt64 → UInt64 → Bool → Prop
  | add (r0 r1 r2 r3 : UInt8) : WideVal vm .u128Add r0 r1 r2 r3 (vm.getReg r0 + vm.getReg r2)
      (vm.getReg r1 + vm.getReg r3 + if decide (vm.getReg r0 + vm.getReg r2 ≥ vm.getReg r2) then 0 else 1) (decide (vm.getReg r0 + vm.getReg r2 ≥ vm.getReg r2))
  | sub (r0 r1 r2 r3 : UInt8) : WideVal vm .u128Sub r0 r1 r2 r3 (vm.getReg r0 - vm.getReg r2)
      (vm.getReg r1 - vm.getReg r3 - if decide (vm.getReg r0 ≥ vm.getReg r2) then 0 else 1) (decide (vm.getReg r0 ≥ vm.getReg r2))

/-- The footprint of a 128-bit macro's words. -/
abbrev wideMask (r0 r1 : UInt8) : UInt32 := ((regBit xTmp1.toNat ||| regBit (gprOf r0).toNat ||| flagsBit ||| regBit (gprOf r1).toNat) ||| (regBit xCu.toNat ||| regBit xTmp2.toNat))

/-- What the words of a 128-bit macro leave. The prices are those in the words, which need not be the guest's. -/
structure WideRan (base : BitVec 64) (img : ByteArray) (vm : VmState) (s : ArmState) (kind : MacroKind) (cT cA r0 r1 r2 r3 : UInt8) (j : Nat) (x y : UInt64) (taken : Bool) (t : ArmState) : Prop where
  dst    : r0.toNat < 10 ∧ r1.toNat < 10 ∧ r0 ≠ r1
  prices : cT ≠ 0 ∧ cA ≠ 0
  guest  : WideVal vm kind r0 r1 r2 r3 x y taken
  frame  : Arm64Frame defaultZoneMap (wideMask r0 r1) 0 s t
  at'    : AtWord base img j t
  low    : r (.GPR (gprOf r0)) t = x.toBitVec
  high   : r (.GPR (gprOf r1)) t = y.toBitVec
  cu     : r (.GPR xCu) t = r (.GPR xCu) s + expectedCuRefund taken cT cA

/-- **The words of a 128-bit macro**, wherever they sit in the relocated image, whatever the meter holds. -/
theorem wideMacro_run (base : BitVec 64) {b cb : CodeBuf} {offs : Array UInt32} {env : EmitEnv} {i n pc : Nat} {st : PackedIrState} {s : ArmState} {kind : MacroKind}
    {span cT cA r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32} (hok : macroOperandOk kind cT cA r0 r1 r2 r3 a0 = true) (hm : wideSlot (.macroOp kind span cT cA r0 r1 r2 r3 a0 a1) = true) (hrel : Boundary s st n)
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b env pc (.macroOp kind span cT cA r0 r1 r2 r3 a0 a1)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    ∃ x y taken t, StepN arm64HostMachine (measureOpWords env pc (.macroOp kind span cT cA r0 r1 r2 r3 a0 a1)) s t ∧
      WideRan base (applyArm64Fixups cb offs) st.vm s kind cT cA r0 r1 r2 r3 (i + measureOpWords env pc (.macroOp kind span cT cA r0 r1 r2 r3 a0 a1)) x y taken t := by
    have run : ∀ {W : Nat} {m : UInt32} {P : ArmState → ArmState → Prop},
        Arm64StepSpec stepi_arm64_ext defaultZoneMap W m 0 (fun s => CodeBuf.LoadedArm64 s base (applyArm64Fixups cb offs) ∧ r .PC s = wordAddr base i) P →
        ∃ t, StepN arm64HostMachine W s t ∧ Arm64Frame defaultZoneMap m 0 s t ∧ P s t := fun h => by
      obtain ⟨hf, hp⟩ := h.sound s hrel.1 hat
      exact ⟨_, stepN_arm64HostMachine_of_runSteps _ s, hf, hp⟩
    cases kind <;> simp only [wideSlot, Bool.false_eq_true] at hm
    case u128Add =>
      simp only [macroOperandOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hok hm
      obtain ⟨⟨⟨⟨h0, h1⟩, hne⟩, h2⟩, h3⟩ := hok
      have ap : Appends fun b => emitMacroToBuf b .u128Add cT cA r0 r1 r2 r3 a0 a1 0 true := by
        unfold emitMacroToBuf
        exact (Appends.ite (((Appends.id.word _).word _).word _) ((Appends.id.word _).word _)).comp (appends_cu Cond.cc cT cA)
      obtain ⟨b0, z1, z2⟩ := ap.rebase (offs := offs) hw hsz ext
      obtain ⟨t, h4, h5, h6, h7, h8, h9, h10⟩ := run (emitMacroToBuf_u128Add_spec defaultZoneMap base _ b0 i cT cA r0 r1 r2 r3 a0 a1 0 true (by omega) (by omega) h2 h3 hne z1 z2)
      have e0 := boundaryReg hrel (show r0.toNat < 11 by omega)
      have e1 := boundaryReg hrel (show r1.toNat < 11 by omega)
      have e2 := boundaryReg hrel h2
      have e3 := boundaryReg hrel h3
      rw [e0, e2] at h8 h10
      rw [e0, e1, e2, e3] at h9
      refine ⟨_, _, _, t, h4, ⟨h0, h1, hne⟩, ⟨hm.1, hm.2⟩, .add _ _ _ _, h5, ⟨h6, h7⟩, h8, ?_, ?_⟩
      · rw [h9]
        by_cases hc : st.vm.getReg r0 + st.vm.getReg r2 ≥ st.vm.getReg r2
        · rw [if_neg ((add_carry _ _).mp hc), decide_eq_true hc]; rfl
        · rw [if_pos (Decidable.not_not.mp fun h => hc ((add_carry _ _).mpr h)), decide_eq_false hc]; rfl
      · rw [h10, decide_eq_decide.mpr (add_carry (st.vm.getReg r0) (st.vm.getReg r2))]
    case u128Sub =>
      simp only [macroOperandOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hok hm
      obtain ⟨⟨⟨⟨h0, h1⟩, hne⟩, h2⟩, h3⟩ := hok
      have ap : Appends fun b => emitMacroToBuf b .u128Sub cT cA r0 r1 r2 r3 a0 a1 0 true := by
        unfold emitMacroToBuf
        exact (Appends.ite (((Appends.id.word _).word _).word _) ((Appends.id.word _).word _)).comp (appends_cu Cond.cs cT cA)
      obtain ⟨b0, z1, z2⟩ := ap.rebase (offs := offs) hw hsz ext
      obtain ⟨t, h4, h5, h6, h7, h8, h9, h10⟩ := run (emitMacroToBuf_u128Sub_spec defaultZoneMap base _ b0 i cT cA r0 r1 r2 r3 a0 a1 0 true (by omega) (by omega) h2 h3 hne z1 z2)
      have e0 := boundaryReg hrel (show r0.toNat < 11 by omega)
      have e1 := boundaryReg hrel (show r1.toNat < 11 by omega)
      have e2 := boundaryReg hrel h2
      have e3 := boundaryReg hrel h3
      rw [e0, e2] at h8 h10
      rw [e0, e1, e2, e3] at h9
      refine ⟨_, _, _, t, h4, ⟨h0, h1, hne⟩, ⟨hm.1, hm.2⟩, .sub _ _ _ _, h5, ⟨h6, h7⟩, h8, ?_, h10⟩
      rw [h9]
      by_cases hc : st.vm.getReg r0 ≥ st.vm.getReg r2
      · rw [if_pos (show (st.vm.getReg r2).toBitVec.toNat ≤ (st.vm.getReg r0).toBitVec.toNat from hc), decide_eq_true hc]; rfl
      · rw [if_neg (show ¬ (st.vm.getReg r2).toBitVec.toNat ≤ (st.vm.getReg r0).toBitVec.toNat from hc), decide_eq_false hc]; rfl
    all_goals exact absurd hm (by simp only [wideSlot, Bool.false_eq_true, not_false_eq_true])

/-- **The 128-bit macros**, wherever their words sit in the relocated image. -/
theorem sim_wideMacro (base : BitVec 64) {b cb : CodeBuf} {offs : Array UInt32} {env : EmitEnv} {i n : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s : ArmState} (hwf : OperandWf ir) (hm : wideSlot (ir.getSlot st.vm.pc) = true) (hsize : 11 ≤ st.vm.regs.size)
    (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : (((ir.getSlot st.vm.pc).maxCu : Nat) : Int) ≤ st.vm.cu.toInt) (hrel : Boundary s st (n + (ir.getSlot st.vm.pc).maxCu))
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc (ir.getSlot st.vm.pc)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    ShortStep base (applyArm64Fixups cb offs) ir sys st s (ir.getSlot st.vm.pc).maxCu n (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan)
      (i + measureOpWords env st.vm.pc (ir.getSlot st.vm.pc)) := by
  have hok := hwf _ hpc
  generalize hop : ir.getSlot st.vm.pc = op at hm hok hfund hrel ext ⊢
  have hcu : ¬ st.vm.cu ≤ 0 := by
    have := (wideSlot_meta hm).2.2
    rw [Int64.le_iff_toInt_le]
    show ¬ st.vm.cu.toInt ≤ 0
    omega
  cases op with
  | macroOp kind span cT cA r0 r1 r2 r3 a0 a1 =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok
    obtain ⟨⟨hok, -⟩, -⟩ := hok
    have hfund : ((max (decodeMacroCu cT) (decodeMacroCu cA) : Nat) : Int) ≤ st.vm.cu.toInt := hfund
    obtain ⟨x, y, taken, t, run, R⟩ := wideMacro_run base hok hm hrel hw hsz ext hat
    have hle := macroCost_le cT cA taken
    obtain ⟨⟨h0, h1, hne⟩, ⟨n1, n2⟩, g, f, a, e0, e1, c⟩ := R
    cases g with
    | add => exact wide_finish hsize hrel h0 h1 hne n1 n2 (guest_wideAdd hcu hpc hcold hop rfl (by omega)) run f a e0 e1 c
    | sub => exact wide_finish hsize hrel h0 h1 hne n1 n2 (guest_wideSub hcu hpc hcold hop rfl (by omega)) run f a e0 e1 c
  | _ => simp only [wideSlot, Bool.false_eq_true] at hm

#trjitt_verify_axioms wideMacro_run
#trjitt_verify_axioms sim_wideMacro

end Trjitt.Backend.Arm64OpSimMacro
