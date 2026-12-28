import Trjitt.Backend.Arm64PlanDefs
import Trjitt.Backend.Arm64DivHost

/-!
# ARM64 simulation of division

Every `div`, `mod`, `sdiv` and `smod` slot, 64- and 32-bit, register and immediate. The host either
reaches the word after the slot with the result in `dst`, or stands at the first word of the
fault stub the driver allotted: one for a zero divisor, one for `INT_MIN / -1`. The guest halts in
exactly the same cases, with the same fault kind.

The case split and the guest side (`isZero`, `isMin`, `isM1`, `divVal`, `DivGuest`) are shared with
the x86-64 proof.
-/

namespace Trjitt.Backend.Arm64OpSimDiv
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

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
open Trjitt.Backend.BitVecBridges hiding uint64_toUInt32_toBitVec
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost
open Trjitt.Backend.X64OpSimDivMacro (divOp isZero isM1 isMin divVal DivGuest eval_div kind_div)
open Trjitt.Backend.Arm64IsaLemmas (xCu xTmp1 xTmp2 xTmp3 sbpfGpr_ne_31 sbpfGpr_ne_xTmp1
  sbpfGpr_ne_xTmp2)

section Runs
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {tgt : UInt32} {i j : Nat}
  {s : ArmState} {dst : Reg}

local notation "img" => applyArm64Fixups cb offs

/-- **The host half of a division.** A zero divisor leaves for word `jz`, the overflow for `jo`;
    otherwise `dst` receives the value. -/
structure DivHost (base : BitVec 64) (im : ByteArray) (dst : Reg) (s : ArmState) (b' : CodeBuf)
    (p jz jo : Nat) (z o : Bool) (v : UInt64) : Prop where
  zero : z = true → Leaves base im s jz
  ovf : z = false → o = true → Leaves base im s jo
  value : z = false → o = false → AluHost base im dst s b' p v

/-! ### By a register -/

/-- Leave for `dz` when the divisor `rs` is zero, in its low half for the 32-bit form. -/
def zeroGuard (w32 : Bool) (b : CodeBuf) (rs : BitVec 5) (dz : UInt32) : CodeBuf :=
  if w32 then emitCbz32ToTarget b rs dz
  else emitCbzToTarget b rs dz true

/-- The words of a division by the register `rs`. -/
def divReg (w32 sg q : Bool) (b : CodeBuf) (rd rs : BitVec 5) (dz dov : UInt32) : CodeBuf :=
  divTail w32 sg q (if sg then ovfGuard w32 (zeroGuard w32 b rs dz) rd rs dov else zeroGuard w32 b rs dz) rd rs

def divRegWords (sg q : Bool) : Nat :=
  1 + (if sg then 5 else 0) + (if q then 1 else 2)

theorem emitAlu64Reg_div (b : CodeBuf) (sg q : Bool) (dst src : Reg) (dz dov : UInt32) :
    emitAlu64RegToBuf b (divOp sg q) dst src dz dov = divReg false sg q b (gprOf dst) (gprOf src) dz dov ∧
      measureAlu64RegWords (divOp sg q) dst src = divRegWords sg q := by
  cases sg <;> cases q <;> constructor <;>
    simp only [divOp, emitAlu64RegToBuf, measureAlu64RegWords,
      divReg, divRegWords, zeroGuard, ovfGuard, minGuard, divTail, divWord, msubWord, ↓reduceIte,
      Bool.false_eq_true]

theorem emitAlu32Reg_div (b : CodeBuf) (ver : Version) (sg q : Bool) (dst src : Reg) (dz dov : UInt32) :
    emitAlu32RegToBuf b ver (divOp sg q) dst src dz dov = divReg true sg q b (gprOf dst) (gprOf src) dz dov ∧
      measureAlu32RegWords ver (divOp sg q) = divRegWords sg q := by
  cases sg <;> cases q <;> constructor <;>
    simp only [divOp, emitAlu32RegToBuf, measureAlu32RegWords,
      divReg, divRegWords, zeroGuard, ovfGuard, minGuard, divTail, divWord, msubWord, ↓reduceIte,
      Bool.false_eq_true]

theorem divTail_ext (w32 sg q : Bool) (b : CodeBuf) (rd rs : BitVec 5) :
    CodeBufExtends b (divTail w32 sg q b rd rs) := by
  cases q
  · exact (CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _)
  · exact CodeBufExtends.emitArm64Word _ _

theorem ovfGuard_ext (w32 : Bool) (b : CodeBuf) (rd rs : BitVec 5) (dov : UInt32)
    (hfit : (ovfGuard w32 b rd rs dov).bytes.size < 2 ^ 32) : CodeBufExtends b (ovfGuard w32 b rd rs dov) :=
  ((CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _)).trans (minGuard_ext _ _ _ _ hfit)

theorem zeroGuard_size (w32 : Bool) (b : CodeBuf) (rs : BitVec 5) (dz : UInt32) :
    (zeroGuard w32 b rs dz).bytes.size = b.bytes.size + 4 := by
  cases w32 <;> simp [zeroGuard, measureBcondWords]

theorem zeroGuard_host (w32 : Bool) {src : Reg} {y : UInt64} (hs : src.toNat < 11)
    (hy : r (.GPR (gprOf src)) s = y.toBitVec) (h : Here base img b i s)
    (ext : CodeBufExtends (zeroGuard w32 b (gprOf src) tgt) cb)
    (L : Link cb offs tgt i 1 j 18) :
    (isZero w32 y = true → Leaves base img s j) ∧
    (isZero w32 y = false → Passes base img s (zeroGuard w32 b (gprOf src) tgt) (i + 1)) := by
  have h2 : gprOf src ≠ 31#5 := sbpfGpr_ne_31 hs
  cases w32
  · simp only [zeroGuard, Bool.false_eq_true, ↓reduceIte] at ext ⊢
    have hz : isZero false y = decide (r (.GPR (gprOf src)) s = 0#64) := by
      rw [hy]; exact beq_zero64 y
    obtain ⟨g1, g2⟩ := run_cbz h2 h ext L
    rw [hz]
    exact ⟨fun h => g1 (of_decide_eq_true h), fun h => g2 (of_decide_eq_false h)⟩
  · simp only [zeroGuard, ↓reduceIte] at ext ⊢
    have hz : isZero true y = decide (setWidth 32 (r (.GPR (gprOf src)) s) = 0#32) := by
      rw [hy, ← uint64_toUInt32_toBitVec]
      show (y.toUInt32 == 0) = _
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun h0 => by rw [h0]; rfl, fun h0 => UInt32.toBitVec_inj.mp h0⟩
    obtain ⟨g1, g2⟩ := run_cbz32 h2 h ext L
    rw [hz]
    exact ⟨fun h => g1 (of_decide_eq_true h), fun h => g2 (of_decide_eq_false h)⟩

theorem zeroGuard_ext (w32 : Bool) (b : CodeBuf) (rs : BitVec 5) (dz : UInt32)
    (hfit : (zeroGuard w32 b rs dz).bytes.size < 2 ^ 32) : CodeBufExtends b (zeroGuard w32 b rs dz) := by
  rw [zeroGuard_size] at hfit
  cases w32 <;> exact CodeBufExtends.emitFixupWord _ _ _ _ (by omega)

theorem reads_of {w32 : Bool} {x : BitVec 64} {y : UInt64} (h : x = y.toBitVec) : Reads w32 x y := by
  cases w32
  · exact h
  · show setWidth 32 x = _
    rw [h, uint64_toUInt32_toBitVec]

theorem divReg_host (w32 sg q : Bool) {src : Reg} {x y : UInt64} {dz dov : UInt32} {jz jo : Nat}
    (hd : dst.toNat < 10) (hs : src.toNat < 11)
    (hx : r (.GPR (gprOf dst)) s = x.toBitVec) (hy : r (.GPR (gprOf src)) s = y.toBitVec)
    (h : Here base img b i s)
    (ext : CodeBufExtends (divReg w32 sg q b (gprOf dst) (gprOf src) dz dov) cb)
    (Lz : Link cb offs dz i (divRegWords sg q) jz 18)
    (Lo : sg = true → Link cb offs dov i (divRegWords sg q) jo 18) :
    DivHost base img dst s (divReg w32 sg q b (gprOf dst) (gprOf src) dz dov)
      (i + divRegWords sg q) jz jo (isZero w32 y) (sg && isMin w32 x && isM1 w32 y)
      (divVal w32 sg q x y) := by
  have h2 : gprOf src ≠ 31#5 := sbpfGpr_ne_31 hs
  have hs2 : gprOf src ≠ xTmp2 := sbpfGpr_ne_xTmp2 hs
  unfold divReg at ext ⊢
  have e3 := (divTail_ext _ _ _ _ _ _).trans ext
  have fit3 := Nat.lt_of_le_of_lt e3.bytesPrefix.1 Lz.small
  cases sg
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and] at ext e3 ⊢
    have hW : divRegWords false q = 1 + if q then 1 else 2 := rfl
    obtain ⟨g1, g2⟩ := zeroGuard_host w32 hs hy h e3 (Lz.sub (Nat.le_refl _) (by omega))
    refine ⟨g1, fun _ h => absurd h (by decide), fun hz _ => ?_⟩
    obtain ⟨m, t, hk, hr⟩ := g2 hz
    exact (AluHost.prepend hr hk (divTail_host w32 false q hd h2 hs2 ((keeps_gpr hr hk (by omega)).trans hx)
      (reads_of ((keeps_gpr hr hk hs).trans hy)) hz hr.here ext)).cast (by omega)
  · simp only [↓reduceIte, Bool.true_and] at ext e3 fit3 ⊢
    have hW : divRegWords true q = 1 + 5 + if q then 1 else 2 := rfl
    have e2 := (ovfGuard_ext w32 _ _ _ _ fit3).trans e3
    obtain ⟨g1, g2⟩ := zeroGuard_host w32 hs hy h e2 (Lz.sub (Nat.le_refl _) (by omega))
    have L := (Lo rfl).sub (i' := i + 1) (len' := 5) (by omega) (by omega)
    have second : isZero w32 y = false → ∃ m t, Keeps m (fun _ => True) ∧
        HostRun base img m s (zeroGuard w32 b (gprOf src) dz) (i + 1) t ∧
        ((isMin w32 x && isM1 w32 y) = true → Leaves base img t jo) ∧
        ((isMin w32 x && isM1 w32 y) = false → Passes base img t
          (ovfGuard w32 (zeroGuard w32 b (gprOf src) dz) (gprOf dst) (gprOf src) dov) (i + 1 + 5)) := by
      intro hz
      obtain ⟨m, t, hk, hr⟩ := g2 hz
      exact ⟨m, t, hk, hr, ovfGuard_host w32 hd ((keeps_gpr hr hk (by omega)).trans hx)
        ((keeps_gpr hr hk hs).trans hy) hr.here e3 L⟩
    refine ⟨g1, fun hz ho => ?_, fun hz ho => ?_⟩ <;> obtain ⟨m, t, hk, hr, f1, f2⟩ := second hz
    · exact leaves_after hr hk (f1 ho)
    · obtain ⟨m', u, hk', hr'⟩ := passes_after hr hk (f2 ho)
      exact (AluHost.prepend hr' hk' (divTail_host w32 true q hd h2 hs2 ((keeps_gpr hr' hk' (by omega)).trans hx)
        (reads_of ((keeps_gpr hr' hk' hs).trans hy)) hz hr'.here ext)).cast (by omega)

/-! ### By an immediate -/

theorem run_nop (h : Here base img b i s) (ext : CodeBufExtends (b.emitArm64Word encodeNop) cb) :
    ∃ t, HostRun base img 0 s (b.emitArm64Word encodeNop) (i + 1) t := by
  have hf := fetch_emitted_word h.wf h.pos ext h.at'.1
  have hs : stepi_arm64_ext s = w .PC (wordAddr base i + 4#64) s := by
    rw [stepi_ext_eq_stepi_of_decode h.err h.at'.2 hf decode_encodeNop ⟨trivial, trivial⟩
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
    exact stepi_encodeNop s _ h.err h.at'.2 hf
  have hr := stepN_arm64HostMachine_of_runSteps 1 s
  change StepN _ 1 s (stepi_arm64_ext s) at hr
  rw [hs] at hr
  have ff := arm64Frame_w_pc defaultZoneMap (wordAddr base i + 4#64) h.err
  exact ⟨_, ⟨1, hr⟩, ff, ff.err, h.wf.emitArm64Word _, by rw [emitArm64Word_size, h.pos]; omega,
    loadedArm64_of_program_eq h.at'.1 ff.prog, r_of_w_same.trans (wordAddr_succ _ _)⟩

/-- A padding word after a value. -/
theorem AluHost.nop {b₁ : CodeBuf} {p : Nat} {v : UInt64}
    (h : CodeBufExtends b₁ cb → AluHost base img dst s b₁ p v)
    (ext : CodeBufExtends (b₁.emitArm64Word encodeNop) cb) :
    AluHost base img dst s (b₁.emitArm64Word encodeNop) (p + 1) v := by
  obtain ⟨m, t, hr, hk, hv⟩ := h ((CodeBufExtends.emitArm64Word _ _).trans ext)
  obtain ⟨u, hr'⟩ := run_nop hr.here ext
  exact ⟨_, u, hr.trans hr', hk.or (keeps_zero _), (hr'.frame.gpr _ (by simp)).trans hv⟩

/-- The result of dividing by `-1`: the negation, or a zero remainder. -/
def negWord (w32 q : Bool) (rd : BitVec 5) : BitVec 32 :=
  if q then (if w32 then encodeSubReg32 rd 31#5 rd else encodeNeg64 rd rd) else encodeMovz64 rd 0#16 0#2

/-- The words of a signed division by the immediate `-1`. -/
def divM1 (w32 q : Bool) (b : CodeBuf) (rd : BitVec 5) (dov : UInt32) : CodeBuf :=
  let b4 := ((minGuard w32 b rd dov).emitArm64Word (negWord w32 q rd)).emitArm64Word encodeNop
  if w32 then b4.emitArm64Word encodeNop else b4

/-- The words of a division by an immediate whose materialised value is `u`. -/
def divImm (w32 sg q m1 : Bool) (b : CodeBuf) (rd : BitVec 5) (u : UInt64) (zero : Bool)
    (dz dov : UInt32) : CodeBuf :=
  if zero then emitBToTarget b dz
  else if sg && m1 then divM1 w32 q b rd dov
  else divTail w32 sg q (emitMovImm64ToBuf b xTmp1 u) rd xTmp1

def divImmWords (w32 sg q m1 : Bool) (u : UInt64) (zero : Bool) : Nat :=
  if zero then 1 else if sg && m1 then (if w32 then 6 else 5)
  else measureMovImm64Words u + (if q then 1 else 2)

theorem divVal_m1 (w32 q : Bool) {x y : UInt64} (hy : isM1 w32 y = true) :
    divVal w32 true q x y = if q then (if w32 then (0 - x.toUInt32).toUInt64 else 0 - x) else 0 := by
  cases w32 <;> simp only [isM1, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hy
  · subst hy; exact (X64OpSimDivMacro.divVal_neg1 q x).1
  · rw [(X64OpSimDivMacro.div_low (y' := 0xFFFFFFFFFFFFFFFF) (hy.trans (by decide)) true q x).1]
    exact (X64OpSimDivMacro.divVal_neg1 q x).2

theorem divImm_host (w32 sg q m1 zero : Bool) {x y u : UInt64} {dz dov : UInt32} {jz jo : Nat}
    (hd : dst.toNat < 10) (hx : r (.GPR (gprOf dst)) s = x.toBitVec)
    (hy : Reads w32 u.toBitVec y) (hz : isZero w32 y = zero) (hm : sg = true → isM1 w32 y = m1)
    (h : Here base img b i s)
    (ext : CodeBufExtends (divImm w32 sg q m1 b (gprOf dst) u zero dz dov) cb)
    (Lz : zero = true → Link cb offs dz i (divImmWords w32 sg q m1 u zero) jz 25)
    (Lo : (sg && m1 && !zero) = true → Link cb offs dov i (divImmWords w32 sg q m1 u zero) jo 18) :
    DivHost base img dst s (divImm w32 sg q m1 b (gprOf dst) u zero dz dov)
      (i + divImmWords w32 sg q m1 u zero) jz jo (isZero w32 y) (sg && isMin w32 x && isM1 w32 y)
      (divVal w32 sg q x y) := by
  have h1 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  rw [hz]
  cases zero
  case true =>
    have Lz := Lz rfl
    simp only [divImm, divImmWords, ↓reduceIte] at ext Lz ⊢
    refine ⟨fun _ => ⟨0, keeps_zero _, ?_⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    have hle := ext.bytesPrefix.1
    rw [emitBToTarget_size] at hle
    exact Jumps.of_step (f := fun _ => jz) (emitBToTarget_spec defaultZoneMap base
      (Lz.site h (by omega) (Nat.le_refl _) (by omega)) ext) h.err h.at'
  refine ⟨fun h => absurd h (by decide), fun _ ho => ?_, fun _ ho => ?_⟩
  · -- the overflow needs a signed division by `-1`
    simp only [Bool.and_eq_true] at ho
    obtain ⟨⟨rfl, hmin⟩, hm1⟩ := ho
    have : m1 = true := (hm rfl).symm.trans hm1
    subst this
    have L := Lo rfl
    simp only [divImm, divImmWords, Bool.false_eq_true, ↓reduceIte, Bool.and_self] at ext L
    have e3 : CodeBufExtends (minGuard w32 b (gprOf dst) dov) cb := by
      refine CodeBufExtends.trans ?_ ext
      unfold divM1
      have := (CodeBufExtends.emitArm64Word (minGuard w32 b (gprOf dst) dov) (negWord w32 q (gprOf dst))).trans
        (CodeBufExtends.emitArm64Word _ encodeNop)
      cases w32
      · exact this
      · exact this.trans (CodeBufExtends.emitArm64Word _ encodeNop)
    exact (minGuard_host w32 hd hx h e3 (L.sub (by omega) (by cases w32 <;> simp))).1 hmin
  · by_cases hs : (sg && m1) = true
    · simp only [Bool.and_eq_true] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have L := Lo rfl
      have hm1 := hm rfl
      simp only [hm1, Bool.true_and, Bool.and_true] at ho
      simp only [divImm, divImmWords, Bool.false_eq_true, ↓reduceIte, Bool.and_self] at ext L ⊢
      have val : CodeBufExtends ((minGuard w32 b (gprOf dst) dov).emitArm64Word (negWord w32 q (gprOf dst))) cb →
          AluHost base img dst s ((minGuard w32 b (gprOf dst) dov).emitArm64Word (negWord w32 q (gprOf dst)))
            (i + 3 + 1) (divVal w32 true q x y) := by
        intro e
        obtain ⟨m, t, hk, hr⟩ := (minGuard_host w32 hd hx h ((CodeBufExtends.emitArm64Word _ _).trans e)
          (L.sub (by omega) (by cases w32 <;> simp))).2 ho
        have ex := (keeps_gpr hr hk (reg := dst) (by omega)).trans hx
        refine AluHost.prepend hr hk ?_
        rw [divVal_m1 w32 q hm1]
        cases q
        · exact alu_word hd (word_movz64 h1 0#16 0#2) hr.here e rfl
        · cases w32
          · exact alu_word hd (word_neg64 h1 h1) hr.here e (by rw [ex]; rfl)
          · exact alu_word hd (word_neg32 h1 h1) hr.here e (by
              rw [ex]; simp only [↓reduceIte]
              rw [uint32_toUInt64_toBitVec, UInt32.toBitVec_sub, uint64_toUInt32_toBitVec]; rfl)
      unfold divM1 at ext ⊢
      cases w32
      · exact (AluHost.nop val ext).cast (by simp)
      · exact (AluHost.nop (fun e => AluHost.nop val e) ext).cast (by simp)
    · have hs' : (sg && m1) = false := by simpa using hs
      simp only [divImm, divImmWords, Bool.false_eq_true, ↓reduceIte, hs'] at ext ⊢
      obtain ⟨t, hr, hv⟩ := run_mov (rd := xTmp1) (by decide) u h ((divTail_ext _ _ _ _ _ _).trans ext)
      refine (AluHost.prepend hr (keeps_tmp1 _) (divTail_host w32 sg q hd (by decide) (by decide)
        ((keeps_gpr hr (keeps_tmp1 _) (by omega)).trans hx) (by rw [hv]; exact hy) hz hr.here ext)).cast ?_
      omega

/-! ## Slots -/

/-- The guest halts, and the host stands at word `q` with the guest registers, the meter of the
    halting state less the `n` units still to refund, and everything outside scratch in place. -/
def TrapStep (base : BitVec 64) (im : ByteArray) (ir : PackedIrProg) (sys : SyscallHandler)
    (st : PackedIrState) (s : ArmState) (code : ExitCode) (vm' : VmState) (n q : Nat) : Prop :=
  stepPackedIr ir sys st = .halt code vm' ∧ ∃ k t, StepN arm64HostMachine k s t ∧
    Boundary t { vm := vm' } n ∧ AtWord base im q t ∧ Arm64Frame defaultZoneMap scratchMask 0 s t

/-- **What a dividing slot does**: the slot step; or a zero divisor, at word `jz`; or a signed
    overflow, at word `jo`. -/
def DivOutcome (base : BitVec 64) (im : ByteArray) (ir : PackedIrProg) (sys : SyscallHandler)
    (st : PackedIrState) (s : ArmState) (n p jz jo : Nat) : Prop :=
  SlotStep Quiet base im ir sys st s n (st.vm.pc + 1) p ∨
  TrapStep base im ir sys st s .divByZeroOrOverflow
    { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO } n jz ∨
  TrapStep base im ir sys st s .divByZeroOrOverflow
    { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_OVERFLOW } n jo

theorem outcome {im : ByteArray} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {w32 sg q : Bool} {d : Fin 10} {y : UInt64} {b' : CodeBuf} {n p jz jo : Nat}
    (hsize : 11 ≤ st.vm.regs.size) (hrel : Boundary s st (n + 1))
    (guest : DivGuest ir sys st w32 sg q d y)
    (host : DivHost base im d.val.toUInt8 s b' p jz jo (isZero w32 y)
      (sg && isMin w32 (st.vm.getReg d.val.toUInt8) && isM1 w32 y)
      (divVal w32 sg q (st.vm.getReg d.val.toUInt8) y)) :
    DivOutcome base im ir sys st s n p jz jo := by
  have hd : (d.val.toUInt8).toNat < 10 := (by decide : ∀ e : Fin 10, (e.val.toUInt8).toNat < 10) d
  have leave : ∀ (fk : UInt8) (q' : Nat), Leaves base im s q' → ∃ k t, StepN arm64HostMachine k s t ∧
      Boundary t { vm := { st.vm with cu := st.vm.cu - 1, faultKind := fk } } n ∧ AtWord base im q' t ∧
      Arm64Frame defaultZoneMap scratchMask 0 s t := by
    intro fk q' ⟨m, hk, k, t, hr, hf, ha⟩
    refine ⟨k, t, hr, boundary_of_frame hrel hf rfl hk.1 (fun j => ?_), ha, quietFrame hf hk.2.2 rfl⟩
    rw [hf.gpr (Arm64IsaLemmas.sbpfGpr j.val) (hk.2.1 j.val j.isLt trivial), hrel.2.2 j]; rfl
  obtain ⟨g1, g2, g3⟩ := guest
  cases hz : isZero w32 y
  · cases ho : (sg && isMin w32 (st.vm.getReg d.val.toUInt8) && isM1 w32 y)
    · exact .inl (slot_of_alu hd hsize hrel (g1 hz ho) (host.value hz ho))
    · exact .inr (.inr ⟨g3 ho, leave _ _ (host.ovf hz ho)⟩)
  · exact .inr (.inl ⟨g2 hz, leave _ _ (host.zero hz)⟩)

/-! ### The emitter and the guest, for each form -/

/-- The divisor of a 64-bit immediate form: the unsigned `PQR` forms zero-extend it. -/
def immDivisor (ver : Version) (sg : Bool) (imm : Int32) : UInt64 :=
  if sg then sext32To64 imm else if ver.enablePqr then imm.toUInt32.toUInt64 else sext32To64 imm

theorem emitAlu64Imm_div (b : CodeBuf) (ver : Version) (sg q : Bool) (dst : Reg) (imm : Int32) (dz dov : UInt32) :
    emitAlu64ImmToBuf b ver (divOp sg q) dst imm dz dov =
      divImm false sg q (imm == -1) b (gprOf dst) (immDivisor ver sg imm) (immDivisor ver sg imm == 0) dz dov ∧
    measureAlu64ImmWords ver (divOp sg q) imm =
      divImmWords false sg q (imm == -1) (immDivisor ver sg imm) (immDivisor ver sg imm == 0) := by
  cases sg <;> cases q <;> constructor <;>
    simp only [divOp, emitAlu64ImmToBuf, measureAlu64ImmWords, divImm, divImmWords, immDivisor, divM1, negWord,
      minGuard, divTail, divWord, msubWord, ↓reduceIte, Bool.false_eq_true, Bool.true_and, Bool.false_and]

theorem emitAlu32Imm_div (b : CodeBuf) (ver : Version) (sg q : Bool) (dst : Reg) (imm : Int32) (dz dov : UInt32) :
    emitAlu32ImmToBuf b ver (divOp sg q) dst imm dz dov =
      divImm true sg q (imm == -1) b (gprOf dst) imm.toUInt32.toUInt64 (imm.toUInt32 == 0) dz dov ∧
    measureAlu32ImmWords ver (divOp sg q) imm =
      divImmWords true sg q (imm == -1) imm.toUInt32.toUInt64 (imm.toUInt32 == 0) := by
  cases sg <;> cases q <;> constructor <;>
    simp only [divOp, emitAlu32ImmToBuf, measureAlu32ImmWords, divImm, divImmWords, divM1, negWord,
      minGuard, divTail, divWord, msubWord, ↓reduceIte, Bool.false_eq_true, Bool.true_and, Bool.false_and]

theorem evalAlu64_imm (ver : Version) (sg q : Bool) (x : UInt64) (imm : Int32) :
    evalAlu64 ver (divOp sg q) true x (sext32To64 imm) =
      evalAlu64 ver (divOp sg q) false x (immDivisor ver sg imm) := by
  cases sg <;> cases q <;> cases h : ver.enablePqr <;>
    simp only [divOp, evalAlu64, immDivisor, h, zext32_sext, Bool.true_and, Bool.false_and, ↓reduceIte,
      Bool.false_eq_true]

theorem guest_imm64 {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {sg q : Bool} {d : Fin 10}
    {imm : Int32} (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm (divOp sg q) d.val.toUInt8 imm) :
    DivGuest ir sys st false sg q d (immDivisor ir.version sg imm) := by
  refine X64OpSimDivMacro.DivGuest.of_eval (isImm := false) rfl (fun v hv => ?_) (fun hv => ?_) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ← evalAlu64_imm] at hv
  · exact guest_alu64Imm hcu hpc hcold hop hv
  · refine (X64OpSimTrap.guest_alu64Imm_trap hcu hpc hcold hop hv).trans ?_
    cases sg
    · cases q <;> rfl
    · rfl

/-- Only signed division can overflow. A constant must also be minus one. -/
def signedSlot : IrOpView → Bool
  | .alu64Imm aop _ _ | .alu64Reg aop _ _ | .alu32Imm aop _ _ | .alu32Reg aop _ _ => aop == .sdiv || aop == .smod
  | _ => false

theorem divOp_add (sg q : Bool) : (divOp sg q == .add) = false := by cases sg <;> cases q <;> rfl

theorem divOp_of {aop : AluOp} (h : trapFree aop = false) :
    ∃ sg q, aop = divOp sg q ∧ (aop == .sdiv || aop == .smod) = sg := by
  cases aop <;> first
    | (exfalso; revert h; decide)
    | exact ⟨false, true, rfl, rfl⟩
    | exact ⟨false, false, rfl, rfl⟩
    | exact ⟨true, true, rfl, rfl⟩
    | exact ⟨true, false, rfl, rfl⟩

theorem fin_of {dst : Reg} (h : dst.toNat < 10) : ∃ d : Fin 10, dst = d.val.toUInt8 :=
  ⟨⟨dst.toNat, h⟩, by simp⟩

/-- The words of the slot contain a branch to the zero-divisor stub. -/
def zeroSite (ver : Version) : IrOpView → Bool
  | .alu64Imm aop _ imm => immDivisor ver (aop == .sdiv || aop == .smod) imm == 0
  | .alu32Imm _ _ imm => imm.toUInt32 == 0
  | _ => true

/-- Its reach: an immediate zero leaves by `B`, a register by `CBZ`. -/
def zeroBits : IrOpView → Nat
  | .alu64Imm _ _ _ | .alu32Imm _ _ _ => 25
  | _ => 18

/-- The words of the slot contain a branch to the overflow stub. -/
def ovfSite (ver : Version) (op : IrOpView) : Bool :=
  signedSlot op && match op with
  | .alu64Imm _ _ imm | .alu32Imm _ _ imm => imm == -1 && !zeroSite ver op
  | _ => true

/-- The divisor behind each trap of the guest. -/
theorem guest_sites {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {w32 sg q : Bool} {d : Fin 10} {y : UInt64}
    (g : DivGuest ir sys st w32 sg q d y) :
    (stepPackedIr ir sys st = .halt .divByZeroOrOverflow { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO } → isZero w32 y = true) ∧
    (stepPackedIr ir sys st = .halt .divByZeroOrOverflow { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_OVERFLOW } →
      isZero w32 y = false ∧ sg = true ∧ isM1 w32 y = true) := by
  obtain ⟨g1, g2, g3⟩ := g
  have ne : FAULT_DIV_BY_ZERO ≠ FAULT_DIV_OVERFLOW := by decide
  cases hz : isZero w32 y
  · cases ho : (sg && isMin w32 (st.vm.getReg d.val.toUInt8) && isM1 w32 y)
    · exact ⟨fun h => (nomatch (g1 hz ho).symm.trans h), fun h => (nomatch (g1 hz ho).symm.trans h)⟩
    · refine ⟨fun h => ?_, fun _ => ?_⟩
      · have e := h.symm.trans (g3 ho)
        injection e with _ e
        exact absurd (congrArg VmState.faultKind e) ne
      · simp only [Bool.and_eq_true] at ho
        exact ⟨rfl, ho.1.1, ho.2⟩
  · refine ⟨fun _ => rfl, fun h => ?_⟩
    have e := (g2 hz).symm.trans h
    injection e with _ e
    exact absurd (congrArg VmState.faultKind e) ne

/-- **A trap has its branch.** Where the guest divides by zero, the words of the slot branch to the zero-divisor stub, and where it
    overflows, to the overflow stub. -/
theorem trap_sites {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} (hwf : OperandWf ir)
    (hdiv : divSlot (ir.getSlot st.vm.pc) = true) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) :
    (stepPackedIr ir sys st = .halt .divByZeroOrOverflow { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO } →
      zeroSite ir.version (ir.getSlot st.vm.pc) = true) ∧
    (stepPackedIr ir sys st = .halt .divByZeroOrOverflow { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_OVERFLOW } →
      ovfSite ir.version (ir.getSlot st.vm.pc) = true) := by
  have hok := hwf _ hpc
  generalize hop : ir.getSlot st.vm.pc = op at hdiv hok ⊢
  cases op <;> simp only [divSlot, Bool.false_eq_true, Bool.not_eq_true'] at hdiv
  case alu64Imm aop dst imm =>
    obtain ⟨sg, q, rfl, hsg⟩ := divOp_of hdiv
    simp only [IrOpView.operandOk, wregOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨d, rfl⟩ := fin_of (hok.elim id fun h => absurd h.1.2 (by cases sg <;> cases q <;> decide))
    obtain ⟨g1, g2⟩ := guest_sites (guest_imm64 (sys := sys) hcu hpc hcold hop)
    simp only [ovfSite, zeroSite, signedSlot, hsg]
    refine ⟨g1, fun h => ?_⟩
    obtain ⟨z, rfl, m⟩ := g2 h
    have m' : (imm == -1) = true := (X64OpSimDivMacro.imm_neg1 imm).1.symm.trans m
    rw [show (immDivisor ir.version true imm == 0) = false from z, m']
    rfl
  case alu32Imm aop dst imm =>
    obtain ⟨sg, q, rfl, hsg⟩ := divOp_of hdiv
    simp only [IrOpView.operandOk, wregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨d, rfl⟩ := fin_of hok.1
    obtain ⟨g1, g2⟩ := guest_sites (X64OpSimDivMacro.DivGuest.imm (sys := sys) (w32 := true) rfl hcu hpc hcold hop)
    have ez : isZero true (sext32To64 imm) = (imm.toUInt32 == 0) := by
      show (_ == _) = _
      rw [low32_sext]
    have em : isM1 true (sext32To64 imm) = (imm == -1) := by
      show (_ == _) = _
      rw [low32_sext]
      exact (X64OpSimDivMacro.imm_neg1 imm).2.1
    rw [ez, em] at g2
    rw [ez] at g1
    simp only [ovfSite, zeroSite, signedSlot, hsg]
    refine ⟨g1, fun h => ?_⟩
    obtain ⟨z, rfl, m⟩ := g2 h
    rw [z, m]
    rfl
  case alu64Reg aop dst src =>
    obtain ⟨sg, q, rfl, hsg⟩ := divOp_of hdiv
    simp only [IrOpView.operandOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨d, rfl⟩ := fin_of hok.1.1
    simp only [ovfSite, zeroSite, signedSlot, hsg, Bool.and_true]
    exact ⟨fun _ => trivial, fun h => ((guest_sites (X64OpSimDivMacro.DivGuest.reg (w32 := false) hcu hpc hcold hop)).2 h).2.1⟩
  case alu32Reg aop dst src =>
    obtain ⟨sg, q, rfl, hsg⟩ := divOp_of hdiv
    simp only [IrOpView.operandOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨d, rfl⟩ := fin_of hok.1.1
    simp only [ovfSite, zeroSite, signedSlot, hsg, Bool.and_true]
    exact ⟨fun _ => trivial, fun h => ((guest_sites (X64OpSimDivMacro.DivGuest.reg (w32 := true) hcu hpc hcold hop)).2 h).2.1⟩

/-- **Every dividing slot** of an operand-well-formed program, wherever its words sit in the relocated
    image: 64- and 32-bit `div`, `mod`, `sdiv`, `smod`, by a register or an immediate. The two stubs
    are any words the slot's fault targets resolve to. -/
theorem sim_div (base : BitVec 64) {b cb : CodeBuf} {offs : Array UInt32} {env : EmitEnv}
    {i n jz jo : Nat} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {s : ArmState}
    (hwf : OperandWf ir) (hver : env.ver = ir.version)
    (hdiv : divSlot (ir.getSlot st.vm.pc) = true) (hsize : 11 ≤ st.vm.regs.size)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (Lz : zeroSite ir.version (ir.getSlot st.vm.pc) = true →
      Link cb offs (env.divZeroStubOf st.vm.pc) i (measureOpWords env st.vm.pc (ir.getSlot st.vm.pc)) jz
        (zeroBits (ir.getSlot st.vm.pc)))
    (Lo : ovfSite ir.version (ir.getSlot st.vm.pc) = true →
      Link cb offs (env.divOvfStubOf st.vm.pc) i (measureOpWords env st.vm.pc (ir.getSlot st.vm.pc)) jo 18)
    (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc (ir.getSlot st.vm.pc)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    DivOutcome base (applyArm64Fixups cb offs) ir sys st s n
      (i + measureOpWords env st.vm.pc (ir.getSlot st.vm.pc)) jz jo := by
  have hok := hwf _ hpc
  have here : Here base (applyArm64Fixups cb offs) b i s := ⟨hrel.1, hw, hsz, hat⟩
  generalize hop : ir.getSlot st.vm.pc = op at hdiv Lz Lo ext hok ⊢
  cases op <;> simp only [divSlot, Bool.false_eq_true, Bool.not_eq_true'] at hdiv
  case alu64Imm aop dst imm =>
    obtain ⟨sg, q, rfl, hsg⟩ := divOp_of hdiv
    simp only [IrOpView.operandOk, wregOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    have hd : dst.toNat < 10 := hok.elim id fun h => absurd h.1.2 (by cases sg <;> cases q <;> decide)
    obtain ⟨d, rfl⟩ := fin_of hd
    simp only [ovfSite, zeroSite, zeroBits, signedSlot, hsg, ← Bool.and_assoc] at Lo Lz
    simp only [emitOpToBuf, measureOpWords, divOp_add, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hver, (emitAlu64Imm_div _ _ _ _ _ _ _ _).1,
      (emitAlu64Imm_div b ir.version sg q d.val.toUInt8 imm 0 0).2] at ext Lz Lo ⊢
    refine outcome hsize hrel (guest_imm64 hcu hpc hcold hop) (divImm_host false sg q _ _ hd
      (boundaryReg hrel (by omega)) rfl rfl (fun h => ?_) here ext Lz Lo)
    subst h
    exact (X64OpSimDivMacro.imm_neg1 imm).1
  case alu32Imm aop dst imm =>
    obtain ⟨sg, q, rfl, hsg⟩ := divOp_of hdiv
    simp only [IrOpView.operandOk, wregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hd : dst.toNat < 10 := hok.1
    obtain ⟨d, rfl⟩ := fin_of hd
    simp only [ovfSite, zeroSite, zeroBits, signedSlot, hsg, ← Bool.and_assoc] at Lo Lz
    simp only [emitOpToBuf, measureOpWords, hver, (emitAlu32Imm_div _ _ _ _ _ _ _ _).1,
      (emitAlu32Imm_div b ir.version sg q d.val.toUInt8 imm 0 0).2] at ext Lz Lo ⊢
    refine outcome hsize hrel (X64OpSimDivMacro.DivGuest.imm (w32 := true) rfl hcu hpc hcold hop)
      (divImm_host true sg q _ _ hd (boundaryReg hrel (by omega)) ?_ ?_ (fun _ => ?_) here ext Lz Lo)
    · show setWidth 32 _ = _
      rw [low32_u64, low32_sext]
    · show (_ == _) = _
      rw [low32_sext]
    · show (_ == _) = _
      rw [low32_sext]
      exact (X64OpSimDivMacro.imm_neg1 imm).2.1
  case alu64Reg aop dst src =>
    obtain ⟨sg, q, rfl, hsg⟩ := divOp_of hdiv
    simp only [IrOpView.operandOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hd : dst.toNat < 10 := hok.1.1
    obtain ⟨d, rfl⟩ := fin_of hd
    simp only [ovfSite, zeroSite, zeroBits, signedSlot, hsg, Bool.and_true, forall_const] at Lo Lz
    simp only [emitOpToBuf, measureOpWords, (emitAlu64Reg_div _ _ _ _ _ _ _).1,
      (emitAlu64Reg_div b sg q d.val.toUInt8 src 0 0).2] at ext Lz Lo ⊢
    exact outcome hsize hrel (X64OpSimDivMacro.DivGuest.reg (w32 := false) hcu hpc hcold hop)
      (divReg_host false sg q hd hok.1.2 (boundaryReg hrel (by omega)) (boundaryReg hrel hok.1.2) here ext Lz Lo)
  case alu32Reg aop dst src =>
    obtain ⟨sg, q, rfl, hsg⟩ := divOp_of hdiv
    simp only [IrOpView.operandOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hd : dst.toNat < 10 := hok.1.1
    obtain ⟨d, rfl⟩ := fin_of hd
    simp only [ovfSite, zeroSite, zeroBits, signedSlot, hsg, Bool.and_true, forall_const] at Lo Lz
    simp only [emitOpToBuf, measureOpWords, hver, (emitAlu32Reg_div _ _ _ _ _ _ _ _).1,
      (emitAlu32Reg_div b ir.version sg q d.val.toUInt8 src 0 0).2] at ext Lz Lo ⊢
    exact outcome hsize hrel (X64OpSimDivMacro.DivGuest.reg (w32 := true) hcu hpc hcold hop)
      (divReg_host true sg q hd hok.1.2 (boundaryReg hrel (by omega)) (boundaryReg hrel hok.1.2) here ext Lz Lo)

end Runs

#trjitt_verify_axioms divReg_host
#trjitt_verify_axioms divImm_host
#trjitt_verify_axioms sim_div
#trjitt_verify_axioms trap_sites

end Trjitt.Backend.Arm64OpSimDiv
