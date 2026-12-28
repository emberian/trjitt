-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64PairMacro
import Trjitt.Backend.KeyStep

/-!
# The words of a comparison of two keys

`key_words`: from both window registers to `x13`, which is zero exactly if the keys agree. Three scratch registers and the flags are all that changes.
-/

namespace Trjitt.Backend.Arm64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64FrameHost Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Walk
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64Rel
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 sbpfGpr)

set_option autoImplicit false
set_option maxHeartbeats 400000

section
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i j : Nat} {s v : ArmState}

/-- The scratch registers of the comparison, and the flags. -/
abbrev keyMask : UInt32 := regBit xTmp1.toNat ||| regBit xTmp2.toNat ||| regBit xTmp3.toNat ||| flagsBit

theorem keys_key : Keeps keyMask (fun _ => True) := by
  refine ⟨show ((keyMask &&& regBit xCu.toNat) == 0) = true by decide, fun j hj _ => ?_, show ((keyMask &&& scratchMask) == keyMask) = true by decide⟩
  have : ∀ j : Fin 11, ((keyMask &&& regBit (sbpfGpr j.val).toNat) == 0) = true := by decide
  exact this ⟨j, hj⟩

/-- A stage that writes `rt`, behind the ones from `s` to `v`. -/
theorem key_stage {m : UInt32} {b' : CodeBuf} {j' : Nat} {w : ArmState} {rt : BitVec 5} (h : HostRun base (applyArm64Fixups cb offs) keyMask s b j v) (h' : HostRun base (applyArm64Fixups cb offs) m v b' j' w)
    (hm : ((m &&& regBit rt.toNat) == m) = true) (hrt : rt = 13#5 ∨ rt = 14#5 ∨ rt = 15#5) :
    HostRun base (applyArm64Fixups cb offs) keyMask s b' j' w ∧ ∀ x, x ≠ rt → r (.GPR x) w = r (.GPR x) v := by
  have f : Arm64Frame defaultZoneMap (regBit rt.toNat) 0 v w := h'.frame.weaken hm (by decide)
  have g : Arm64Frame defaultZoneMap keyMask 0 v w := f.weaken (by rcases hrt with rfl | rfl | rfl <;> decide) (by decide)
  obtain ⟨k1, r1⟩ := h.run
  obtain ⟨k2, r2⟩ := h'.run
  exact ⟨⟨⟨_, r1.trans r2⟩, (h.frame.trans g).weaken (by decide) (by decide), h'.here⟩, fun x hx => f.gpr x (regBit_disj_of_ne (Ne.symm hx))⟩

theorem mask_self (rt : BitVec 5) (hrt : rt = 13#5 ∨ rt = 14#5 ∨ rt = 15#5) : ((regBit rt.toNat &&& regBit rt.toNat) == regBit rt.toNat) = true := by rcases hrt with rfl | rfl | rfl <;> decide

/-- One word of a key into a scratch register. -/
theorem key_fetch {rt rn : BitVec 5} {d : Nat} (hrt : rt = 13#5 ∨ rt = 14#5 ∨ rt = 15#5) (hrn : rn = 16#5 ∨ rn = 17#5) (h : HostRun base (applyArm64Fixups cb offs) keyMask s b j v)
    (ext : CodeBufExtends (emitFastWinLoadToBuf b rn .b8 rt d) cb) : ∃ w, HostRun base (applyArm64Fixups cb offs) keyMask s (emitFastWinLoadToBuf b rn .b8 rt d) (j + measureFastWinAccessWords .b8 d) w ∧
      r (.GPR rt) w = read_mem_bytes 8 (r (.GPR rn) s + BitVec.ofNat 64 d) s ∧ ∀ x, x ≠ rt → r (.GPR x) w = r (.GPR x) v := by
  have h1 : rt ≠ 31#5 := by rcases hrt with rfl | rfl | rfl <;> decide
  have h2 : rn ≠ 31#5 := by rcases hrn with rfl | rfl <;> decide
  have hne : rt ≠ rn := by rcases hrt with rfl | rfl | rfl <;> rcases hrn with rfl | rfl <;> decide
  have en : r (.GPR rn) v = r (.GPR rn) s := h.frame.gpr rn (by rcases hrn with rfl | rfl <;> decide)
  have hm : v.mem = s.mem := h.frame.mem_eq_of_pure
  have wide : ∀ {A : BitVec 64} {z : ArmState}, z.mem = s.mem → setWidth 64 (read_mem_bytes MemWidth.b8.bytes.toNat A z) = read_mem_bytes 8 A s := fun {A z} e =>
    (BitVec.setWidth_eq _).trans (read_mem_bytes_of_mem_eq e 8 _)
  have ms := mask_self rt hrt
  have done : ∀ {b' : CodeBuf} {j' : Nat} {w : ArmState}, HostRun base (applyArm64Fixups cb offs) (regBit rt.toNat) v b' j' w → r (.GPR rt) w = read_mem_bytes 8 (r (.GPR rn) s + BitVec.ofNat 64 d) s →
      ∃ w, HostRun base (applyArm64Fixups cb offs) keyMask s b' j' w ∧ r (.GPR rt) w = read_mem_bytes 8 (r (.GPR rn) s + BitVec.ofNat 64 d) s ∧ ∀ x, x ≠ rt → r (.GPR x) w = r (.GPR x) v :=
    fun R e => ⟨_, (key_stage h R ms hrt).1, e, (key_stage h R ms hrt).2⟩
  -- the load behind the address
  have last : ∀ {b1 : CodeBuf} {j1 : Nat} {w : ArmState}, HostRun base (applyArm64Fixups cb offs) (regBit rt.toNat) v b1 j1 w → r (.GPR rt) w = r (.GPR rn) s + BitVec.ofNat 64 d →
      CodeBufExtends (b1.emitArm64Word (encodeLoadWidth .b8 rt rt 0#12)) cb → ∃ w, HostRun base (applyArm64Fixups cb offs) (regBit rt.toNat) v (b1.emitArm64Word (encodeLoadWidth .b8 rt rt 0#12)) (j1 + 1) w ∧
        r (.GPR rt) w = read_mem_bytes 8 (r (.GPR rn) s + BitVec.ofNat 64 d) s := fun {b1 j1 w} R e x => by
    obtain ⟨w', R', e'⟩ := run_word (word_ldr .b8 0#12 h1 h1) R.here x
    have R2 := R.trans R'
    refine ⟨w', ⟨R2.run, R2.frame.weaken (by rcases hrt with rfl | rfl | rfl <;> decide) (by decide), R2.here⟩, e'.trans ?_⟩
    rw [wide (R.frame.mem_eq_of_pure.trans hm), e, show scaledOff MemWidth.b8 0#12 = 0#64 by decide, BitVec.add_zero]
  unfold emitFastWinLoadToBuf at ext ⊢; unfold measureFastWinAccessWords; dsimp only at ext ⊢
  simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at ext ⊢
  split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c0
    obtain ⟨w, R, e⟩ := run_word (word_ldr .b8 _ h1 h2) h.here ext
    exact done R (e.trans (by rw [wide hm, en, scaledOff_ofNat .b8 d c0.1 c0.2]))
  split at ext <;> rename_i cu <;> simp only [cu, ↓reduceIte]
  · obtain ⟨w, R, e⟩ := run_word (word_ldur .b8 _ h1 h2) h.here ext
    exact done R (e.trans (by rw [wide hm, en, Arm64CoreSpecs.imm9_ofNat d cu]))
  split at ext <;> rename_i c1 <;> simp only [c1, ↓reduceIte]
  · obtain ⟨w, R, e⟩ := run_word (.of_step fun _ => stepSpec_addImm64 _ _ rt rn (BitVec.ofNat 12 d) h1) h.here ((CodeBufExtends.emitArm64Word _ _).trans ext)
    obtain ⟨w', R', e'⟩ := last R (e.trans (by
      rw [en]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [zeroExtend_eq_setWidth, toNat_setWidth, toNat_ofNat]; omega)) ext
    exact done R' e'
  · have e2 := (CodeBufExtends.emitArm64Word _ _).trans ext
    obtain ⟨w, R, e⟩ := run_mov h1 (UInt64.ofNat d) h.here ((CodeBufExtends.emitArm64Word _ _).trans e2)
    obtain ⟨w1, R1, e1⟩ := run_word (.of_step fun _ => stepSpec_addReg64 _ _ rt rn rt h1 h2 h1) R.here e2
    have R2 := R.trans R1
    obtain ⟨w', R', e'⟩ := last (w := w1) ⟨R2.run, R2.frame.weaken (by rcases hrt with rfl | rfl | rfl <;> decide) (by decide), R2.here⟩
      (e1.trans (by rw [e, R.frame.gpr rn (regBit_disj_of_ne hne), en]; rfl)) ext
    have := done R' e'
    rwa [show j + (measureMovImm64Words (UInt64.ofNat d) + 2) = j + measureMovImm64Words (UInt64.ofNat d) + 1 + 1 by omega]

/-- A word of arithmetic on the scratch registers. -/
theorem key_alu {op : BitVec 32} {rt : BitVec 5} {f : ArmState → BitVec 64} (spec : WordSpec op rt f) (hrt : rt = 13#5 ∨ rt = 14#5 ∨ rt = 15#5) (h : HostRun base (applyArm64Fixups cb offs) keyMask s b j v)
    (ext : CodeBufExtends (b.emitArm64Word op) cb) : ∃ w, HostRun base (applyArm64Fixups cb offs) keyMask s (b.emitArm64Word op) (j + 1) w ∧ r (.GPR rt) w = f v ∧ ∀ x, x ≠ rt → r (.GPR x) w = r (.GPR x) v := by
  obtain ⟨w, R, e⟩ := run_word spec h.here ext
  exact ⟨w, (key_stage h R (mask_self rt hrt) hrt).1, e, (key_stage h R (mask_self rt hrt) hrt).2⟩

/-- **The words of the macro**, up to its branch. -/
theorem key_words {c1 c2 r0 r1 r2 r3 : UInt8} {a0 a1 tgt : UInt32} {near : Bool} (h : Here base (applyArm64Fixups cb offs) b i s) (small : cb.bytes.size < 2 ^ 32)
    (ext : CodeBufExtends (emitMacroToBuf b .pubkeyEqBranch c1 c2 r0 r1 r2 r3 a0 a1 tgt near) cb) {x y : Nat → BitVec 64}
    (hx : ∀ k, k < 4 → read_mem_bytes 8 (r (.GPR (winRegOf r0)) s + BitVec.ofNat 64 ((a0 &&& 0xFFFF).toNat + 8 * k)) s = x k)
    (hy : ∀ k, k < 4 → read_mem_bytes 8 (r (.GPR (winRegOf r1)) s + BitVec.ofNat 64 (((a0 >>> 16) &&& 0xFFFF).toNat + 8 * k)) s = y k) :
    ∃ b' j' v, HostRun base (applyArm64Fixups cb offs) keyMask s b' j' v ∧ (r (.GPR xTmp1) v = 0#64 ↔ ∀ k, k < 4 → x k = y k) ∧ CodeBufExtends (emitZeroBranch b' false (r2 != 0) xTmp1 tgt near) cb ∧
      j' + measureBcondWords near = i + measureMacroWords .pubkeyEqBranch c1 c2 r0 r1 r2 r3 a0 a1 near := by
  unfold emitMacroToBuf at ext
  unfold measureMacroWords
  dsimp only at ext ⊢
  generalize (a0 &&& 0xFFFF).toNat = dA at *
  generalize ((a0 >>> 16) &&& 0xFFFF).toNat = dB at *
  have wA := winRegOf_cases r0
  have wB := winRegOf_cases r1
  generalize winRegOf r0 = ra at *
  generalize winRegOf r1 = rb at *
  have t13 : (13#5 : BitVec 5) = 13#5 ∨ (13#5 : BitVec 5) = 14#5 ∨ (13#5 : BitVec 5) = 15#5 := by decide
  have t14 : (14#5 : BitVec 5) = 13#5 ∨ (14#5 : BitVec 5) = 14#5 ∨ (14#5 : BitVec 5) = 15#5 := by decide
  have t15 : (15#5 : BitVec 5) = 13#5 ∨ (15#5 : BitVec 5) = 14#5 ∨ (15#5 : BitVec 5) = 15#5 := by decide
  have back : ∀ {a c : CodeBuf} [g : Grew a c], CodeBufExtends c cb → CodeBufExtends a cb := fun {a c} g e => (g.ext (Nat.lt_of_le_of_lt e.bytesPrefix.1 small)).trans e
  -- the first two words of the first key
  obtain ⟨b1, hb1⟩ : ∃ b1, b1 = (if dA % 8 == 0 && dA ≤ 504 then b.emitArm64Word (encodeLdp64Signed xTmp1 xTmp2 ra (BitVec.ofInt 7 (Int.ofNat (dA / 8))))
    else emitFastWinLoadToBuf (emitFastWinLoadToBuf b ra .b8 xTmp1 dA) ra .b8 xTmp2 (dA + 8)) := ⟨_, rfl⟩
  have hm1 : b1.bytes.size = b.bytes.size + 4 * (if dA % 8 == 0 && dA ≤ 504 then 1 else measureFastWinAccessWords .b8 dA + measureFastWinAccessWords .b8 (dA + 8)) := by
    rw [hb1]; split <;> simp <;> omega
  have g1 : Grew b b1 := by rw [hb1]; split <;> infer_instance
  rw [← hb1] at ext
  have eZ : ∀ c : CodeBuf, (if (r2 != 0) = true then emitCbnzToTarget c xTmp1 tgt near else emitCbzToTarget c xTmp1 tgt near) = emitZeroBranch c false (r2 != 0) xTmp1 tgt near := fun c => by
    unfold emitZeroBranch; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [eZ] at ext
  have x1 : CodeBufExtends b1 cb := back ext
  obtain ⟨v1, h1, e13, e14⟩ : ∃ v1, HostRun base (applyArm64Fixups cb offs) keyMask s b1 (i + (if dA % 8 == 0 && dA ≤ 504 then 1 else measureFastWinAccessWords .b8 dA + measureFastWinAccessWords .b8 (dA + 8))) v1 ∧
      r (.GPR 13#5) v1 = x 0 ∧ r (.GPR 14#5) v1 = x 1 := by
    have r0' : HostRun base (applyArm64Fixups cb offs) keyMask s b i s := ⟨⟨0, .zero s⟩, (Arm64Frame.refl _ s h.err).weaken (by decide) (by decide), h⟩
    rw [hb1] at x1 ⊢
    cases hc : (dA % 8 == 0 && decide (dA ≤ 504)) with
    | true =>
      simp only [hc, ↓reduceIte] at x1 ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨v1, R, p1, p2, o, m⟩ := ldp_host (offs := offs) hc.2 hc.1 (show (13#5 : BitVec 5) ≠ 14#5 by decide) (by decide) (by decide) (by rcases wA with e | e <;> rw [e] <;> decide) h x1
      refine ⟨v1, ⟨⟨1, R.run⟩, ⟨R.err, R.prog, o _ (by decide) (by decide), fun z hz => o z ?_ ?_, fun hf => absurd hf (by decide), fun a _ => congrFun m a⟩,
        ⟨R.err, h.wf.emitArm64Word _, by rw [emitArm64Word_size, h.pos]; omega, R.at'⟩⟩, p1.trans (hx 0 (by decide)), p2.trans (hx 1 (by decide))⟩
      · rintro rfl; exact absurd hz (by decide)
      · rintro rfl; exact absurd hz (by decide)
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at x1 ⊢
      obtain ⟨w1, R1, p1, -⟩ := key_fetch (d := dA) t13 wA r0' (back x1)
      obtain ⟨w2, R2, p2, o2⟩ := key_fetch t14 wA R1 x1
      exact ⟨w2, by rw [← Nat.add_assoc]; exact R2, (o2 _ (by decide)).trans (p1.trans (hx 0 (by decide))), p2.trans (hx 1 (by decide))⟩
  generalize (if (dA % 8 == 0 && decide (dA ≤ 504)) = true then 1 else measureFastWinAccessWords .b8 dA + measureFastWinAccessWords .b8 (dA + 8)) = m1 at *
  have eor : ∀ {rd : BitVec 5} (hrd : rd ≠ 31#5), WordSpec (encodeEorReg64 rd rd 15#5) rd (fun s => r (.GPR rd) s ^^^ r (.GPR 15#5) s) := fun hrd => .of_step fun _ => stepSpec_eorReg64 _ _ _ _ _ hrd hrd (by decide)
  have orr : WordSpec (encodeOrrReg64 13#5 13#5 14#5) 13#5 (fun s => r (.GPR 13#5) s ||| r (.GPR 14#5) s) := .of_step fun _ => stepSpec_orrReg64 _ _ _ _ _ (by decide) (by decide) (by decide)
  obtain ⟨v2, h2, p2, o2⟩ := key_fetch t15 wB h1 (d := dB) (back ext)
  obtain ⟨v3, h3, p3, o3⟩ := key_alu (eor (rd := 13#5) (by decide)) t13 h2 (back ext)
  obtain ⟨v4, h4, p4, o4⟩ := key_fetch t15 wB h3 (d := dB + 8) (back ext)
  obtain ⟨v5, h5, p5, o5⟩ := key_alu (eor (rd := 14#5) (by decide)) t14 h4 (back ext)
  obtain ⟨v6, h6, p6, o6⟩ := key_alu orr t13 h5 (back ext)
  obtain ⟨v7, h7, p7, o7⟩ := key_fetch t14 wA h6 (d := dA + 16) (back ext)
  obtain ⟨v8, h8, p8, o8⟩ := key_fetch t15 wB h7 (d := dB + 16) (back ext)
  obtain ⟨v9, h9, p9, o9⟩ := key_alu (eor (rd := 14#5) (by decide)) t14 h8 (back ext)
  obtain ⟨v10, h10, p10, o10⟩ := key_alu orr t13 h9 (back ext)
  obtain ⟨v11, h11, p11, o11⟩ := key_fetch t14 wA h10 (d := dA + 24) (back ext)
  obtain ⟨v12, h12, p12, o12⟩ := key_fetch t15 wB h11 (d := dB + 24) (back ext)
  obtain ⟨v13, h13, p13, o13⟩ := key_alu (eor (rd := 14#5) (by decide)) t14 h12 (back ext)
  obtain ⟨v14, h14, p14, o14⟩ := key_alu orr t13 h13 (back ext)
  have y0 := p2.trans (hy 0 (by decide))
  have y1 := p4.trans (hy 1 (by decide))
  have y2 := p8.trans (hy 2 (by decide))
  have y3 := p12.trans (hy 3 (by decide))
  have x2 := p7.trans (hx 2 (by decide))
  have x3 := p11.trans (hx 3 (by decide))
  refine ⟨_, _, v14, h14, ?_, ext, by omega⟩
  have e : r (.GPR 13#5) v14 = (x 0 ^^^ y 0) ||| (x 1 ^^^ y 1) ||| (x 2 ^^^ y 2) ||| (x 3 ^^^ y 3) := by
    rw [p14, p13, o13 _ (by decide), o12 _ (by decide), o11 _ (by decide), p10, o12 14#5 (by decide), x3, y3, o9 _ (by decide), o8 _ (by decide), o7 _ (by decide), p6, p9, o8 14#5 (by decide), x2, y2,
      p5, o5 _ (by decide), o4 _ (by decide), p3, o4 14#5 (by decide), o3 14#5 (by decide), o2 _ (by decide), o2 14#5 (by decide), e13, e14, y0, y1]
  rw [show r (.GPR xTmp1) v14 = _ from e, BitVecBridges.pubkey_eq_iff_xor_or_zero]
  constructor
  · rintro ⟨a, b, c, d⟩ k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> assumption
  · intro h; exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩

#trjitt_verify_axioms key_words

end

end Trjitt.Backend.Arm64ProgramSim
