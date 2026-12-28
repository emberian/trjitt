-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64MemCallExec
import Trjitt.Backend.X64MemCallVals
import Trjitt.Backend.Arm64CallDivDriver
import Trjitt.Backend.Arm64BranchLinks
import Trjitt.Backend.Arm64PrologueSim

/-!
# Slot-level simulation for ARM64 memory-wrapper direct calls (`Trjitt.Backend.Arm64MemCallSim`)

Links the 4-piece specialized `.callImm` call site (`depthGuard`, `STP x30, xzr, [SP, #-16]!`,
`BL stubId`, `LDP x30, xzr, [SP], #16`), the shared memory-wrapper body (`Arm64MemCallExec`),
and the 7-word refusal tail (`emitMemCallRefuseTail`) into `memCall_slot_linked`:

1. When the guest exceeds `maxCallDepth`, the per-site depth guard takes `callDepthExceeded` at
   `depthStub` with the caller's exact `pc`.
2. When the shared routine refuses, `emitMemCallRefuseTail` finishes the standard 64-byte `Pushed`
   frame below `[SP] = caller_x30`, advances `xCallDepth` and `(r10, xFrameTop)` by `4096`, and
   jumps directly to `calleeBlk`, establishing `Boundary` and `MemInv` for `called ir st tgt.toNat`.
3. When the shared routine answers (`copied`, `filled`, or `compared`), the call site's trailing
   `LDP x30, xzr, [SP], #16` restores the caller's stack pointer and link register, and
   `wrapper_copy_goes` / `wrapper_set_goes` / `wrapper_cmp_goes` match the entire wrapper invocation
   as one `Took` step followed by a `GPath` to `st.vm.pc + 1`, preserving `HostSide.of`,
   `ExtMemLayoutEq`, `Boundary`, and `MemInv`.
-/

namespace Trjitt.Backend.Arm64MemCallSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64Call
open Trjitt.Backend.Arm64MemCall
open Trjitt.Backend.Arm64MemCallExec (MemCallExecOut memCallBody_exec)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide flatPtrOff flatLenOff)
open Trjitt.Backend.X64BlockRun (Took GPath)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xCallDepth xFrameTop sbpfGpr)
open Trjitt.SvmSyscalls

/-! ## 1. Recognition Soundness & Call-Site Lowering -/

/-- What the recognizer of the multiply has checked. -/
theorem multi3KeyAt_sound {ir : PackedIrProg} {blockStart pc : Nat} {tgt : UInt32} {k : StubKey} (h : multi3KeyAt ir blockStart pc tgt = some k) :
    ∃ q off, k = .multi3 tgt q off ∧ off ≤ 510 ∧ X64FundedMulti3.packedCert ir tgt.toNat q = true ∧ multi3Cfg ir.version ir.cfg = true ∧
      (decide (tgt.toNat ≥ ir.numSlots) || ir.getSlot tgt.toNat == .empty) = false ∧ frameEntry (ir.getSlot tgt.toNat) = true := by
  unfold multi3KeyAt at h
  split at h
  case isFalse => cases h
  rename_i hc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  split at h
  · cases h
  rename_i q _
  split at h
  case isFalse => cases h
  rename_i cert
  split at h
  · cases h
    exact ⟨q, 0, rfl, by decide, cert, hc.1.1, hc.1.2, hc.2⟩
  split at h
  · rename_i o _
    obtain ⟨off, ho, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold frameWord at ho
    dsimp only at ho
    split at ho
    · rename_i hb
      cases ho
      exact ⟨q, _, rfl, hb.2.2, cert, hc.1.1, hc.1.2, hc.2⟩
    · cases ho
  · cases h

theorem multi3KeyAt_ne_mem (ir : PackedIrProg) (blockStart pc : Nat) (tgt : UInt32) (k : X64MemCall.Key) : multi3KeyAt ir blockStart pc tgt ≠ some (.mem k) := by
  intro h
  obtain ⟨_, _, e, -⟩ := multi3KeyAt_sound h
  cases e

/-- Every static guarantee extracted from `callKeyAt ir blockStart pc tgt = some (.mem k)`. -/
theorem callKeyAt_sound {ir : PackedIrProg} {blockStart pc : Nat} {tgt : UInt32}
    {k : X64MemCall.Key} (h : callKeyAt ir blockStart pc tgt = some (.mem k)) :
    k.callee = tgt ∧ X64MemCall.shapeAt ir tgt.toNat = some k.kind ∧
      ir.version.manualStackFrameBump = false ∧ ir.cfg.enableStackFrameGaps = false ∧
      ir.cfg.stackFrameSize = 4096 ∧ 1 ≤ ir.cfg.maxCallDepth ∧ ir.cfg.maxCallDepth ≤ 128 := by
  unfold callKeyAt at h
  cases hca : X64MemCall.callAt ir blockStart pc with
  | none => rw [hca] at h; exact absurd h (multi3KeyAt_ne_mem _ _ _ _ _)
  | some k' =>
    rw [hca] at h
    dsimp only at h
    by_cases hcal : k'.callee = tgt
    · have hb : (k'.callee == tgt) = true := beq_iff_eq.mpr hcal
      rw [ite_eq_left hb] at h
      injection h with hk
      injection hk with hk
      subst hk
      unfold X64MemCall.callAt at hca
      cases hka : X64MemCall.kindAt ir pc with
      | none => rw [hka] at hca; cases hca
      | some p =>
        rcases p with ⟨kd, t⟩
        rw [hka] at hca
        dsimp only at hca
        unfold X64MemCall.kindAt at hka
        cases hop : ir.getSlot pc <;> rw [hop] at hka
        all_goals try cases hka
        rename_i tgt'
        dsimp only at hka
        split at hka
        · cases hka
        · rename_i hcond
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, _root_.not_or,
            Bool.not_eq_true] at hcond
          obtain ⟨⟨⟨⟨hbum, hgap⟩, hfs⟩, hmd1⟩, hmd2⟩ := hcond
          cases hsh : X64MemCall.shapeAt ir tgt'.toNat with
          | none => rw [hsh] at hka; cases hka
          | some kd' =>
            rw [hsh] at hka
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hka
            obtain ⟨rfl, rfl⟩ := hka
            have hkt : k'.kind = kd' ∧ k'.callee = tgt' := by
              cases hv3 : (X64MemCall.valuesAt ir blockStart pc)[3]! with
              | none => rw [hv3] at hca; cases hca; exact ⟨rfl, rfl⟩
              | frame _ => rw [hv3] at hca; cases hca; exact ⟨rfl, rfl⟩
              | const n =>
                rw [hv3] at hca
                dsimp only at hca
                split at hca
                · cases hca; exact ⟨rfl, rfl⟩
                · cases kd' <;> cases hv2 : (X64MemCall.valuesAt ir blockStart pc)[2]!
                  all_goals (try rw [hv2] at hca; dsimp only at hca)
                  all_goals first
                    | (cases hca; exact ⟨rfl, rfl⟩)
                    | (split at hca <;> (cases hca; exact ⟨rfl, rfl⟩))
            obtain ⟨rfl, rfl⟩ := hkt
            rw [hcal] at hsh
            exact ⟨hcal, hsh, hbum, hgap, by omega, by omega, by omega⟩
    · have hb : (k'.callee == tgt) = false := beq_false_of_ne hcal
      rw [ite_eq_right (by rw [hb]; decide)] at h
      cases h

/-- Every static guarantee of a multiply key. -/
theorem callKeyAt_multi3 {ir : PackedIrProg} {blockStart pc : Nat} {tgt f : UInt32} {q : X64FundedMulti3.Shape} {off : Nat}
    (h : callKeyAt ir blockStart pc tgt = some (.multi3 f q off)) :
    f = tgt ∧ off ≤ 510 ∧ X64FundedMulti3.packedCert ir tgt.toNat q = true ∧ multi3Cfg ir.version ir.cfg = true ∧
      (decide (tgt.toNat ≥ ir.numSlots) || ir.getSlot tgt.toNat == .empty) = false ∧ frameEntry (ir.getSlot tgt.toNat) = true := by
  unfold callKeyAt at h
  split at h
  · split at h <;> cases h
  · obtain ⟨_, _, e, h1, h2, h3, h4⟩ := multi3KeyAt_sound h
    cases e
    exact ⟨rfl, h1, h2, h3, h4⟩

/-- Any recognized memory wrapper target is in bounds and non-empty. -/
theorem shapeAt_valid {ir : PackedIrProg} {t : Nat} {kd : X64MemCall.Kind}
    (hsh : X64MemCall.shapeAt ir t = some kd) :
    (decide (t ≥ ir.numSlots) || ir.getSlot t == .empty) = false := by
  unfold X64MemCall.shapeAt at hsh
  dsimp only at hsh
  split at hsh
  · rename_i hc
    have h0 := hc.2.1; rw [Nat.add_zero] at h0; rw [h0]
    simp only [show ¬(t ≥ ir.numSlots) by have := hc.1; omega, decide_false, Bool.false_or]; decide
  · split at hsh
    · rename_i hc
      have h0 := hc.2.1; rw [Nat.add_zero] at h0; rw [h0]
      simp only [show ¬(t ≥ ir.numSlots) by have := hc.1; omega, decide_false, Bool.false_or]; decide
    · split at hsh
      · rename_i hc
        have h0 := hc.2.1; rw [Nat.add_zero] at h0; rw [h0]
        simp only [show ¬(t ≥ ir.numSlots) by have := hc.1; omega, decide_false, Bool.false_or]; decide
      · split at hsh
        · rename_i hc
          rcases hc.2.1 with h0 | h0 <;>
            (rw [Nat.add_zero] at h0; rw [h0];
             simp only [show ¬(t ≥ ir.numSlots) by have := hc.1; omega, decide_false, Bool.false_or]; decide)
        · cases hsh

/-- `emitCallDepthCheckToBuf` and `measureCallDepthCheckWords` agree definitionally with
    `Arm64Call.depthGuard` and `Arm64Call.depthWords`. -/
theorem emitCallDepthCheckToBuf_eq (b : CodeBuf) (cfg : AgaveConfig) (stub : UInt32) :
    emitCallDepthCheckToBuf b cfg stub = Arm64Call.depthGuard b cfg stub ∧
      measureCallDepthCheckWords cfg = Arm64Call.depthWords cfg :=
  ⟨rfl, rfl⟩

/-- The explicit 4-piece call-site buffer for a specialized memory-wrapper `.callImm` slot:
    per-site call-depth check, `STP x30, xzr, [SP, #-16]!`, `BL stubId`, `LDP x30, xzr, [SP], #16`. -/
abbrev memCallSiteBuf (b : CodeBuf) (cfg : AgaveConfig) (depthStub stubId : UInt32) : CodeBuf :=
  (emitBlToTarget
    ((emitCallDepthCheckToBuf b cfg depthStub).emitArm64Word
      (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2))))
    stubId).emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)

/-- Relocated branch links for the call-depth guard and the `BL stubId` at a specialized call site. -/
theorem memCall_links {b cb : CodeBuf} {offs : Array UInt32} {cfg : AgaveConfig}
    {i : Nat} {depthStub stubId : UInt32}
    (R : relocOk cb offs = true) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (memCallSiteBuf b cfg depthStub stubId) cb) :
    Link cb offs depthStub i (depthWords cfg) (wordOf offs depthStub) 18 ∧
      Link cb offs stubId (i + depthWords cfg + 1) 1 (wordOf offs stubId) 25 := by
  have eBl : CodeBufExtends
      (emitBlToTarget
        ((emitCallDepthCheckToBuf b cfg depthStub).emitArm64Word
          (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2))))
        stubId) cb :=
    (CodeBufExtends.emitArm64Word _ _).trans ext
  have hszPush : ((emitCallDepthCheckToBuf b cfg depthStub).emitArm64Word
      (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))).bytes.size =
      4 * (i + depthWords cfg + 1) := by
    rw [emitArm64Word_size, emitCallDepthCheckToBuf_size, (emitCallDepthCheckToBuf_eq b cfg depthStub).2, hsz]
    omega
  have ePush : CodeBufExtends
      ((emitCallDepthCheckToBuf b cfg depthStub).emitArm64Word
        (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))) cb :=
    (fixup_ext (op := encodeBl 0#26) (tgt := stubId) (kind := fixupBl26) R eBl
      (by rw [emitBlToTarget_size]; omega)).trans eBl
  have eDepth : CodeBufExtends (depthGuard b cfg depthStub) cb :=
    (CodeBufExtends.emitArm64Word _ _).trans ePush
  have hd : depthWords cfg ≤ slack := by
    have := Arm64Relocation.mov_le (UInt64.ofNat (maxDepth cfg))
    unfold depthWords slack
    split <;> omega
  refine ⟨?_, relocOk_link (q := i + depthWords cfg + 1) (op := encodeBl 0#26) (kind := fixupBl26)
    R eBl rfl hszPush (Nat.le_refl _) (by omega) (by decide)⟩
  unfold depthGuard at eDepth
  refine relocOk_link (q := i + depthWords cfg - 1) (op := encodeBcond Cond.cs 0#19)
    (kind := fixupBcond19) R eDepth rfl ?_ ?_ ?_ hd
  · unfold depthWords
    split <;> simp only [emitArm64Word_size, emitMovImm64ToBuf_size, hsz] <;> omega
  · unfold depthWords; omega
  · have : 0 < depthWords cfg := by unfold depthWords; omega
    omega

/-! ## 2. Refusal Tail & Callee-Entry Invariant -/

/-- The 7-word refusal tail at `lOut` finishes the standard 64-byte `Pushed` frame below
    `[SP] = caller_x30`, increments `xCallDepth` by `1` and `(r10, xFrameTop)` by `4096`, and
    branches to `calleeBlk`. -/
theorem refuseTail_host {base : BitVec 64} {bBody cb : CodeBuf} {offs : Array UInt32}
    {jOut : Nat} {calleeBlk : UInt32} {s t : ArmState}
    (R : relocOk cb offs = true)
    (hw : CodeBufFixupsWf bBody)
    (hpos : bBody.bytes.size = 4 * jOut)
    (ext : CodeBufExtends (emitMemCallRefuseTail bBody calleeBlk) cb)
    (herr : r .ERR t = .None)
    (hat : AtWord base (applyArm64Fixups cb offs) jOut t)
    (hspS : CheckSPAlignment s)
    (room : 64 ≤ (r (.GPR 31#5) s).toNat)
    (hspT : r (.GPR 31#5) t = r (.GPR 31#5) s - 16#64)
    (hmemT : t.mem = Memory.write_bytes 16 (r (.GPR 31#5) s - 16#64)
      ((0#64 ++ r (.GPR 30#5) s).cast (by decide)) s.mem)
    (hregT : ∀ rn, rn ∉ ([13#5, 14#5, 15#5, 16#5, 17#5, 30#5, 31#5] : List (BitVec 5)) →
      r (.GPR rn) t = r (.GPR rn) s) :
    ∃ k u, StepN arm64HostMachine k t u ∧
      r .ERR u = .None ∧
      AtWord base (applyArm64Fixups cb offs) (wordOf offs calleeBlk) u ∧
      Pushed s u ∧
      r (.GPR 31#5) u = r (.GPR 31#5) s - 64#64 ∧
      r (.GPR xCallDepth) u = r (.GPR xCallDepth) s + 1#64 ∧
      r (.GPR (sbpfGpr 10)) u = r (.GPR (sbpfGpr 10)) s + BitVec.ofNat 64 4096 ∧
      r (.GPR xFrameTop) u = r (.GPR xFrameTop) s + BitVec.ofNat 64 4096 ∧
      r (.GPR 30#5) u = r (.GPR 30#5) t ∧
      ∀ rn, rn ∉ ([13#5, 14#5, 15#5, 16#5, 17#5, 30#5, 31#5, xCallDepth, sbpfGpr 10, xFrameTop] : List (BitVec 5)) →
        r (.GPR rn) u = r (.GPR rn) s := by
  unfold emitMemCallRefuseTail at ext
  dsimp only at ext
  have e6 := (fixup_ext (op := encodeB 0#26) (tgt := calleeBlk) (kind := fixupB26) R ext
    (by rw [emitBToTarget_size]; omega)).trans ext
  have e5 := (CodeBufExtends.emitArm64Word _ _).trans e6
  have e4 := (CodeBufExtends.emitArm64Word _ _).trans e5
  have e3 := (CodeBufExtends.emitArm64Word _ _).trans e4
  have e2 := (CodeBufExtends.emitArm64Word _ _).trans e3
  have e1 := (CodeBufExtends.emitArm64Word _ _).trans e2
  have hlt := (r (.GPR 31#5) s).isLt
  generalize hS : r (.GPR 31#5) s - 64#64 = S
  have nS : S.toNat = (r (.GPR 31#5) s).toNat - 64 := by
    rw [← hS, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hS48 : r (.GPR 31#5) s - 16#64 = S + 48#64 := by
    rw [← hS, show (64#64 : BitVec 64) = 16#64 + 48#64 by decide, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have hT_sub : r (.GPR 31#5) t + (BitVec.signExtend 64 (BitVec.ofInt 7 (-6)) <<< 3) = S := by
    rw [hspT, ← hS, show (BitVec.signExtend 64 (BitVec.ofInt 7 (-6)) <<< 3 : BitVec 64) = -48#64 by decide,
      ← BitVec.sub_eq_add_neg, BitVec.sub_sub, show (16#64 + 48#64 : BitVec 64) = 64#64 by decide]
  have hsp_t : CheckSPAlignment t := aligned_sub s hspS t (-1) (by
    rw [hspT, show BitVec.ofInt 64 (16 * (-1)) = -16#64 by decide, ← BitVec.sub_eq_add_neg])
  have h0 : Here base (applyArm64Fixups cb offs) bBody jOut t := ⟨herr, hw, hpos, hat⟩
  obtain ⟨t1, st1, p1, er1, pr1, sp1, o1, m1⟩ :=
    stpPre (BitVec.ofInt 7 (-6)) (by decide) (by decide) hsp_t h0.at'.2 h0.err
      (fetch_emitted_word h0.wf h0.pos e1 h0.at'.1) (sp' := S) hT_sub
  have h1 := Arm64Call.next h0 (encodeStp64Pre (gprOf 6) (gprOf 7) 31#5 (BitVec.ofInt 7 (-6))) er1 pr1 p1
  have al1 : CheckSPAlignment t1 := aligned_sub s hspS t1 (-4) (by
    rw [sp1, ← hS, show BitVec.ofInt 64 (16 * (-4)) = -64#64 by decide, ← BitVec.sub_eq_add_neg])
  obtain ⟨t2, w2⟩ := stpsp 2#7 (by decide) (by decide) al1 h1.at'.2 er1
    (fetch_emitted_word h1.wf h1.pos e2 h1.at'.1)
  have h2 := Arm64Call.next h1 (encodeStp64Signed (gprOf 8) (gprOf 9) 31#5 2#7) w2.err w2.program w2.pc
  obtain ⟨t3, w3⟩ := stpsp 4#7 (by decide) (by decide)
    (CheckSPAlignment_of_r_sp_eq (w2.gpr _) al1) h2.at'.2 w2.err
    (fetch_emitted_word h2.wf h2.pos e3 h2.at'.1)
  have h3 := Arm64Call.next h2 (encodeStp64Signed (gprOf 10) xFrameTop 31#5 4#7) w3.err w3.program w3.pc
  obtain ⟨t4, h4, v4⟩ :=
    run_word (.of_step fun a => stepSpec_addImm64 _ a xCallDepth xCallDepth 1#12 (by decide)) h3 e4
  obtain ⟨t5, h5, v5⟩ := run_word (Arm64Call.word_addShift (rd := sbpfGpr 10) (by decide) 1#12) h4.here e5
  obtain ⟨t6, h6, v6⟩ := run_word (Arm64Call.word_addShift (rd := xFrameTop) (by decide) 1#12) h5.here e6
  have Lcallee : Link cb offs calleeBlk (jOut + 1 + 1 + 1 + 1 + 1 + 1) 1 (wordOf offs calleeBlk) 25 := relocOk_link (q := jOut + 1 + 1 + 1 + 1 + 1 + 1) (op := encodeB 0#26)
    (kind := fixupB26) R ext rfl h6.here.pos (Nat.le_refl _) (by omega) (by decide)
  obtain ⟨k7, t7, r7, f7, a7⟩ := Arm64Walk.run_b h6.here ext Lcallee
  obtain ⟨k4, r4⟩ := h4.run
  obtain ⟨k5, r5⟩ := h5.run
  obtain ⟨k6, r6⟩ := h6.run
  have o3 : ∀ rn, rn ≠ 31#5 → r (.GPR rn) t3 = r (.GPR rn) t := fun rn hn =>
    (w3.gpr rn).trans ((w2.gpr rn).trans (o1 rn hn))
  have h4096 : (BitVec.zeroExtend 64 1#12 <<< 12 : BitVec 64) = BitVec.ofNat 64 4096 := by decide
  have mem7 : t7.mem =
      Memory.write_bytes 16 (S + 32#64) ((r (.GPR xFrameTop) s ++ r (.GPR (sbpfGpr 10)) s).cast (by decide))
      (Memory.write_bytes 16 (S + 16#64) ((r (.GPR (sbpfGpr 9)) s ++ r (.GPR (sbpfGpr 8)) s).cast (by decide))
      (Memory.write_bytes 16 S ((r (.GPR (sbpfGpr 7)) s ++ r (.GPR (sbpfGpr 6)) s).cast (by decide))
      (Memory.write_bytes 16 (S + 48#64) ((0#64 ++ r (.GPR 30#5) s).cast (by decide)) s.mem))) := by
    rw [f7.mem_eq_of_pure, h6.frame.mem_eq_of_pure, h5.frame.mem_eq_of_pure, h4.frame.mem_eq_of_pure,
      w3.mem, Memory.write_mem_bytes_eq_mem_write_bytes,
      w2.mem, Memory.write_mem_bytes_eq_mem_write_bytes,
      m1, Memory.write_mem_bytes_eq_mem_write_bytes,
      hmemT, hS48, w2.gpr, w2.gpr, w2.gpr, sp1,
      o1 _ (by decide), o1 _ (by decide), o1 _ (by decide), o1 _ (by decide),
      hregT _ (by decide), hregT _ (by decide), hregT _ (by decide), hregT _ (by decide),
      hregT _ (by decide), hregT _ (by decide)]
    rfl
  have a16 : (S + 16#64).toNat = S.toNat + 16 := add_nat (i := 16) (by omega)
  have a32 : (S + 32#64).toNat = S.toNat + 32 := add_nat (i := 32) (by omega)
  have a48 : (S + 48#64).toNat = S.toNat + 48 := add_nat (i := 48) (by omega)
  have a8 : (S + 8#64).toNat = S.toNat + 8 := add_nat (i := 8) (by omega)
  have a24 : S + 24#64 = S + 16#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
  have a40 : S + 40#64 = S + 32#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
  have n24 : (S + 16#64 + 8#64).toNat = S.toNat + 24 := by rw [← a24]; exact add_nat (i := 24) (by omega)
  have n40 : (S + 32#64 + 8#64).toNat = S.toNat + 40 := by rw [← a40]; exact add_nat (i := 40) (by omega)
  have out : ∀ (x : BitVec 64) (n : Nat) (v : BitVec (16 * 8)) (M : Memory), n ≤ 48 →
      x.toNat < S.toNat ∨ S.toNat + 64 ≤ x.toNat →
      Memory.write_bytes 16 (S + BitVec.ofNat 64 n) v M x = M x := by
    intro x n v M hn hx
    have e : (S + BitVec.ofNat 64 n).toNat = S.toNat + n := add_nat (by omega)
    rw [Memory.write_bytes_eq (by omega)]
    by_cases hc : x < S + BitVec.ofNat 64 n
    · simp only [hc, ↓reduceIte]
    · have : x.toNat ≥ (S + BitVec.ofNat 64 n).toNat + 16 := by rw [BitVec.lt_def] at hc; omega
      simp only [hc, ge_iff_le, this, ↓reduceIte]
  have pr := fun {M : Memory} {hi lo : BitVec 64} =>
    read_pair (M := M) (a := S) (hi := hi) (lo := lo) (by omega)
  have pr16 := fun {M : Memory} {hi lo : BitVec 64} =>
    read_pair (M := M) (a := S + 16#64) (hi := hi) (lo := lo) (by omega)
  have pr32 := fun {M : Memory} {hi lo : BitVec 64} =>
    read_pair (M := M) (a := S + 32#64) (hi := hi) (lo := lo) (by omega)
  have pr48 := fun {M : Memory} {hi lo : BitVec 64} =>
    read_pair (M := M) (a := S + 48#64) (hi := hi) (lo := lo) (by omega)
  have all7 : ∀ rn, r (.GPR rn) t7 = r (.GPR rn) t6 := fun rn => f7.gpr rn (by simp)
  refine ⟨_, t7, ((((StepN.succ st1 (.succ w2.step (.succ w3.step r4))).trans r5).trans r6).trans r7),
    f7.err, a7, ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, fun rn hrn => ?_⟩
  · have hx' : x.toNat < S.toNat ∨ S.toNat + 64 ≤ x.toNat := by omega
    rw [mem7]
    refine (out x 32 _ _ (by omega) hx').trans ((out x 16 _ _ (by omega) hx').trans ?_)
    have h0' := out x 0 ((r (.GPR (sbpfGpr 7)) s ++ r (.GPR (sbpfGpr 6)) s).cast (by decide))
      (Memory.write_bytes 16 (S + 48#64) ((0#64 ++ r (.GPR 30#5) s).cast (by decide)) s.mem) (by omega) hx'
    rw [show S + BitVec.ofNat 64 0 = S by simp] at h0'
    exact h0'.trans (out x 48 _ _ (by omega) hx')
  · rw [hS, read_state, mem7, read_apart (by omega) (by omega) (by omega),
      read_apart (by omega) (by omega) (by omega)]
    exact pr.1
  · rw [hS, read_state, mem7, read_apart (by omega) (by omega) (by omega),
      read_apart (by omega) (by omega) (by omega)]
    exact pr.2
  · rw [hS, read_state, mem7, read_apart (by omega) (by omega) (by omega)]
    exact pr16.1
  · rw [hS, a24, read_state, mem7, read_apart (by omega) (by omega) (by omega)]
    exact pr16.2
  · rw [hS, read_state, mem7]; exact pr32.1
  · rw [hS, a40, read_state, mem7]; exact pr32.2
  · rw [hS, read_state, mem7, read_apart (by omega) (by omega) (by omega),
      read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega)]
    exact pr48.1
  · rw [all7, h6.frame.sp, h5.frame.sp, h4.frame.sp, w3.gpr, w2.gpr, sp1]
  · rw [all7, h6.frame.gpr _ (by decide), h5.frame.gpr _ (by decide), v4, o3 _ (by decide),
      hregT _ (by decide)]
    rfl
  · rw [all7, h6.frame.gpr _ (by decide), v5, h4.frame.gpr _ (by decide), o3 _ (by decide),
      hregT _ (by decide), h4096]
  · rw [all7, v6, h5.frame.gpr _ (by decide), h4.frame.gpr _ (by decide), o3 _ (by decide),
      hregT _ (by decide), h4096]
  · rw [all7, h6.frame.gpr _ (by decide), h5.frame.gpr _ (by decide), h4.frame.gpr _ (by decide),
      o3 _ (by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hrn
    obtain ⟨n13, n14, n15, n16, n17, n30, n31, ndep, nr10, ntop⟩ := hrn
    rw [all7, h6.frame.gpr rn (spares_regBit (Ne.symm ntop)),
      h5.frame.gpr rn (spares_regBit (Ne.symm nr10)),
      h4.frame.gpr rn (spares_regBit (Ne.symm ndep)),
      o3 rn n31]
    exact hregT rn (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]
      exact ⟨n13, n14, n15, n16, n17, n30, n31⟩)

/-- `Boundary` and `MemInv` at the callee's entry after the refusal tail completes. -/
private theorem refuse_called_inv {ir : PackedIrProg} {arena : NativeArena} {env : HostEnv}
    {fixed : Bool} {fb : BitVec 64} {ret : Stk} {st : PackedIrState} {s u : ArmState} {tgt : Nat}
    (I : MemInv ir.version arena env fixed true fb ret st s)
    (hbum : ir.version.manualStackFrameBump = false)
    (hgap : ir.cfg.enableStackFrameGaps = false)
    (hfs : ir.cfg.stackFrameSize = 4096)
    (hrel : Boundary s st 1) (hsize : 11 ≤ st.vm.regs.size)
    (ho : ret.out st.vm.frames.size = false)
    (room : env.stack.base.toNat + 192 + ret.off (st.vm.frames.size + 1) ≤ fb.toNat)
    (herr : r .ERR u = .None) (hP : Pushed s u)
    (hsp : r (.GPR 31#5) u = r (.GPR 31#5) s - 64#64)
    (hdep : r (.GPR xCallDepth) u = r (.GPR xCallDepth) s + 1#64)
    (hr10 : r (.GPR (sbpfGpr 10)) u = r (.GPR (sbpfGpr 10)) s + BitVec.ofNat 64 4096)
    (htop : r (.GPR xFrameTop) u = r (.GPR xFrameTop) s + BitVec.ofNat 64 4096)
    (hlink : r (.GPR 30#5) u = ret.site (st.vm.pc + 1))
    (hother : ∀ rn, rn ∉ ([13#5, 14#5, 15#5, 16#5, 17#5, 30#5, 31#5, xCallDepth, sbpfGpr 10, xFrameTop] : List (BitVec 5)) →
      r (.GPR rn) u = r (.GPR rn) s) :
    Boundary u (called ir st tgt false) 0 ∧
      MemInv ir.version arena env fixed true fb ret (called ir st tgt false) u := by
  have hbump : callStackBumpBytes ir.version ir.cfg = 4096 := by
    unfold callStackBumpBytes; simp [hbum, hgap, hfs]
  have r10' : r (.GPR (sbpfGpr 10)) u = (st.vm.getReg 10 + callFrameBump ir.version ir.cfg).toBitVec := by
    have h0 : r (.GPR (sbpfGpr 10)) s = (st.vm.getReg 10).toBitVec := hrel.2.2 10
    rw [hr10, h0, UInt64.toBitVec_add, bump_bv, hbump]
  have get10 : (called ir st tgt false).vm.getReg 10 = st.vm.getReg 10 + callFrameBump ir.version ir.cfg :=
    vmState_getReg_setReg_self _ 10 _ (by show 10 < st.vm.regs.size; omega)
  refine ⟨⟨herr, ?_, fun j => ?_⟩, ?_⟩
  · rw [hother xCu (by decide), hrel.2.1]
    exact cu_refund_step st.vm.cu 0
  · by_cases h10 : j = 10
    · subst h10
      exact r10'.trans (congrArg _ get10.symm)
    · have ne : ∀ k : Fin 11, k ≠ 10 →
          sbpfGpr k.val ∉ ([13#5, 14#5, 15#5, 16#5, 17#5, 30#5, 31#5, xCallDepth, sbpfGpr 10, xFrameTop] : List (BitVec 5)) ∧
          k.val.toUInt8 ≠ (10 : UInt8) := by decide
      obtain ⟨a1, a2⟩ := ne j h10
      rw [hother _ a1, hrel.2.2 j]
      exact congrArg _ (vmState_getReg_setReg_ne _ 10 _ _ a2).symm
  · have hsp0 := I.stackRoom
    have e1 : ret.span st.vm.frames.size = 64 := by unfold Stk.span; rw [ho]; rfl
    refine memInv_push I (cf := callerFrame st (st.vm.pc + 1)) (hP.framed ho (by omega))
      (fun h => by rw [ho] at h; cases h) hrel.2.2 ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl room
      (hother 0#5 (by decide)) (hother 29#5 (by decide)) (by rw [e1]; exact hsp) hdep ?_
      (hlink.trans (by unfold Stk.addr; rw [ho]; rfl))
    rw [htop, I.inv.top, get10, hostFrameTop_add, bump_bv, hbump]

/-! ## 3. Answered-Path Invariant & Guest-Step Helpers -/

/-- When a specialized memory-wrapper routine answers directly, the memory invariant holds on the
    returned guest state `st'` under the same `HostLayout` `L`. -/
theorem memCall_answered_inv {ver : Version} {arena : NativeArena} {env : HostEnv}
    {fixed calls : Bool} {fb : BitVec 64} {ret : Stk} {st st' : PackedIrState}
    {s t : ArmState} {L : HostLayout}
    (h : MemInv ver arena env fixed calls fb ret st s)
    (hL : ∀ rid, L.flatPtr rid = arena.regionPtr rid)
    (hfr : st'.vm.frames = st.vm.frames)
    (h10 : st'.vm.getReg 10 = st.vm.getReg 10)
    (hlay : ExtMemLayoutEq st.vm.mem st'.vm.mem)
    (hm' : HostMem ver env L st'.vm.mem fb.toNat t)
    (reg : ∀ rn : BitVec 5, rn ∈ ([0#5, 29#5, 30#5, 31#5, xCallDepth, xFrameTop] : List (BitVec 5)) →
      r (.GPR rn) t = r (.GPR rn) s)
    (above : ∀ a : BitVec 64, (r (.GPR 31#5) s).toNat ≤ a.toNat →
      a.toNat < env.stack.base.toNat + env.stack.len → t.mem a = s.mem a) :
    MemInv ver arena env fixed calls fb ret st' t := by
  have hsr := h.stackRoom
  have htp := h.site.top
  have hsp := h.sp_toNat
  have hroom := h.room
  have hfb := fb.isLt
  have hg' := hm'.mapped
  have slot : ∀ j, j < st.vm.frames.size → ∀ d, d + 8 ≤ ret.span j →
      read_mem_bytes 8 (frameAt ret fb j + BitVec.ofNat 64 d) t =
        read_mem_bytes 8 (frameAt ret fb j + BitVec.ofNat 64 d) s := by
    intro j hj d hd8
    have ho := ret.off_lt hj
    have hs : ret.off (j + 1) = ret.off j + ret.span j := rfl
    have ha := frameAt_nat (k := ret) (fb := fb) (j := j) (by omega)
    refine read_congr (by decide) (fun k hkn => above _ ?_ ?_) <;>
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, add_toNat (by omega)] <;> omega
  obtain ⟨hc, hgm, hdepth, htop, hfp, hsp', hchain⟩ := h.inv
  have lay : ∀ rid, (getRegion st'.vm.mem rid).data.size = arena.regionLen rid := fun rid =>
    (layout_flat hlay rid).2.1.trans (hgm.region_synced rid).1
  have ptr : ∀ rid, read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 (flatPtrOff rid)) t = arena.regionPtr rid :=
    fun rid => by rw [h.site.ctx]; exact (hg'.flat_ptr rid).trans (hL rid)
  have len : ∀ rid, read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 (flatLenOff rid)) t =
      BitVec.ofNat 64 (arena.regionLen rid) := fun rid => by
    rw [h.site.ctx, ← lay rid]; exact hg'.flat_len rid
  have hsync : ∀ rid, RegionBytesSynced (arena.regionPtr rid) (getRegion st'.vm.mem rid) t := by
    intro rid k hkn
    have := hg'.flat_sync rid k hkn
    rwa [hL rid] at this
  have wr : ∀ rid, (getRegion st'.vm.mem rid).writable = (getRegion st.vm.mem rid).writable :=
    fun rid => (layout_flat hlay rid).2.2
  obtain ⟨_, g2, _, _, g5, _, _, g8, _, _, g11, _⟩ := hgm
  have inv' : Arm64Rel.Inv arena fixed calls fb ret st' t := by
    unfold Arm64Rel.Inv
    rw [hfr, h10]
    refine ⟨⟨(reg 0#5 (by decide)).trans hc.1, ptr .rodata, len .rodata, ptr .stack, len .stack, ptr .heap,
        len .heap, ptr .input, len .input⟩,
      ⟨lay .rodata, (wr .rodata).trans g2, hsync .rodata, lay .stack, (wr .stack).trans g5, hsync .stack,
        lay .heap, (wr .heap).trans g8, hsync .heap, lay .input, (wr .input).trans g11, hsync .input⟩,
      fun hcl => (reg xCallDepth (by decide)).trans (hdepth hcl), (reg xFrameTop (by decide)).trans htop,
      (reg 29#5 (by decide)).trans hfp, (reg 31#5 (by decide)).trans hsp',
      hchain.congr slot (fun _ => reg 30#5 (by decide)) fun _ => rfl⟩
  exact ⟨inv', h.site, by rw [hfr]; exact h.room, L, hL, hm'⟩

private theorem int64_sub_toInt {cu : Int64} {d : Nat} (hd : (d : Int) ≤ cu.toInt) (hdb : d < 2 ^ 30) :
    (cu - Int64.ofInt d).toInt = cu.toInt - d := by
  have hlt := cu.toInt_lt
  have hsz : Int64.size = 2 ^ 64 := rfl
  have hd_eq : (Int64.ofInt d).toInt = (d : Int) := by
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by rw [hsz]; omega) (by rw [hsz]; omega)]
  rw [Int64.toInt_sub, hd_eq, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem int64_sub_toUInt64_toNat {cu : Int64} {d : Nat} (hd : (d : Int) ≤ cu.toInt)
    (hdb : d < 2 ^ 30) : (cu - Int64.ofInt d).toUInt64.toNat = (cu.toInt - d).toNat := by
  have h1 := int64_sub_toInt hd hdb
  have h2 := (cu - Int64.ofInt d).toInt_lt
  have h3 : 0 ≤ (cu - Int64.ofInt d).toInt := by omega
  have hbv : (cu - Int64.ofInt d).toUInt64.toNat = (cu - Int64.ofInt d).toBitVec.toNat := rfl
  rw [hbv]
  have hlt := (cu - Int64.ofInt d).toBitVec.isLt
  have hto : (cu - Int64.ofInt d).toInt =
      if 2 * (cu - Int64.ofInt d).toBitVec.toNat < 2 ^ 64 then ((cu - Int64.ofInt d).toBitVec.toNat : Int)
      else ((cu - Int64.ofInt d).toBitVec.toNat : Int) - 2 ^ 64 := by
    rw [Int64.toInt, BitVec.toInt_eq_toNat_cond]; rfl
  split at hto <;> omega

private theorem gpath_split_one {ir : PackedIrProg} {sys : SyscallHandler} {n : Nat}
    {st st1 stF : PackedIrState} (gp : GPath ir sys n st stF)
    (hne : stF.vm.pc ≠ st.vm.pc) (hstep : stepPackedIr ir sys st = .cont st1) :
    ∃ n', Took ir sys 1 st st1 ∧ GPath ir sys n' st1 stF := by
  cases gp with
  | refl => exact absurd rfl hne
  | @step c n' _ st' _ htook rest =>
    rcases htook with ⟨h1, rfl⟩ | ⟨_, h1, _⟩
    · rw [hstep] at h1; injection h1 with heq; subst heq
      exact ⟨n', .inl ⟨hstep, rfl⟩, rest⟩
    · rw [hstep] at h1; cases h1

/-- Execute the call site's trailing `LDP x30, xzr, [SP], #16` after an answered wrapper call,
    restoring `SP` and `x30` and advancing `PC` to `i + depthWords cfg + 3`. -/
theorem memCall_pop_ret {base fb : BitVec 64} {env : HostEnv} {bBl cb : CodeBuf}
    {offs : Array UInt32} {q : Nat} {s u t : ArmState}
    (hwBl : CodeBufFixupsWf bBl)
    (hszBl : bBl.bytes.size = 4 * q)
    (ext : CodeBufExtends (bBl.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)) cb)
    (hspS : CheckSPAlignment s)
    (hroom : env.stack.base.toNat + 192 ≤ (r (.GPR 31#5) s).toNat ∧ (r (.GPR 31#5) s).toNat ≤ fb.toNat)
    (htop : fb.toNat + 160 ≤ env.stack.base.toNat + env.stack.len)
    (hmemU : u.mem = Memory.write_bytes 16 (r (.GPR 31#5) s - 16#64)
      ((0#64 ++ r (.GPR 30#5) s).cast (by decide)) s.mem)
    (hpc : r .PC t = wordAddr base q)
    (herr : r .ERR t = .None)
    (hload : CodeBuf.LoadedArm64 t base (applyArm64Fixups cb offs))
    (hspT : r (.GPR 31#5) t = r (.GPR 31#5) s - 16#64)
    (hstack : ∀ a : BitVec 64, env.stack.base.toNat ≤ a.toNat →
      a.toNat < env.stack.base.toNat + env.stack.len → t.mem a = u.mem a) :
    ∃ t', arm64HostMachine.step t t' ∧
      r .ERR t' = .None ∧
      AtWord base (applyArm64Fixups cb offs) (q + 1) t' ∧
      t'.mem = t.mem ∧
      r (.GPR 31#5) t' = r (.GPR 31#5) s ∧
      r (.GPR 30#5) t' = r (.GPR 30#5) s ∧
      (∀ rn, rn ≠ 31#5 → rn ≠ 30#5 → r (.GPR rn) t' = r (.GPR rn) t) ∧
      ∀ a : BitVec 64, (r (.GPR 31#5) s).toNat ≤ a.toNat →
        a.toNat < env.stack.base.toNat + env.stack.len → t'.mem a = s.mem a := by
  obtain ⟨hlo, hhi⟩ := hroom
  have hlt := (r (.GPR 31#5) s).isLt
  have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by
    rw [BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega
  have hsp_t : CheckSPAlignment t := aligned_sub s hspS t (-1) (by
    rw [hspT, show BitVec.ofInt 64 (16 * (-1)) = -16#64 by decide, ← BitVec.sub_eq_add_neg])
  obtain ⟨t', st', pc', er', pr', mem', sp', lr', oth'⟩ :=
    popzr (a := 30#5) (j := q) (by decide) hsp_t hpc herr (fetch_emitted_word hwBl hszBl ext hload)
  refine ⟨t', st', er', ⟨loadedArm64_of_program_eq hload pr', pc'⟩, mem',
    by rw [sp', hspT, BitVec.sub_add_cancel], ?_, oth', fun a h1 h2 => ?_⟩
  · rw [lr', hspT]
    have hrd : read_mem_bytes 16 (r (.GPR 31#5) s - 16#64) t =
        read_mem_bytes 16 (r (.GPR 31#5) s - 16#64) u := by
      refine read_congr (by decide) fun d hd => hstack _ ?_ ?_ <;>
        rw [add_toNat (by omega), n16] <;> omega
    rw [hrd, read_state, hmemU, read_same (by omega) (by decide)]
    exact pair_lo 0#64 (r (.GPR 30#5) s)
  · rw [mem', hstack a (by omega) h2, hmemU, Memory.write_bytes_eq (by omega)]
    have hnlt : ¬ (a < r (.GPR 31#5) s - 16#64) := by rw [BitVec.lt_def]; omega
    have hge : a.toNat ≥ (r (.GPR 31#5) s - 16#64).toNat + 16 := by omega
    simp only [hnlt, ge_iff_le, hge, ↓reduceIte]

/-! ## 4. A site and its shared routine -/

/-- The words in front of the refusal tail are in the image if the tail is. -/
theorem body_of_stub {bBody cb : CodeBuf} {offs : Array UInt32} {calleeBlk : UInt32} (R : relocOk cb offs = true)
    (x0 : CodeBufExtends (emitMemCallRefuseTail bBody calleeBlk) cb) : CodeBufExtends bBody cb := by
  unfold emitMemCallRefuseTail at x0
  dsimp only at x0
  have x6 := (fixup_ext (op := encodeB 0#26) (tgt := calleeBlk) (kind := fixupB26) R x0
    (by rw [emitBToTarget_size]; omega)).trans x0
  have x5 := (CodeBufExtends.emitArm64Word _ _).trans x6
  have x4 := (CodeBufExtends.emitArm64Word _ _).trans x5
  have x3 := (CodeBufExtends.emitArm64Word _ _).trans x4
  have x2 := (CodeBufExtends.emitArm64Word _ _).trans x3
  have x1 := (CodeBufExtends.emitArm64Word _ _).trans x2
  exact (CodeBufExtends.emitArm64Word _ _).trans x1

/-- The buffer of a site up to its `BL`. -/
abbrev siteBl (b : CodeBuf) (cfg : AgaveConfig) (depthStub stubId : UInt32) : CodeBuf :=
  emitBlToTarget
    ((emitCallDepthCheckToBuf b cfg depthStub).emitArm64Word
      (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))) stubId

/-- **On entry to a shared routine at word `jStub`**, called from the site at word `i` in state `s`: the link register is saved under the
    stack pointer, and of the other registers only `x14` has changed. -/
structure AtStub (base : BitVec 64) (im : ByteArray) (i jStub : Nat) (cfg : AgaveConfig) (s u : ArmState) : Prop where
  run : ∃ k, StepN arm64HostMachine k s u
  err : r .ERR u = .None
  at' : AtWord base im jStub u
  sp  : r (.GPR 31#5) u = r (.GPR 31#5) s - 16#64
  lr  : r (.GPR 30#5) u = wordAddr base (i + depthWords cfg + 2)
  reg : ∀ rn, rn ≠ 30#5 → rn ≠ 31#5 → rn ≠ xTmp2 → r (.GPR rn) u = r (.GPR rn) s
  mem : u.mem = Memory.write_bytes 16 (r (.GPR 31#5) s - 16#64) ((0#64 ++ r (.GPR 30#5) s).cast (by decide)) s.mem

/-- **The site**: the guest's call is too deep and the host is at the depth stub, or both have called. -/
theorem stub_site {ir : PackedIrProg} {arena : NativeArena}
    {env : HostEnv} {sys : SyscallHandler} {fixed : Bool}
    {base fb : BitVec 64} {ret : Stk} {st : PackedIrState} {s : ArmState}
    {b cb : CodeBuf} {offs : Array UInt32}
    {i jStub : Nat} {tgt depthStub stubId : UInt32}
    (R : relocOk cb offs = true)
    (hvalid : (decide (tgt.toNat ≥ ir.numSlots) || ir.getSlot tgt.toNat == .empty) = false)
    (hop : ir.getSlot st.vm.pc = .callImm tgt)
    (hmax : ir.cfg.maxCallDepth < 2 ^ 64)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st 1)
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (memCallSiteBuf b ir.cfg depthStub stubId) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    (oStub : wordOf offs stubId = jStub)
    (I : MemInv ir.version arena env fixed true fb ret st s) :
    TrapStep base (applyArm64Fixups cb offs) ir sys st s .callDepthExceeded
      { st.vm with cu := st.vm.cu - 1 } 0 (wordOf offs depthStub) ∨
    (st.vm.frames.size + 1 < ir.cfg.maxCallDepth ∧ stepPackedIr ir sys st = .cont (called ir st tgt.toNat) ∧
      CodeBufFixupsWf (siteBl b ir.cfg depthStub stubId) ∧
      (siteBl b ir.cfg depthStub stubId).bytes.size = 4 * (i + depthWords ir.cfg + 2) ∧
      ∃ u, AtStub base (applyArm64Fixups cb offs) i jStub ir.cfg s u) := by
  have here : Here base (applyArm64Fixups cb offs) b i s := ⟨hrel.1, hw, hsz, hat⟩
  have hg := guest_call (sys := sys) hop hvalid hcu hpc hcold
  have hroom := I.room
  have hf := fb.isLt
  have hdep := I.inv.depth rfl
  have hoff := (ret.off_bound (st.vm.frames.size + 1)).2
  have hoffl := (ret.off_bound st.vm.frames.size).1
  obtain ⟨Ld, Lstub⟩ := memCall_links R hsz ext
  have eBl : CodeBufExtends
      (emitBlToTarget
        ((emitCallDepthCheckToBuf b ir.cfg depthStub).emitArm64Word
          (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2))))
        stubId) cb :=
    (CodeBufExtends.emitArm64Word _ _).trans ext
  have ePush : CodeBufExtends
      ((emitCallDepthCheckToBuf b ir.cfg depthStub).emitArm64Word
        (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))) cb :=
    (fixup_ext (op := encodeBl 0#26) (tgt := stubId) (kind := fixupBl26) R eBl
      (by rw [emitBlToTarget_size]; omega)).trans eBl
  have eDepth : CodeBufExtends (depthGuard b ir.cfg depthStub) cb :=
    (CodeBufExtends.emitArm64Word _ _).trans ePush
  by_cases hdeep : st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth
  · rw [ite_eq_left hdeep] at hg
    obtain ⟨m, hk, steps, t, hr, hf', ha⟩ :=
      (depth_host (d := st.vm.frames.size) (by omega) hmax hdep here eDepth Ld).1
        (maxDepth_le.mpr hdeep)
    refine .inl ⟨hg, steps, t, hr, boundary_of_frame hrel hf' rfl hk.1 (fun j => ?_), ha,
      quietFrame hf' hk.2.2 rfl⟩
    rw [hf'.gpr (sbpfGpr j.val) (hk.2.1 j.val j.isLt trivial), hrel.2.2 j]; rfl
  rw [ite_eq_right hdeep] at hg
  have hdepth : st.vm.frames.size + 1 < ir.cfg.maxCallDepth := by omega
  -- 1. Pass per-site call-depth check
  obtain ⟨m1, s1, hk1, h1⟩ :=
    (depth_host (d := st.vm.frames.size) (by omega) hmax hdep here eDepth Ld).2
      (by have := (not_congr (maxDepth_le (cfg := ir.cfg) (d := st.vm.frames.size))).mpr hdeep; omega)
  have f1 := within h1.frame hk1
  have r1 : ∀ rn, rn ≠ xTmp2 → rn ≠ 31#5 → r (.GPR rn) s1 = r (.GPR rn) s := by
    intro rn n1 n2
    have key : ∀ f : Fin 32, BitVec.ofFin f ≠ xTmp2 → BitVec.ofFin f ≠ 31#5 →
        (((regBit xTmp2.toNat ||| flagsBit) &&& regBit f.val) == 0) = true := by decide
    exact f1.gpr rn (key rn.toFin n1 n2)
  have sp1 : r (.GPR 31#5) s1 = r (.GPR 31#5) s := h1.frame.sp
  have r1' : ∀ rn, rn ≠ xTmp2 → r (.GPR rn) s1 = r (.GPR rn) s := fun rn hn =>
    if h31 : rn = 31#5 then h31 ▸ sp1 else r1 rn hn h31
  -- 2. Execute `STP x30, xzr, [SP, #-16]!`
  obtain ⟨s2, st2, p2, er2, pr2, sp2, o2, m2⟩ :=
    pushzr (a := 30#5) (by decide) (CheckSPAlignment_of_r_sp_eq sp1 I.spAligned)
      h1.here.at'.2 h1.here.err (fetch_emitted_word h1.here.wf h1.here.pos ePush h1.here.at'.1)
  have h2 := Arm64Call.next h1.here (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2))) er2 pr2 p2
  -- 3. Execute `BL stubId` to `jStub`
  have hleBl : (emitBlToTarget
      ((emitCallDepthCheckToBuf b ir.cfg depthStub).emitArm64Word
        (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))) stubId).bytes.size ≤ cb.bytes.size :=
    eBl.bytesPrefix.1
  rw [emitBlToTarget_size] at hleBl
  have site := Lstub.site h2 (Nat.le_trans (Nat.le_add_right _ _) hleBl) (Nat.le_refl _) (by omega)
  obtain ⟨f3, p3, l3⟩ :=
    (Arm64CoreSpecs.stepSpec_bl_patched defaultZoneMap base _ _ (wordOf offs stubId) site.lo site.hi).sound
      s2 h2.err ⟨h2.at'.2, fetch_fixup site eBl h2.at'.1⟩
  have st3 := stepN_arm64HostMachine_of_runSteps 1 s2
  generalize runSteps stepi_arm64_ext 1 s2 = u at f3 p3 l3 st3
  rw [oStub] at p3
  obtain ⟨k1, r1step⟩ := h1.run
  have runToU : StepN arm64HostMachine (k1 + (1 + 1)) s u := r1step.trans (.succ st2 st3)
  have hatU : AtWord base (applyArm64Fixups cb offs) jStub u :=
    ⟨loadedArm64_of_program_eq h2.at'.1 f3.prog, p3⟩
  have spU : r (.GPR 31#5) u = r (.GPR 31#5) s - 16#64 := by
    rw [f3.gpr 31#5 (by decide), sp2, sp1]
  have lrU : r (.GPR 30#5) u = wordAddr base (i + depthWords ir.cfg + 2) := l3
  have regU : ∀ rn, rn ≠ 30#5 → rn ≠ 31#5 → rn ≠ xTmp2 → r (.GPR rn) u = r (.GPR rn) s :=
    fun rn n30 n31 n14 =>
      (f3.gpr rn (regBit_disj_of_ne (a := 30#5) (b := rn) (Ne.symm n30))).trans
        ((o2 rn n31).trans (r1' rn n14))
  have memU : u.mem = Memory.write_bytes 16 (r (.GPR 31#5) s - 16#64)
      ((0#64 ++ r (.GPR 30#5) s).cast (by decide)) s.mem := by
    rw [f3.mem_eq_of_pure, m2, Memory.write_mem_bytes_eq_mem_write_bytes, sp1,
      r1' 30#5 (by decide), h1.frame.mem_eq_of_pure]
  have hwBl : CodeBufFixupsWf
      (emitBlToTarget
        ((emitCallDepthCheckToBuf b ir.cfg depthStub).emitArm64Word
          (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2))))
        stubId) :=
    h2.wf.emitFixupWord (encodeBl 0#26) stubId fixupBl26 (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hleBl) (relocOk_small R))
  have hszBl : (emitBlToTarget
      ((emitCallDepthCheckToBuf b ir.cfg depthStub).emitArm64Word
        (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2))))
      stubId).bytes.size = 4 * (i + depthWords ir.cfg + 2) := by
    have hp : ((emitCallDepthCheckToBuf b ir.cfg depthStub).emitArm64Word
        (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))).bytes.size = 4 * (i + depthWords ir.cfg + 1) := h2.pos
    rw [emitBlToTarget_size, hp]; omega
  exact .inr ⟨hdepth, hg, hwBl, hszBl, u, ⟨_, runToU⟩, f3.err, hatU, spU, lrU, regU, memU⟩

/-- **A refusal**: the tail finishes the push and the host is at the callee, with the guest behind its call. -/
theorem stub_refused {ir : PackedIrProg} {arena : NativeArena} {env : HostEnv} {fixed : Bool}
    {base fb : BitVec 64} {ret : Stk} {st : PackedIrState} {s u t : ArmState} {bBody cb : CodeBuf} {offs : Array UInt32}
    {i jStub jOut : Nat} {tgt calleeBlk : UInt32} (R : relocOk cb offs = true)
    (hbum : ir.version.manualStackFrameBump = false) (hgap : ir.cfg.enableStackFrameGaps = false) (hfs : ir.cfg.stackFrameSize = 4096)
    (hsize : 11 ≤ st.vm.regs.size) (hrel : Boundary s st 1) (hdepth : st.vm.frames.size + 1 < ir.cfg.maxCallDepth)
    (I : MemInv ir.version arena env fixed true fb ret st s) (ho : ret.out st.vm.frames.size = false)
    (deep : env.stack.base.toNat + 192 + 80 * ir.cfg.maxCallDepth ≤ fb.toNat)
    (hret : ret.site (st.vm.pc + 1) = wordAddr base (i + depthWords ir.cfg + 2))
    (U : AtStub base (applyArm64Fixups cb offs) i jStub ir.cfg s u)
    (wBody : CodeBufFixupsWf bBody) (pBody : bBody.bytes.size = 4 * jOut)
    (xTail : CodeBufExtends (emitMemCallRefuseTail bBody calleeBlk) cb)
    (atOut : AtWord base (applyArm64Fixups cb offs) jOut t) (errT : r .ERR t = .None) (memT : t.mem = u.mem)
    (gprT : ∀ rn, rn ∉ ([13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5)) → r (.GPR rn) t = r (.GPR rn) u) :
    ∃ k t', StepN arm64HostMachine k t t' ∧ Boundary t' (called ir st tgt.toNat) 0 ∧
      AtWord base (applyArm64Fixups cb offs) (wordOf offs calleeBlk) t' ∧
      MemInv ir.version arena env fixed true fb ret (called ir st tgt.toNat) t' ∧
      ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat ≤ x.toNat → t'.mem x = s.mem x := by
  obtain ⟨-, -, -, spU, lrU, regU, memU⟩ := U
  have hroom := I.room
  have hf := fb.isLt
  have hsr := I.stackRoom
  have hoff := (ret.off_bound (st.vm.frames.size + 1)).2
  have hoffl := (ret.off_bound st.vm.frames.size).1
  obtain ⟨kRef, uEnd, rRef, errEnd, atEnd, hP, spEnd, depEnd, r10End, topEnd, lrEnd, othEnd⟩ :=
    refuseTail_host R wBody pBody xTail errT atOut I.spAligned (by omega)
      ((gprT 31#5 (by decide)).trans spU) (memT.trans memU)
      (fun rn hrn => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hrn
        obtain ⟨n13, n14, n15, n16, n17, n30, n31⟩ := hrn
        exact (gprT rn (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]
          exact ⟨n13, n14, n15, n16, n17⟩)).trans (regU rn n30 n31 n14))
  obtain ⟨hbEnd, IEnd⟩ := refuse_called_inv (tgt := tgt.toNat) I hbum hgap hfs hrel hsize ho
    (by omega) errEnd hP spEnd depEnd r10End topEnd
    (lrEnd.trans ((gprT 30#5 (by decide)).trans (lrU.trans hret.symm))) othEnd
  exact ⟨_, uEnd, rRef, hbEnd, atEnd, IEnd, fun x hx => hP.mem x (.inr hx)⟩

/-! ## 5. Linked Slot Theorem -/

/-- **What a site with a shared routine does.** (1) The routine answers and returns behind the site's trailing `LDP x30, xzr, [SP], #16`, and the guest has
    run its callee; (2) the routine refuses, and both are at the callee; or (3) the call is too deep, and the host is at the depth stub. -/
def SiteOutcome (base : BitVec 64) (im : ByteArray) (offs : Array UInt32) (ir : PackedIrProg) (sys : SyscallHandler) (arena : NativeArena) (env : HostEnv)
    (fixed : Bool) (fb : BitVec 64) (ret : Stk) (i : Nat) (tgt depthStub calleeBlk : UInt32) (st : PackedIrState) (s : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
    (∃ (n' steps : Nat) (st1 stF : PackedIrState) (t : ArmState),
        Took ir sys 1 st st1 ∧
        GPath ir sys n' st1 stF ∧
        StepN arm64HostMachine steps s t ∧
        HostSide.of stF.vm = HostSide.of st.vm ∧
        ExtMemLayoutEq st.vm.mem stF.vm.mem ∧
        stF.vm.pc = st.vm.pc + 1 ∧
        stF.vm.frames = st.vm.frames ∧
        stF.vm.regs.size = st.vm.regs.size ∧
        stF.coldMidBlock = false ∧
        Boundary t stF 0 ∧
        AtWord base im (i + depthWords ir.cfg + 3) t ∧
        MemInv ir.version arena env fixed true fb ret stF t policy ∧
        ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat ≤ x.toNat →
          x.toNat < env.stack.base.toNat + env.stack.len → t.mem x = s.mem x) ∨
    (stepPackedIr ir sys st = .cont (called ir st tgt.toNat) ∧
      ∃ steps t, StepN arm64HostMachine steps s t ∧
        Boundary t (called ir st tgt.toNat) 0 ∧
        AtWord base im (wordOf offs calleeBlk) t ∧
        MemInv ir.version arena env fixed true fb ret (called ir st tgt.toNat) t policy ∧
        ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat ≤ x.toNat → t.mem x = s.mem x) ∨
    TrapStep base im ir sys st s .callDepthExceeded
      { st.vm with cu := st.vm.cu - 1 } 0 (wordOf offs depthStub)

/-- **A specialized memory-wrapper `.callImm` slot in the relocated image.**
    Either (1) the shared routine answers the wrapper directly and returns behind the call site's
    trailing `LDP x30, xzr, [SP], #16`, matching the multi-step guest wrapper execution;
    (2) the shared routine refuses and runs the 7-word refusal tail to `calleeBlk`, entering
    `called ir st tgt.toNat`; or (3) the per-site depth guard traps to `depthStub` with
    `callDepthExceeded`. -/
theorem memCall_slot_linked {ir : PackedIrProg} {arena : NativeArena}
    {env : HostEnv} {sys : SyscallHandler} {fixed : Bool}
    (H : HostCallContract ir.version env sys)
    {base fb : BitVec 64} {ret : Stk} {st : PackedIrState} {s : ArmState}
    {b bStub cb : CodeBuf} {offs : Array UInt32}
    {i jStub : Nat} {tgt depthStub stubId calleeBlk : UInt32} {k : X64MemCall.Key}
    (R : relocOk cb offs = true)
    (hkey : k.callee = tgt)
    (hsh : X64MemCall.shapeAt ir tgt.toNat = some k.kind)
    (hbum : ir.version.manualStackFrameBump = false)
    (hgap : ir.cfg.enableStackFrameGaps = false)
    (hfs : ir.cfg.stackFrameSize = 4096)
    (hop : ir.getSlot st.vm.pc = .callImm tgt)
    (hmax : ir.cfg.maxCallDepth < 2 ^ 64)
    (hsize : 11 ≤ st.vm.regs.size) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st 1)
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (memCallSiteBuf b ir.cfg depthStub stubId) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    (wStub : CodeBufFixupsWf bStub) (pStub : bStub.bytes.size = 4 * jStub)
    (oStub : wordOf offs stubId = jStub)
    (xStub : CodeBufExtends (emitArm64MemCallStub bStub calleeBlk (.mem k)) cb)
    (I : MemInv ir.version arena env fixed true fb ret st s)
    (ho : ret.out st.vm.frames.size = false)
    (deep : env.stack.base.toNat + 192 + 80 * ir.cfg.maxCallDepth ≤ fb.toNat)
    (hret : ret.site (st.vm.pc + 1) = wordAddr base (i + depthWords ir.cfg + 2)) :
    SiteOutcome base (applyArm64Fixups cb offs) offs ir sys arena env fixed fb ret i tgt depthStub calleeBlk st s := by
  have _ := hkey
  have hroom := I.room
  have hf := fb.isLt
  have hoff := (ret.off_bound (st.vm.frames.size + 1)).2
  have hoffl := (ret.off_bound st.vm.frames.size).1
  rcases stub_site (sys := sys) R (shapeAt_valid hsh) hop hmax hcu hpc hcold hrel hw hsz ext hat oStub I with T | ⟨hdepth, hg, hwBl, hszBl, u, U⟩
  · exact .inr (.inr T)
  obtain ⟨⟨_, runToU⟩, errU, hatU, spU, lrU, regU, memU⟩ := id U
  -- 4. Prepare `HasWords`, `Ready`, and `SyscallCfg` for `memCallBody_exec`
  have eBody : CodeBufExtends (bStub.emitArm64Words (memCallBodyWords k)) cb := body_of_stub R xStub
  have hcodeU : HasWords base jStub u (memCallBodyWords k) :=
    Arm64Call.hasWords_emitted hatU.1 (memCallBodyWords k) wStub pStub eBody
  obtain ⟨L, hL, hM⟩ := I.mapped
  have hsr := I.stackRoom
  have htopS := I.site.top
  have hspLt := (r (.GPR 31#5) s).isLt
  have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by
    rw [BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega
  have hmemU_out : ∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 16 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat →
      u.mem a = s.mem a := by
    intro a ha
    rw [memU, Memory.write_bytes_eq (by omega)]
    by_cases hc : a < r (.GPR 31#5) s - 16#64
    · simp only [hc, ↓reduceIte]
    · have hge : a.toNat ≥ (r (.GPR 31#5) s - 16#64).toNat + 16 := by rw [BitVec.lt_def] at hc; omega
      simp only [hc, ge_iff_le, hge, ↓reduceIte]
  have hcs := I.site.wf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  have RU : Arm64MemRoutine.Ready ir.version env L st.vm.mem fb.toNat (Arm64Cold.here u) u := by
    refine ⟨hM.mapped.frame (fun sp hsp a h1' h2' => hmemU_out a ?_) (fun d hd => hmemU_out _ ?_),
      hM.tables.congr (fun a h1' _ => hmemU_out a (.inr (by omega))),
      hM.ready.congr I.site.wf (fun a hx => hmemU_out a (by have := I.site.wf.ready_apart hx; omega)),
      I.site.wf,
      (regU 0#5 (by decide) (by decide) (by decide)).trans (I.inv.ctx.1.trans I.site.ctx),
      ?_, ?_, ?_⟩
    · have hdj := (hM.mapped.owned_sep sp hsp).2
      unfold HostSpan.disjoint at hdj; omega
    · rw [I.site.wf.ctx_add (by omega)]; omega
    · show r (.GPR 29#5) u = BitVec.ofNat 64 fb.toNat
      rw [regU 29#5 (by decide) (by decide) (by decide), I.inv.fp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · show Aligned (r (.GPR 31#5) u) 4
      have hspU_al : CheckSPAlignment u := aligned_sub s I.spAligned u (-1) (by
        rw [spU, show BitVec.ofInt 64 (16 * (-1)) = -16#64 by decide, ← BitVec.sub_eq_add_neg])
      simpa only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq] using hspU_al
    · show env.stack.base.toNat + 32 ≤ (r (.GPR 31#5) u).toNat ∧
        (r (.GPR 31#5) u).toNat ≤ fb.toNat ∧ fb.toNat + 160 ≤ env.stack.base.toNat + env.stack.len
      rw [spU, n16]; omega
  obtain ⟨c, hcgaps, hc⟩ : ∃ c : SyscallCfg, c.vm.enableStackFrameGaps = false ∧
      (env.answers = true → ∀ hash ∈ MemSyscalls.memHashes, ∀ vm vm',
        solanaBuiltinSyscallHandler c hash vm = .cont vm' → sys hash vm = .cont vm') := by
    by_cases ha : env.answers = true
    · obtain ⟨cfg, hcg, c, rfl, h⟩ := H.mem ha
      exact ⟨c, hcg, fun _ => h⟩
    · exact ⟨{ vm := { (default : AgaveConfig) with enableStackFrameGaps := false } }, rfl,
        fun h => absurd h ha⟩
  -- 5. Run the shared routine body
  obtain ⟨bodySteps, t, rBody, out⟩ := memCallBody_exec (irCfg := ir.cfg) (c := c)
    errU hatU hcodeU RU hcgaps hgap
    ((regU 2#5 (by decide) (by decide) (by decide)).trans (hrel.2.2 1))
    ((regU 3#5 (by decide) (by decide) (by decide)).trans (hrel.2.2 2))
    ((regU 4#5 (by decide) (by decide) (by decide)).trans (hrel.2.2 3))
    ((regU 11#5 (by decide) (by decide) (by decide)).trans (hrel.2.2 10))
    ((regU 12#5 (by decide) (by decide) (by decide)).trans hrel.2.1)
    hcu
  have hcu1 : (1 : Int) ≤ st.vm.cu.toInt := by
    rw [Int64.le_iff_toInt_le] at hcu
    have hz : (0 : Int64).toInt = 0 := rfl
    omega
  have hcuSub1 : (st.vm.cu - 1).toUInt64.toNat = (st.vm.cu.toInt - 1).toNat :=
    int64_sub_toUInt64_toNat (d := 1) hcu1 (by decide)
  cases out with
  | refused atOut errT memT gprT =>
    have pBody : (bStub.emitArm64Words (memCallBodyWords k)).bytes.size =
        4 * (jStub + (memCallBodyWords k).length) := by
      rw [emitArm64Words_size, pStub]; omega
    obtain ⟨_, uEnd, rRef, h1, h2, h3, h4⟩ := stub_refused (tgt := tgt) R hbum hgap hfs hsize hrel hdepth I ho deep hret U
      (Arm64Call.emitWords_wf wStub (memCallBodyWords k)) pBody xStub atOut errT memT gprT
    exact .inr (.inl ⟨hg, _, uEnd, (runToU.trans rBody).trans rRef, h1, h2, h3, h4⟩)
  | copied hk pcT errT loadT leave cuT m' lay ans r0T rcuT gprT mapped tables ready stack _ =>
    obtain ⟨t', stPop, err', at', mem', sp', lr', oth', above'⟩ :=
      memCall_pop_ret hwBl hszBl ext I.spAligned hsr htopS memU (pcT.trans lrU) errT loadT
        ((gprT 31#5 (by decide)).trans spU) stack
    have hans : env.answers = true := RU.mapped.leave ((Arm64Walk.read_state 8 _ u).trans leave)
    let hash : UInt32 := if k.kind = .copy then SYS_SOL_MEMCPY else SYS_SOL_MEMMOVE
    have hhash : hash = SYS_SOL_MEMCPY ∨ hash = SYS_SOL_MEMMOVE := by
      by_cases hkc : k.kind = .copy <;> simp [hash, hkc]
    have hmemHash : hash ∈ MemSyscalls.memHashes := by
      rcases hhash with h | h <;> (rw [h]; decide)
    have hsh' : X64MemCall.shapeAt ir tgt.toNat = some (if hash = SYS_SOL_MEMCPY then .copy else .move) := by
      rcases hk with h | h
      · simp [hash, h, hsh]
      · have hne : ¬ (SYS_SOL_MEMMOVE = SYS_SOL_MEMCPY) := by decide
        have hnc : ¬ (k.kind = .copy) := by rw [h]; decide
        simp [hash, hnc, hne, h, hsh]
    have hcu15 : (15 : Int) ≤ st.vm.cu.toInt := by rw [hcuSub1] at cuT; omega
    have hsys : let vm2 := { (X64OpSimCall.calledVm ir st tgt.toNat).setReg 6 (st.vm.getReg 1) with
                  cu := st.vm.cu - 3, pc := tgt.toNat + 2 }
                sys hash vm2 = .cont (MemSyscalls.answer vm2 m') := by
      intro vm2
      refine hc hans hash hmemHash vm2 (MemSyscalls.answer vm2 m') (ans vm2 ?_ ?_ ?_ rfl ?_ ?_)
      · exact (vmState_getReg_setReg_ne _ 6 1 _ (by decide)).trans
          (vmState_getReg_setReg_ne st.vm 10 1 _ (by decide))
      · exact (vmState_getReg_setReg_ne _ 6 2 _ (by decide)).trans
          (vmState_getReg_setReg_ne st.vm 10 2 _ (by decide))
      · exact (vmState_getReg_setReg_ne _ 6 3 _ (by decide)).trans
          (vmState_getReg_setReg_ne st.vm 10 3 _ (by decide))
      · show 0 ≤ (st.vm.cu - Int64.ofInt (3 : Nat)).toInt
        rw [int64_sub_toInt (d := 3) (by omega) (by decide)]; omega
      · show 10 ≤ (st.vm.cu - Int64.ofInt (3 : Nat)).toUInt64.toNat
        rw [int64_sub_toUInt64_toNat (d := 3) (by omega) (by decide)]; omega
    have gp := X64MemCall.wrapper_copy_goes hcold hsize hpc hop hsh' hhash hdepth hcu15 hsys
    let stF := PackedIrState.clearWins
      { st.vm.setReg 0 (st.vm.getReg 1) with cu := st.vm.cu - 15, mem := m', pc := st.vm.pc + 1 }
    obtain ⟨n', htook, hpath⟩ := gpath_split_one gp (by show st.vm.pc + 1 ≠ st.vm.pc; omega) hg
    have hbF : Boundary t' stF 0 := by
      refine ⟨err', ?_, fun j => ?_⟩
      · rw [oth' 12#5 (by decide) (by decide), rcuT, regU 12#5 (by decide) (by decide) (by decide),
          hrel.2.1]
        show (st.vm.cu.toBitVec - 1#64) - 14#64 = (st.vm.cu - 15).toBitVec - 0#64
        rw [BitVec.sub_zero, BitVec.sub_sub]; rfl
      · by_cases h0 : j = 0
        · subst h0
          exact ((oth' 1#5 (by decide) (by decide)).trans
            (r0T.trans ((regU 2#5 (by decide) (by decide) (by decide)).trans (hrel.2.2 1)))).trans
            (congrArg _ (vmState_getReg_setReg_self st.vm 0 (st.vm.getReg 1) (show 0 < st.vm.regs.size by omega)).symm)
        · have ne : ∀ k : Fin 11, k ≠ 0 →
              sbpfGpr k.val ≠ 31#5 ∧ sbpfGpr k.val ≠ 30#5 ∧ sbpfGpr k.val ≠ xTmp2 ∧
              sbpfGpr k.val ∉ ([1#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5)) ∧
              k.val.toUInt8 ≠ (0 : UInt8) := by decide
          obtain ⟨a1, a2, a3, a4, a5⟩ := ne j h0
          rw [oth' _ a1 a2, gprT _ a4, regU _ a2 a1 a3, hrel.2.2 j]
          exact congrArg _ (vmState_getReg_setReg_ne st.vm 0 _ _ a5).symm
    have hMF : HostMem ir.version env L stF.vm.mem fb.toNat t' :=
      HostMem.congr ⟨mapped, tables, ready⟩ I.site.wf mem'
    have hIF : MemInv ir.version arena env fixed true fb ret stF t' :=
      memCall_answered_inv I hL rfl (vmState_getReg_setReg_ne st.vm 0 10 _ (by decide)) lay hMF
        (fun rn hrn => by
          have cases6 : ∀ x ∈ ([0#5, 29#5, 30#5, 31#5, xCallDepth, xFrameTop] : List (BitVec 5)),
              x = 31#5 ∨ x = 30#5 ∨
              (x ≠ 31#5 ∧ x ≠ 30#5 ∧ x ≠ xTmp2 ∧
                x ∉ ([1#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5))) := by decide
          rcases cases6 rn hrn with rfl | rfl | ⟨n1, n2, n3, n4⟩
          · exact sp'
          · exact lr'
          · exact (oth' rn n1 n2).trans ((gprT rn n4).trans (regU rn n2 n1 n3)))
        above'
    exact .inl ⟨n', _, called ir st tgt.toNat, stF, t', htook, hpath,
      (runToU.trans rBody).trans (.succ stPop (.zero _)), rfl, lay, rfl, rfl,
      by simp [stF, PackedIrState.clearWins, VmState.setReg], rfl, hbF, at', hIF, above'⟩
  | filled hk pcT errT loadT leave cuT m' lay ans r0T r2T rcuT gprT mapped tables ready stack _ =>
    obtain ⟨t', stPop, err', at', mem', sp', lr', oth', above'⟩ :=
      memCall_pop_ret hwBl hszBl ext I.spAligned hsr htopS memU (pcT.trans lrU) errT loadT
        ((gprT 31#5 (by decide)).trans spU) stack
    have hans : env.answers = true := RU.mapped.leave ((Arm64Walk.read_state 8 _ u).trans leave)
    have hsh' : X64MemCall.shapeAt ir tgt.toNat = some .set := by rw [hk] at hsh; exact hsh
    have hcu16 : (16 : Int) ≤ st.vm.cu.toInt := by rw [hcuSub1] at cuT; omega
    have hsys : let vm2 := { ((X64OpSimCall.calledVm ir st tgt.toNat).setReg 6 (st.vm.getReg 1)).setReg 2
                    (st.vm.getReg 2 &&& 255) with cu := st.vm.cu - 4, pc := tgt.toNat + 3 }
                sys SYS_SOL_MEMSET vm2 = .cont (MemSyscalls.answer vm2 m') := by
      intro vm2
      refine hc hans SYS_SOL_MEMSET (by decide) vm2 (MemSyscalls.answer vm2 m')
        (ans vm2 ?_ ?_ ?_ rfl ?_ ?_)
      · exact (vmState_getReg_setReg_ne _ 2 1 _ (by decide)).trans
          ((vmState_getReg_setReg_ne _ 6 1 _ (by decide)).trans
            (vmState_getReg_setReg_ne st.vm 10 1 _ (by decide)))
      · exact vmState_getReg_setReg_self _ 2 _
          (by simp [X64OpSimCall.calledVm, VmState.setReg]; omega)
      · exact (vmState_getReg_setReg_ne _ 2 3 _ (by decide)).trans
          ((vmState_getReg_setReg_ne _ 6 3 _ (by decide)).trans
            (vmState_getReg_setReg_ne st.vm 10 3 _ (by decide)))
      · show 0 ≤ (st.vm.cu - Int64.ofInt (4 : Nat)).toInt
        rw [int64_sub_toInt (d := 4) (by omega) (by decide)]; omega
      · show 10 ≤ (st.vm.cu - Int64.ofInt (4 : Nat)).toUInt64.toNat
        rw [int64_sub_toUInt64_toNat (d := 4) (by omega) (by decide)]; omega
    have gp := X64MemCall.wrapper_set_goes hcold hsize hpc hop hsh' hdepth hcu16 hsys
    let stF := PackedIrState.clearWins
      { (st.vm.setReg 2 (st.vm.getReg 2 &&& 255)).setReg 0 (st.vm.getReg 1) with
        cu := st.vm.cu - 16, mem := m', pc := st.vm.pc + 1 }
    obtain ⟨n', htook, hpath⟩ := gpath_split_one gp (by show st.vm.pc + 1 ≠ st.vm.pc; omega) hg
    have hbF : Boundary t' stF 0 := by
      refine ⟨err', ?_, fun j => ?_⟩
      · rw [oth' 12#5 (by decide) (by decide), rcuT, regU 12#5 (by decide) (by decide) (by decide),
          hrel.2.1]
        show (st.vm.cu.toBitVec - 1#64) - 15#64 = (st.vm.cu - 16).toBitVec - 0#64
        rw [BitVec.sub_zero, BitVec.sub_sub]; rfl
      · by_cases h0 : j = 0
        · subst h0
          exact ((oth' 1#5 (by decide) (by decide)).trans
            (r0T.trans ((regU 2#5 (by decide) (by decide) (by decide)).trans (hrel.2.2 1)))).trans
            (congrArg _ (vmState_getReg_setReg_self _ 0 (st.vm.getReg 1)
              (by simp [VmState.setReg]; omega)).symm)
        · by_cases h2' : j = 2
          · subst h2'
            have hget2 : stF.vm.getReg 2 = (st.vm.getReg 2 &&& 255) :=
              (vmState_getReg_setReg_ne _ 0 2 _ (by decide)).trans
                (vmState_getReg_setReg_self st.vm 2 _ (show 2 < st.vm.regs.size by omega))
            exact ((oth' 3#5 (by decide) (by decide)).trans r2T).trans (congrArg _ hget2.symm)
          · have ne : ∀ k : Fin 11, k ≠ 0 → k ≠ 2 →
                sbpfGpr k.val ≠ 31#5 ∧ sbpfGpr k.val ≠ 30#5 ∧ sbpfGpr k.val ≠ xTmp2 ∧
                sbpfGpr k.val ∉ ([1#5, 3#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5)) ∧
                k.val.toUInt8 ≠ (0 : UInt8) ∧ k.val.toUInt8 ≠ (2 : UInt8) := by decide
            obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ne j h0 h2'
            rw [oth' _ a1 a2, gprT _ a4, regU _ a2 a1 a3, hrel.2.2 j]
            exact congrArg _ ((vmState_getReg_setReg_ne _ 0 _ _ a5).trans
              (vmState_getReg_setReg_ne st.vm 2 _ _ a6)).symm
    have hMF : HostMem ir.version env L stF.vm.mem fb.toNat t' :=
      HostMem.congr ⟨mapped, tables, ready⟩ I.site.wf mem'
    have hIF : MemInv ir.version arena env fixed true fb ret stF t' :=
      memCall_answered_inv I hL rfl
        ((vmState_getReg_setReg_ne _ 0 10 _ (by decide)).trans
          (vmState_getReg_setReg_ne st.vm 2 10 _ (by decide))) lay hMF
        (fun rn hrn => by
          have cases6 : ∀ x ∈ ([0#5, 29#5, 30#5, 31#5, xCallDepth, xFrameTop] : List (BitVec 5)),
              x = 31#5 ∨ x = 30#5 ∨
              (x ≠ 31#5 ∧ x ≠ 30#5 ∧ x ≠ xTmp2 ∧
                x ∉ ([1#5, 3#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5))) := by decide
          rcases cases6 rn hrn with rfl | rfl | ⟨n1, n2, n3, n4⟩
          · exact sp'
          · exact lr'
          · exact (oth' rn n1 n2).trans ((gprT rn n4).trans (regU rn n2 n1 n3)))
        above'
    exact .inl ⟨n', _, called ir st tgt.toNat, stF, t', htook, hpath,
      (runToU.trans rBody).trans (.succ stPop (.zero _)), rfl, lay, rfl, rfl,
      by simp [stF, PackedIrState.clearWins, VmState.setReg], rfl, hbF, at', hIF, above'⟩
  | compared hk pcT errT loadT leave cuT mem1 mem2 res lay hclear hload ans r0T r4T rcuT gprT mapped tables ready stack _ =>
    obtain ⟨t', stPop, err', at', mem', sp', lr', oth', above'⟩ :=
      memCall_pop_ret hwBl hszBl ext I.spAligned hsr htopS memU (pcT.trans lrU) errT loadT
        ((gprT 31#5 (by decide)).trans spU) stack
    have hans : env.answers = true := RU.mapped.leave ((Arm64Walk.read_state 8 _ u).trans leave)
    have hsh' : X64MemCall.shapeAt ir tgt.toNat = some .cmp := by rw [hk] at hsh; exact hsh
    have hcu19 : (19 : Int) ≤ st.vm.cu.toInt := by rw [hcuSub1] at cuT; omega
    have hsys : let vm2 := { (X64OpSimCall.calledVm ir st tgt.toNat).setReg 4 (st.vm.getReg 10 + 4092) with
                  cu := st.vm.cu - 5, mem := mem1, pc := tgt.toNat + 4 }
                sys SYS_SOL_MEMCMP vm2 = .cont (MemSyscalls.answer vm2 mem2) := by
      intro vm2
      refine hc hans SYS_SOL_MEMCMP (by decide) vm2 (MemSyscalls.answer vm2 mem2)
        (ans vm2 ?_ ?_ ?_ ?_ rfl ?_ ?_)
      · exact (vmState_getReg_setReg_ne _ 4 1 _ (by decide)).trans
          (vmState_getReg_setReg_ne st.vm 10 1 _ (by decide))
      · exact (vmState_getReg_setReg_ne _ 4 2 _ (by decide)).trans
          (vmState_getReg_setReg_ne st.vm 10 2 _ (by decide))
      · exact (vmState_getReg_setReg_ne _ 4 3 _ (by decide)).trans
          (vmState_getReg_setReg_ne st.vm 10 3 _ (by decide))
      · exact vmState_getReg_setReg_self _ 4 _
          (by simp [X64OpSimCall.calledVm, VmState.setReg]; omega)
      · show 0 ≤ (st.vm.cu - Int64.ofInt (5 : Nat)).toInt
        rw [int64_sub_toInt (d := 5) (by omega) (by decide)]; omega
      · show 10 ≤ (st.vm.cu - Int64.ofInt (5 : Nat)).toUInt64.toNat
        rw [int64_sub_toUInt64_toNat (d := 5) (by omega) (by decide)]; omega
    obtain ⟨nTot, gp⟩ :=
      X64MemCall.wrapper_cmp_goes hcold hsize hpc hop hsh' hbum hgap hfs hdepth hcu19 hclear hsys hload
    let stF := PackedIrState.clearWins
      { (st.vm.setReg 4 (st.vm.getReg 10 + 4092)).setReg 0 (sext32To64 res) with
        cu := st.vm.cu - 19, mem := mem2, pc := st.vm.pc + 1 }
    obtain ⟨n', htook, hpath⟩ := gpath_split_one gp (by show st.vm.pc + 1 ≠ st.vm.pc; omega) hg
    have hbF : Boundary t' stF 0 := by
      refine ⟨err', ?_, fun j => ?_⟩
      · rw [oth' 12#5 (by decide) (by decide), rcuT, regU 12#5 (by decide) (by decide) (by decide),
          hrel.2.1]
        show (st.vm.cu.toBitVec - 1#64) - 18#64 = (st.vm.cu - 19).toBitVec - 0#64
        rw [BitVec.sub_zero, BitVec.sub_sub]; rfl
      · by_cases h0 : j = 0
        · subst h0
          exact ((oth' 1#5 (by decide) (by decide)).trans r0T).trans
            (congrArg _ (vmState_getReg_setReg_self _ 0 (sext32To64 res)
              (by simp [VmState.setReg]; omega)).symm)
        · by_cases h4' : j = 4
          · subst h4'
            have hget4 : stF.vm.getReg 4 = st.vm.getReg 10 + 4092 :=
              (vmState_getReg_setReg_ne _ 0 4 _ (by decide)).trans
                (vmState_getReg_setReg_self st.vm 4 _ (show 4 < st.vm.regs.size by omega))
            exact ((oth' 5#5 (by decide) (by decide)).trans r4T).trans (congrArg _ hget4.symm)
          · have ne : ∀ k : Fin 11, k ≠ 0 → k ≠ 4 →
                sbpfGpr k.val ≠ 31#5 ∧ sbpfGpr k.val ≠ 30#5 ∧ sbpfGpr k.val ≠ xTmp2 ∧
                sbpfGpr k.val ∉ ([1#5, 5#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5)) ∧
                k.val.toUInt8 ≠ (0 : UInt8) ∧ k.val.toUInt8 ≠ (4 : UInt8) := by decide
            obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ne j h0 h4'
            rw [oth' _ a1 a2, gprT _ a4, regU _ a2 a1 a3, hrel.2.2 j]
            exact congrArg _ ((vmState_getReg_setReg_ne _ 0 _ _ a5).trans
              (vmState_getReg_setReg_ne st.vm 4 _ _ a6)).symm
    have hMF : HostMem ir.version env L stF.vm.mem fb.toNat t' :=
      HostMem.congr ⟨mapped, tables, ready⟩ I.site.wf mem'
    have hIF : MemInv ir.version arena env fixed true fb ret stF t' :=
      memCall_answered_inv I hL rfl
        ((vmState_getReg_setReg_ne _ 0 10 _ (by decide)).trans
          (vmState_getReg_setReg_ne st.vm 4 10 _ (by decide))) lay hMF
        (fun rn hrn => by
          have cases6 : ∀ x ∈ ([0#5, 29#5, 30#5, 31#5, xCallDepth, xFrameTop] : List (BitVec 5)),
              x = 31#5 ∨ x = 30#5 ∨
              (x ≠ 31#5 ∧ x ≠ 30#5 ∧ x ≠ xTmp2 ∧
                x ∉ ([1#5, 5#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5))) := by decide
          rcases cases6 rn hrn with rfl | rfl | ⟨n1, n2, n3, n4⟩
          · exact sp'
          · exact lr'
          · exact (oth' rn n1 n2).trans ((gprT rn n4).trans (regU rn n2 n1 n3)))
        above'
    exact .inl ⟨n', _, called ir st tgt.toNat, stF, t', htook, hpath,
      (runToU.trans rBody).trans (.succ stPop (.zero _)), rfl, lay, rfl, rfl,
      by simp [stF, PackedIrState.clearWins, VmState.setReg], rfl, hbF, at', hIF, above'⟩

#trjitt_verify_axioms callKeyAt_sound
#trjitt_verify_axioms emitCallDepthCheckToBuf_eq
#trjitt_verify_axioms memCall_links
#trjitt_verify_axioms refuseTail_host
#trjitt_verify_axioms memCall_answered_inv
#trjitt_verify_axioms memCall_slot_linked
#trjitt_verify_axioms stub_site
#trjitt_verify_axioms stub_refused
#trjitt_verify_axioms callKeyAt_multi3

end Trjitt.Backend.Arm64MemCallSim
