import Trjitt.Backend.Arm64CallPush

/-!
# ARM64 internal calls and returns

`call_slot` is a `callImm` slot: the callee's entry block with the caller's frame pushed on both sides,
or the call-depth stub when the guest exceeds its depth. `return_slot` is `exit` below the top level:
the shared return helper, the call site's reload of the link register, and the slot after the call.
Both keep `MemInv`, so they compose with every other slot at every call depth.
-/

namespace Trjitt.Backend.Arm64Call
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64OpSimDiv
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xCallDepth xFrameTop sbpfGpr jmpCondToArmCond)

section Host
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i j : Nat} {tgt : UInt32} {s : ArmState}

local notation "img" => applyArm64Fixups cb offs

/-- The deepest call still allowed, as the emitter computes it. -/
def maxDepth (cfg : AgaveConfig) : Nat := if cfg.maxCallDepth == 0 then 0 else cfg.maxCallDepth - 1

/-- `CMP` of the call depth, and the branch to the depth stub. -/
def depthGuard (b : CodeBuf) (cfg : AgaveConfig) (stub : UInt32) : CodeBuf :=
  emitBcondToTarget (if maxDepth cfg < 4096 then
      b.emitArm64Word (Arm64Emit.encodeCmpImm64 xCallDepth (BitVec.ofNat 12 (maxDepth cfg)))
    else (emitMovImm64ToBuf b xTmp2 (UInt64.ofNat (maxDepth cfg))).emitArm64Word (encodeCmpReg64 xCallDepth xTmp2))
    Cond.cs stub true

def depthWords (cfg : AgaveConfig) : Nat :=
  (if maxDepth cfg < 4096 then 1 else measureMovImm64Words (UInt64.ofNat (maxDepth cfg)) + 1) + 1

/-- Advance guest `r10` and the pinned frame pointer. -/
def bumpWords (b : CodeBuf) (bump : Nat) : CodeBuf :=
  if bump == 0 then b
  else if bump < 4096 then
    (b.emitArm64Word (encodeAddImm64 (gprOf 10) (gprOf 10) (BitVec.ofNat 12 bump))).emitArm64Word
      (encodeAddImm64 xFrameTop xFrameTop (BitVec.ofNat 12 bump))
  else if bump % 4096 == 0 && bump / 4096 < 4096 then
    (b.emitArm64Word (encodeAddImm64 (gprOf 10) (gprOf 10) (BitVec.ofNat 12 (bump / 4096)) 1#1)).emitArm64Word
      (encodeAddImm64 xFrameTop xFrameTop (BitVec.ofNat 12 (bump / 4096)) 1#1)
  else ((emitMovImm64ToBuf b xTmp2 (UInt64.ofNat bump)).emitArm64Word
      (encodeAddReg64 (gprOf 10) (gprOf 10) xTmp2)).emitArm64Word (encodeAddReg64 xFrameTop xFrameTop xTmp2)

def bumpLen (bump : Nat) : Nat :=
  if bump == 0 then 0 else if bump < 4096 then 2 else if bump % 4096 == 0 && bump / 4096 < 4096 then 2
  else measureMovImm64Words (UInt64.ofNat bump) + 2

theorem push_eq (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) (stub : UInt32) :
    emitCallPushToBuf b ver cfg stub = bumpWords (frameWords (depthGuard b cfg stub)) (callStackBumpBytes ver cfg) ∧
      measureCallPushWords ver cfg = depthWords cfg + 5 + bumpLen (callStackBumpBytes ver cfg) :=
  ⟨rfl, Nat.add_assoc _ _ _ |>.symm⟩

/-- A frame within a larger footprint. -/
theorem within {m m' : UInt32} {s t : ArmState} (hf : Arm64Frame defaultZoneMap m 0 s t) (h : ((m &&& m') == m) = true) :
    Arm64Frame defaultZoneMap m' 0 s t := hf.weaken h (by decide)

theorem uge (x y : BitVec 64) : evalJcc64 .ge (.ofBitVec x) (.ofBitVec y) = decide (y.toNat ≤ x.toNat) := rfl

theorem depth_host {cfg : AgaveConfig} {d : Nat} (hd : d < 2 ^ 64) (hm : cfg.maxCallDepth < 2 ^ 64)
    (hx : r (.GPR xCallDepth) s = BitVec.ofNat 64 d) (h : Here base img b i s)
    (ext : CodeBufExtends (depthGuard b cfg tgt) cb) (L : Link cb offs tgt i (depthWords cfg) j 18) :
    (maxDepth cfg ≤ d → Leaves base img s j) ∧
    (d < maxDepth cfg → ∃ m t, ((m &&& (regBit xTmp2.toNat ||| flagsBit)) == m) = true ∧
      HostRun base img m s (depthGuard b cfg tgt) (i + depthWords cfg) t) := by
  have hD : maxDepth cfg < 2 ^ 64 := by unfold maxDepth; split <;> omega
  have xd : (r (.GPR xCallDepth) s).toNat = d := by
    rw [hx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd
  unfold depthGuard depthWords at *
  have e1 := (ext_bcond _ Cond.cs tgt true (Nat.lt_of_le_of_lt ext.bytesPrefix.1 L.small)).trans ext
  have fl : ∃ m t, Keeps m (fun _ => True) ∧ ((m &&& (regBit xTmp2.toNat ||| flagsBit)) == m) = true ∧ HostRun base img m s (if maxDepth cfg < 4096 then
      b.emitArm64Word (Arm64Emit.encodeCmpImm64 xCallDepth (BitVec.ofNat 12 (maxDepth cfg)))
      else (emitMovImm64ToBuf b xTmp2 (UInt64.ofNat (maxDepth cfg))).emitArm64Word (encodeCmpReg64 xCallDepth xTmp2))
      (i + (if maxDepth cfg < 4096 then 1 else measureMovImm64Words (UInt64.ofNat (maxDepth cfg)) + 1)) t ∧
      ConditionHolds Cond.cs t = decide (maxDepth cfg ≤ d) := by
    by_cases hs : maxDepth cfg < 4096
    · simp only [hs, ↓reduceIte] at e1 ⊢
      obtain ⟨t, hr, hc⟩ := run_flag (flag_cmpImm64 (rn := xCallDepth) (BitVec.ofNat 12 (maxDepth cfg)) (cond := .ge) (by decide)) h e1
      refine ⟨_, t, keeps_flags _, by decide, hr, hc.trans ?_⟩
      rw [uge, xd]
      congr 2
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    · simp only [hs, ↓reduceIte] at e1 ⊢
      obtain ⟨t, hr, hv⟩ := run_mov (rd := xTmp2) (by decide) (UInt64.ofNat (maxDepth cfg)) h ((CodeBufExtends.emitArm64Word _ _).trans e1)
      obtain ⟨u, hr', hc⟩ := run_flag (flag_cmp64 (rn := xCallDepth) (rm := xTmp2) (by decide) (by decide) (cond := .ge) (by decide)) hr.here e1
      refine ⟨_, u, (keeps_tmp2 _).or (keeps_flags _), by decide, hr.trans hr', hc.trans ?_⟩
      rw [uge, hv, hr.frame.gpr _ (by decide), xd]
      congr 2
      exact (UInt64.toNat_ofNat').trans (Nat.mod_eq_of_lt hD)
  obtain ⟨m, t, hk, hm2, hr, hc⟩ := fl
  have site := L.sub (i' := i + (if maxDepth cfg < 4096 then 1 else measureMovImm64Words (UInt64.ofNat (maxDepth cfg)) + 1)) (len' := 1)
    (by omega) (by omega)
  obtain ⟨g1, _⟩ := run_bstub (cc := Cond.cs) (by unfold RealCond; decide) hr.here ext site
  rw [hc] at g1
  refine ⟨fun hle => leaves_after hr hk (g1 (decide_eq_true hle)), fun hlt => ?_⟩
  have hj := run_bcond (cond := Cond.cs) true (by decide) (by decide) hr.here ext site
  rw [hc, decide_eq_false (by omega), ite_eq_right (by decide)] at hj
  have hle := ext.bytesPrefix.1
  rw [emitBcondToTarget_size] at hle
  obtain ⟨u, hu⟩ := fall hj (hr.here.wf.emitFixupWord (encodeBcond Cond.cs 0#19) tgt fixupBcond19 (Nat.lt_of_le_of_lt (by omega) L.small)) (by
    have := hr.here.pos
    simp only [emitFixupWord_size, measureBcondWords, ↓reduceIte] at this ⊢; omega)
  have hf := within (hr.trans hu).frame (mask_or hm2 (by decide))
  exact ⟨_, u, by decide, (hr.trans hu).run, hf, hu.here⟩

theorem word_addShift {rd : BitVec 5} (hrd : rd ≠ 31#5) (imm : BitVec 12) :
    WordSpec (encodeAddImm64 rd rd imm 1#1) rd (fun s => r (.GPR rd) s + (BitVec.zeroExtend 64 imm <<< 12)) := by
  refine .of_gprOuter hrd fun addr s he hp hf => ?_
  rw [stepi_ext_eq_stepi_of_decode he hp hf (decode_encodeAddImm64 rd rd imm 1#1) ⟨trivial, trivial⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
  exact Arm64IsaLemmas.stepi_encodeAddImm64_sh1 s addr rd rd imm hrd he hp hf

theorem bump_host {bump : Nat} (hb : bump < 2 ^ 64) (h : Here base img b i s) (ext : CodeBufExtends (bumpWords b bump) cb) :
    ∃ m t, HostRun base img m s (bumpWords b bump) (i + bumpLen bump) t ∧
      r (.GPR (sbpfGpr 10)) t = r (.GPR (sbpfGpr 10)) s + BitVec.ofNat 64 bump ∧
      r (.GPR xFrameTop) t = r (.GPR xFrameTop) s + BitVec.ofNat 64 bump ∧
      ∀ rn, rn ≠ sbpfGpr 10 → rn ≠ xFrameTop → rn ≠ xTmp2 → r (.GPR rn) t = r (.GPR rn) s := by
  have two : ∀ {op1 op2 : BitVec 32} {f1 f2 : ArmState → BitVec 64} {b0 : CodeBuf} {i0 : Nat} {u : ArmState} (v : BitVec 64),
      WordSpec op1 (sbpfGpr 10) f1 → WordSpec op2 xFrameTop f2 → Here base img b0 i0 u →
      CodeBufExtends ((b0.emitArm64Word op1).emitArm64Word op2) cb →
      f1 u = r (.GPR (sbpfGpr 10)) u + v →
      (∀ w, r (.GPR xFrameTop) w = r (.GPR xFrameTop) u → r (.GPR xTmp2) w = r (.GPR xTmp2) u → f2 w = r (.GPR xFrameTop) u + v) →
      ∃ m t, HostRun base img m u ((b0.emitArm64Word op1).emitArm64Word op2) (i0 + 2) t ∧
        r (.GPR (sbpfGpr 10)) t = r (.GPR (sbpfGpr 10)) u + v ∧ r (.GPR xFrameTop) t = r (.GPR xFrameTop) u + v ∧
        ∀ rn, rn ≠ sbpfGpr 10 → rn ≠ xFrameTop → r (.GPR rn) t = r (.GPR rn) u := by
    intro op1 op2 f1 f2 b0 i0 u v s1 s2 h0 e v1 v2
    obtain ⟨t1, h1, x1⟩ := run_word s1 h0 ((CodeBufExtends.emitArm64Word _ _).trans e)
    obtain ⟨t2, h2, x2⟩ := run_word s2 h1.here e
    exact ⟨_, t2, h1.trans h2, (h2.frame.gpr _ (by decide)).trans (x1.trans v1),
      x2.trans (v2 t1 (h1.frame.gpr _ (by decide)) (h1.frame.gpr _ (by decide))), fun rn n1 n2 =>
      (h2.frame.gpr rn (spares_regBit (Ne.symm n2))).trans (h1.frame.gpr rn (spares_regBit (Ne.symm n1)))⟩
  unfold bumpWords at ext ⊢
  unfold bumpLen
  by_cases c0 : (bump == 0) = true
  · simp only [c0, ↓reduceIte] at ext ⊢
    have : bump = 0 := by simpa using c0
    subst this
    exact ⟨0, s, .refl h, by simp, by simp, fun _ _ _ _ => rfl⟩
  simp only [c0, ↓reduceIte, Bool.false_eq_true] at ext ⊢
  by_cases c1 : bump < 4096
  · simp only [c1, ↓reduceIte] at ext ⊢
    have e : BitVec.zeroExtend 64 (BitVec.ofNat 12 bump) = BitVec.ofNat 64 bump := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    obtain ⟨m, t, a, b', c, d⟩ := two (BitVec.ofNat 64 bump)
      (.of_step fun a => stepSpec_addImm64 _ a (gprOf 10) (gprOf 10) (BitVec.ofNat 12 bump) (by decide))
      (.of_step fun a => stepSpec_addImm64 _ a xFrameTop xFrameTop (BitVec.ofNat 12 bump) (by decide)) h ext
      (by rw [e]; rfl) (fun w hw _ => by rw [e, hw])
    exact ⟨m, t, a, b', c, fun rn n1 n2 _ => d rn n1 n2⟩
  simp only [c1, ↓reduceIte] at ext ⊢
  by_cases c2 : (bump % 4096 == 0 && decide (bump / 4096 < 4096)) = true
  · simp only [c2, ↓reduceIte] at ext ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c2
    have e : BitVec.zeroExtend 64 (BitVec.ofNat 12 (bump / 4096)) <<< 12 = BitVec.ofNat 64 bump := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq]
      omega
    obtain ⟨m, t, a, b', c, d⟩ := two (BitVec.ofNat 64 bump)
      (word_addShift (rd := gprOf 10) (by decide) (BitVec.ofNat 12 (bump / 4096)))
      (word_addShift (rd := xFrameTop) (by decide) (BitVec.ofNat 12 (bump / 4096))) h ext
      (by rw [e]; rfl) (fun w hw _ => by rw [e, hw])
    exact ⟨m, t, a, b', c, fun rn n1 n2 _ => d rn n1 n2⟩
  · simp only [c2, ↓reduceIte, Bool.false_eq_true] at ext ⊢
    obtain ⟨t0, h0, v0⟩ := run_mov (rd := xTmp2) (by decide) (UInt64.ofNat bump) h
      (((CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _)).trans ext)
    have e : (UInt64.ofNat bump).toBitVec = BitVec.ofNat 64 bump := rfl
    obtain ⟨m, t, a, b', c, d⟩ := two (BitVec.ofNat 64 bump)
      (.of_step fun a => stepSpec_addReg64 _ a (gprOf 10) (gprOf 10) xTmp2 (by decide) (by decide) (by decide))
      (.of_step fun a => stepSpec_addReg64 _ a xFrameTop xFrameTop xTmp2 (by decide) (by decide) (by decide)) h0.here ext
      (by rw [v0]; rfl) (fun w hw hx => by rw [hx, v0, hw, e])
    refine ⟨_, t, h0.trans (Nat.add_assoc i _ 2 ▸ a), b'.trans (congrArg (· + _) (h0.frame.gpr _ (by decide))),
      c.trans (congrArg (· + _) (h0.frame.gpr _ (by decide))), fun rn n1 n2 n3 =>
        (d rn n1 n2).trans (h0.frame.gpr rn (spares_regBit (Ne.symm n3)))⟩

theorem Pushed.congr {s s1 u u1 : ArmState} (h : Pushed s1 u1) (hm : s1.mem = s.mem) (hu : u.mem = u1.mem)
    (hr : ∀ rn ∈ ([sbpfGpr 6, sbpfGpr 7, sbpfGpr 8, sbpfGpr 9, sbpfGpr 10, xFrameTop, 30#5, 31#5] : List (BitVec 5)),
      r (.GPR rn) s1 = r (.GPR rn) s) : Pushed s u := by
  have rd : ∀ (n : Nat) (a : BitVec 64), read_mem_bytes n a u = read_mem_bytes n a u1 := read_mem_bytes_of_mem_eq hu
  have h31 := hr 31#5 (by simp)
  obtain ⟨m, a6, a7, a8, a9, a10, at', al⟩ := h
  rw [h31] at m a6 a7 a8 a9 a10 at' al
  exact ⟨fun a ha => (congrFun hu a).trans ((m a ha).trans (congrFun hm a)),
    (rd _ _).trans (a6.trans (hr _ (by simp))), (rd _ _).trans (a7.trans (hr _ (by simp))),
    (rd _ _).trans (a8.trans (hr _ (by simp))), (rd _ _).trans (a9.trans (hr _ (by simp))),
    (rd _ _).trans (a10.trans (hr _ (by simp))), (rd _ _).trans (at'.trans (hr _ (by simp))),
    (rd _ _).trans (al.trans (hr _ (by simp)))⟩

/-- What the pushed frame leaves behind: the caller's frame on the native stack and the callee's depth,
    `r10` and frame pointer. -/
structure Entered (bump : Nat) (s t : ArmState) : Prop where
  err    : r .ERR t = .None
  pushed : Pushed s t
  sp     : r (.GPR 31#5) t = r (.GPR 31#5) s - 64#64
  depth  : r (.GPR xCallDepth) t = r (.GPR xCallDepth) s + 1#64
  r10    : r (.GPR (sbpfGpr 10)) t = r (.GPR (sbpfGpr 10)) s + BitVec.ofNat 64 bump
  top    : r (.GPR xFrameTop) t = r (.GPR xFrameTop) s + BitVec.ofNat 64 bump
  other  : ∀ rn, rn ≠ 31#5 → rn ≠ xCallDepth → rn ≠ sbpfGpr 10 → rn ≠ xFrameTop → rn ≠ xTmp2 → r (.GPR rn) t = r (.GPR rn) s

theorem frame_exts {ver : Version} {cfg : AgaveConfig} (e : CodeBufExtends (emitCallFrameToBuf b ver cfg) cb) :
    CodeBufExtends (bumpWords (frameWords b) (callStackBumpBytes ver cfg)) cb ∧
      CodeBufExtends (frameWords b) cb ∧ CodeBufExtends b cb := by
  have eb : CodeBufExtends (bumpWords (frameWords b) (callStackBumpBytes ver cfg)) cb := e
  have ef : CodeBufExtends (frameWords b) cb := by
    refine CodeBufExtends.trans ?_ eb
    unfold bumpWords
    split
    · exact .refl _
    split
    · exact (CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _)
    split
    · exact (CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _)
    · exact (ext_mov _ _ _).trans ((CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _))
  refine ⟨eb, ef, CodeBufExtends.trans ?_ ef⟩
  unfold frameWords
  exact ((((CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _)).trans
    (CodeBufExtends.emitArm64Word _ _)).trans (CodeBufExtends.emitArm64Word _ _)).trans (CodeBufExtends.emitArm64Word _ _)

theorem push_exts {ver : Version} {cfg : AgaveConfig} (e : CodeBufExtends (emitCallPushToBuf b ver cfg tgt) cb) :
    CodeBufExtends (bumpWords (frameWords (depthGuard b cfg tgt)) (callStackBumpBytes ver cfg)) cb ∧
      CodeBufExtends (frameWords (depthGuard b cfg tgt)) cb ∧ CodeBufExtends (depthGuard b cfg tgt) cb :=
  frame_exts (b := depthGuard b cfg tgt) (ver := ver) (cfg := cfg) e

/-- The frame push after a successful depth test, shared with indirect calls. -/
theorem frame_push_host {ver : Version} {cfg : AgaveConfig}
    (hbump : callStackBumpBytes ver cfg < 2 ^ 64)
    (hsp : CheckSPAlignment s) (room : 64 ≤ (r (.GPR 31#5) s).toNat) (h : Here base img b i s)
    (ext : CodeBufExtends (emitCallFrameToBuf b ver cfg) cb) :
    ∃ k t, StepN arm64HostMachine k s t ∧
      Here base img (emitCallFrameToBuf b ver cfg) (i + measureCallFrameWords ver cfg) t ∧
      Entered (callStackBumpBytes ver cfg) s t := by
  obtain ⟨eb, ef, -⟩ := frame_exts ext
  obtain ⟨k2, t2, st2, h2, P2, sp2, dp2, o2⟩ := frame_host h ef hsp room
  obtain ⟨m3, t3, h3, x3, y3, o3⟩ := bump_host hbump h2 eb
  obtain ⟨k3, rn3⟩ := h3.run
  refine ⟨_, t3, st2.trans rn3, ?_, h3.here.err, P2.congr rfl h3.frame.mem_eq_of_pure (fun _ _ => rfl),
    h3.frame.sp.trans sp2, ?_, ?_, ?_, fun rn a1 a2 a3 a4 a5 => ?_⟩
  · change Here base img _ (i + (5 + bumpLen (callStackBumpBytes ver cfg))) t3
    rw [← Nat.add_assoc]
    exact h3.here
  · rw [o3 _ (by decide) (by decide) (by decide), dp2]
  · rw [x3, o2 _ (by decide) (by decide)]
  · rw [y3, o2 _ (by decide) (by decide)]
  · rw [o3 rn a3 a4 a5, o2 rn a1 a2]

/-- **The call sequence up to the branch**, below the depth limit. -/
theorem push_host {ver : Version} {cfg : AgaveConfig} {d : Nat} (hd : d < 2 ^ 64) (hm : cfg.maxCallDepth < 2 ^ 64)
    (hbump : callStackBumpBytes ver cfg < 2 ^ 64) (hx : r (.GPR xCallDepth) s = BitVec.ofNat 64 d) (hlt : d < maxDepth cfg)
    (hsp : CheckSPAlignment s) (room : 64 ≤ (r (.GPR 31#5) s).toNat) (h : Here base img b i s)
    (ext : CodeBufExtends (emitCallPushToBuf b ver cfg tgt) cb) (L : Link cb offs tgt i (measureCallPushWords ver cfg) j 18) :
    ∃ k t, StepN arm64HostMachine k s t ∧
      Here base img (emitCallPushToBuf b ver cfg tgt) (i + measureCallPushWords ver cfg) t ∧ Entered (callStackBumpBytes ver cfg) s t := by
  have pw := (push_eq b ver cfg tgt).2
  have eg := (push_exts ext).2.2
  obtain ⟨m1, t1, hk1, h1⟩ := (depth_host hd hm hx h eg (L.sub (Nat.le_refl _) (by omega))).2 hlt
  have f1 := within h1.frame hk1
  have r1 : ∀ rn, rn ≠ xTmp2 → rn ≠ 31#5 → r (.GPR rn) t1 = r (.GPR rn) s := by
    intro rn n1 n2
    have key : ∀ f : Fin 32, BitVec.ofFin f ≠ xTmp2 → BitVec.ofFin f ≠ 31#5 →
        (((regBit xTmp2.toNat ||| flagsBit) &&& regBit f.val) == 0) = true := by decide
    exact f1.gpr rn (key rn.toFin n1 n2)
  have sp1 : r (.GPR 31#5) t1 = r (.GPR 31#5) s := h1.frame.sp
  have ext' : CodeBufExtends (emitCallFrameToBuf (depthGuard b cfg tgt) ver cfg) cb := ext
  obtain ⟨k2, t2, st2, h2, E⟩ := frame_push_host hbump (CheckSPAlignment_of_r_sp_eq sp1 hsp)
    (by rw [sp1]; exact room) h1.here ext'
  obtain ⟨k1, rn1⟩ := h1.run
  refine ⟨_, t2, rn1.trans st2, ?_, E.err, E.pushed.congr h1.frame.mem_eq_of_pure rfl ?_,
    ?_, ?_, ?_, ?_, fun rn a1 a2 a3 a4 a5 => ?_⟩
  · rw [Nat.add_assoc] at h2
    exact h2
  · intro rn hrn
    have key : ∀ rn ∈ ([sbpfGpr 6, sbpfGpr 7, sbpfGpr 8, sbpfGpr 9, sbpfGpr 10, xFrameTop, 30#5, 31#5] : List (BitVec 5)),
        rn = 31#5 ∨ (rn ≠ xTmp2 ∧ rn ≠ 31#5) := by decide
    rcases key rn hrn with rfl | ⟨n1, n2⟩
    · exact sp1
    · exact r1 rn n1 n2
  · rw [E.sp, sp1]
  · rw [E.depth, r1 _ (by decide) (by decide)]
  · rw [E.r10, r1 _ (by decide) (by decide)]
  · rw [E.top, r1 _ (by decide) (by decide)]
  · rw [E.other rn a1 a2 a3 a4 a5, r1 rn a5 a1]

end Host

/-! ## The call -/

theorem bump_bv (ver : Version) (cfg : AgaveConfig) :
    (callFrameBump ver cfg).toBitVec = BitVec.ofNat 64 (callStackBumpBytes ver cfg) := by
  unfold callFrameBump callStackBumpBytes
  split
  · rfl
  · split <;> rfl

theorem hostFrameTop_add (arena : NativeArena) (fixed : Bool) (x v : UInt64) :
    hostFrameTop arena fixed (x + v) = hostFrameTop arena fixed x + v.toBitVec := by
  unfold hostFrameTop
  rw [UInt64.toBitVec_add]
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

/-- The guest frame a call at `st` pushes. -/
def callerFrame (st : PackedIrState) (retPc : Nat) : CallFrame :=
  { savedR6 := st.vm.getReg 6, savedR7 := st.vm.getReg 7, savedR8 := st.vm.getReg 8,
    savedR9 := st.vm.getReg 9, savedR10 := st.vm.getReg 10, returnPc := retPc }

/-- The guest state at the callee's first slot. A `callx` into the middle of a block starts `cold`. -/
def called (ir : PackedIrProg) (st : PackedIrState) (tgt : Nat) (cold : Bool := false) : PackedIrState :=
  PackedIrState.clearWins
    { ({ st.vm with cu := st.vm.cu - 1 } : VmState).setReg 10 (st.vm.getReg 10 + callFrameBump ir.version ir.cfg) with
      frames := st.vm.frames.push (callerFrame st (st.vm.pc + 1)), pc := tgt } cold

theorem called_size (vm : VmState) (x : UInt64) : (vm.setReg 10 x).regs.size = vm.regs.size := by simp [VmState.setReg]

theorem maxDepth_le {cfg : AgaveConfig} {d : Nat} : maxDepth cfg ≤ d ↔ d + 1 ≥ cfg.maxCallDepth := by
  unfold maxDepth
  split
  · rename_i h; simp only [beq_iff_eq] at h; omega
  · rename_i h; simp only [beq_iff_eq] at h; omega

section Slot
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i n : Nat} {s : ArmState}
  {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {emv : EmitEnv}
  {arena : NativeArena} {env : HostEnv} {fixed : Bool} {fb : BitVec 64} {ret : Stk}

local notation "img" => applyArm64Fixups cb offs

/-- **The callee's first state**, from the caller's invariant, the pushed frame and a branch that left the
    return address in `x30`. -/
theorem called_inv {u t : ArmState} {tgt : Nat} {cold : Bool} (I : MemInv ver arena env fixed true fb ret st s)
    (hver : ver = ir.version) (hrel : Boundary s st (n + 1)) (hsize : 11 ≤ st.vm.regs.size)
    (ho : ret.out st.vm.frames.size = false) (room : env.stack.base.toNat + 192 + ret.off (st.vm.frames.size + 1) ≤ fb.toNat)
    (E : Entered (callStackBumpBytes ir.version ir.cfg) s u) (herr : r .ERR t = .None) (hmem : t.mem = u.mem)
    (hreg : ∀ rn, rn ≠ 30#5 → r (.GPR rn) t = r (.GPR rn) u) (hlink : r (.GPR 30#5) t = ret.site (st.vm.pc + 1)) :
    Boundary t (called ir st tgt cold) n ∧ MemInv ver arena env fixed true fb ret (called ir st tgt cold) t := by
  subst hver
  have r10' : r (.GPR (sbpfGpr 10)) t = (st.vm.getReg 10 + callFrameBump ir.version ir.cfg).toBitVec := by
    have h0 : r (.GPR (sbpfGpr 10)) s = (st.vm.getReg 10).toBitVec := hrel.2.2 10
    rw [hreg _ (by decide), E.r10, h0, UInt64.toBitVec_add, bump_bv]
  have get10 : (called ir st tgt cold).vm.getReg 10 = st.vm.getReg 10 + callFrameBump ir.version ir.cfg :=
    vmState_getReg_setReg_self _ 10 _ (by show 10 < st.vm.regs.size; omega)
  refine ⟨⟨herr, ?_, fun j => ?_⟩, ?_⟩
  · rw [hreg _ (by decide), E.other _ (by decide) (by decide) (by decide) (by decide) (by decide), hrel.2.1]
    exact cu_refund_step st.vm.cu n
  · by_cases h10 : j = 10
    · subst h10
      exact r10'.trans (congrArg _ get10.symm)
    · have ne : ∀ k : Fin 11, k ≠ 10 → sbpfGpr k.val ≠ 30#5 ∧ sbpfGpr k.val ≠ sbpfGpr 10 ∧ sbpfGpr k.val ≠ xFrameTop ∧
          sbpfGpr k.val ≠ xTmp2 ∧ sbpfGpr k.val ≠ 31#5 ∧ sbpfGpr k.val ≠ xCallDepth ∧ (10 : UInt8) ≠ k.val.toUInt8 := by decide
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ne j h10
      rw [hreg _ a1, E.other _ a5 a6 a2 a3 a4, hrel.2.2 j]
      exact congrArg _ (vmState_getReg_setReg_ne _ 10 _ _ (Ne.symm a7)).symm
  · have hsp := I.stackRoom
    have e1 : ret.span st.vm.frames.size = 64 := by unfold Stk.span; rw [ho]; rfl
    refine memInv_push I (cf := callerFrame st (st.vm.pc + 1)) ((E.pushed.congr rfl hmem (fun _ _ => rfl)).framed ho (by omega))
      (fun h => by rw [ho] at h; cases h) hrel.2.2 ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl room ?_ ?_ ?_ ?_ ?_
      (hlink.trans (by unfold Stk.addr; rw [ho]; rfl))
    · exact (hreg _ (by decide)).trans (E.other _ (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact (hreg _ (by decide)).trans (E.other _ (by decide) (by decide) (by decide) (by decide) (by decide))
    · rw [e1]; exact (hreg _ (by decide)).trans E.sp
    · exact (hreg _ (by decide)).trans E.depth
    · rw [hreg _ (by decide), E.top, I.inv.top, get10, hostFrameTop_add, bump_bv]

theorem guest_call {tgt : UInt32} (hop : ir.getSlot st.vm.pc = .callImm tgt)
    (hvalid : (decide (tgt.toNat ≥ ir.numSlots) || ir.getSlot tgt.toNat == .empty) = false)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) :
    stepPackedIr ir sys st = if st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth then
      .halt .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } else .cont (called ir st tgt.toNat) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hvalid, Bool.false_eq_true, ↓reduceIte, IrOpView.slotSpan, Bool.false_and]
  rfl

/-- **The `callImm` slot**, at every call depth and for every version and configuration. The stub and
    the callee are where their targets resolve to. -/
theorem call_slot {tgt : UInt32} (hop : ir.getSlot st.vm.pc = .callImm tgt)
    (hvalid : (decide (tgt.toNat ≥ ir.numSlots) || ir.getSlot tgt.toNat == .empty) = false)
    (hinv : emv.isInvalidCallImm tgt = false) (hmc : emv.memCallStubOf st.vm.pc = none)
    (hver : emv.ver = ir.version) (hcfg : emv.cfg = ir.cfg)
    (hmax : ir.cfg.maxCallDepth < 2 ^ 64) (hbump : callStackBumpBytes ir.version ir.cfg < 2 ^ 64)
    (hsize : 11 ≤ st.vm.regs.size) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.callImm tgt)) cb)
    (hat : AtWord base img i s) {jd jt : Nat}
    (Ld : Link cb offs (emv.callDepthStubOf st.vm.pc) i (measureCallPushWords ir.version ir.cfg) jd 18)
    (Lt : Link cb offs (emv.pcToBlockId tgt.toNat) (i + measureCallPushWords ir.version ir.cfg) 1 jt 25)
    (I : MemInv ir.version arena env fixed true fb ret st s)
    -- the native stack has room for the deepest call, and `ret` names the word after this `BL`
    (ho : ret.out st.vm.frames.size = false) (deep : env.stack.base.toNat + 192 + 80 * ir.cfg.maxCallDepth ≤ fb.toNat)
    (hret : ret.site (st.vm.pc + 1) = wordAddr base (i + measureCallPushWords ir.version ir.cfg + 1)) :
    (stepPackedIr ir sys st = .cont (called ir st tgt.toNat) ∧ ∃ k t, StepN arm64HostMachine k s t ∧
        Boundary t (called ir st tgt.toNat) n ∧ AtWord base img jt t ∧
        MemInv ir.version arena env fixed true fb ret (called ir st tgt.toNat) t ∧ ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat ≤ x.toNat → t.mem x = s.mem x) ∨
      TrapStep base img ir sys st s .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } n jd := by
  have here : Here base img b i s := ⟨hrel.1, hw, hsz, hat⟩
  have hg := guest_call (sys := sys) hop hvalid hcu hpc hcold
  have hroom := I.room
  have hf := fb.isLt
  have hdep := I.inv.depth rfl
  have hoff := (ret.off_bound (st.vm.frames.size + 1)).2
  have hoffl := (ret.off_bound st.vm.frames.size).1
  simp only [emitOpToBuf, hinv, hmc, Bool.false_eq_true, ↓reduceIte, hver, hcfg] at ext
  have e2 := (CodeBufExtends.emitArm64Word _ _).trans ext
  have sz1 : (emitCallPushToBuf b ir.version ir.cfg (emv.callDepthStubOf st.vm.pc)).bytes.size =
      4 * (i + measureCallPushWords ir.version ir.cfg) := by rw [emitCallPushToBuf_size, hsz]; omega
  have small := Lt.small
  have e1 := (CodeBufExtends.emitFixupWord _ (encodeBl 0#26) (emv.pcToBlockId tgt.toNat) fixupBl26
    (Nat.lt_of_le_of_lt (by have := e2.bytesPrefix.1; rw [emitBlToTarget_size] at this; omega) small)).trans e2
  have pw := (push_eq b ir.version ir.cfg (emv.callDepthStubOf st.vm.pc)).2
  by_cases hdeep : st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth
  · rw [ite_eq_left hdeep] at hg
    obtain ⟨m, hk, k, t, hr, hf', ha⟩ := (depth_host (d := st.vm.frames.size) (by omega) hmax hdep here (push_exts e1).2.2
      (Ld.sub (Nat.le_refl _) (by omega))).1 (maxDepth_le.mpr hdeep)
    refine .inr ⟨hg, k, t, hr, boundary_of_frame hrel hf' rfl hk.1 (fun j => ?_), ha, quietFrame hf' hk.2.2 rfl⟩
    rw [hf'.gpr (sbpfGpr j.val) (hk.2.1 j.val j.isLt trivial), hrel.2.2 j]; rfl
  rw [ite_eq_right hdeep] at hg
  refine .inl ⟨hg, ?_⟩
  obtain ⟨k1, u, r1, hu, E⟩ := push_host (d := st.vm.frames.size) (by omega) hmax hbump hdep
    (by have := (not_congr (maxDepth_le (cfg := ir.cfg) (d := st.vm.frames.size))).mpr hdeep; omega) I.spAligned
    (by have := I.stackRoom; omega) here e1 Ld
  have site := Lt.site hu (by rw [sz1]; have := e2.bytesPrefix.1; rw [emitBlToTarget_size, sz1] at this; omega)
    (Nat.le_refl _) (by omega)
  obtain ⟨f4, p4, l4⟩ := (Arm64CoreSpecs.stepSpec_bl_patched defaultZoneMap base _ _ jt site.lo site.hi).sound u hu.err
    ⟨hu.at'.2, fetch_fixup site e2 hu.at'.1⟩
  have st4 := stepN_arm64HostMachine_of_runSteps 1 u
  generalize runSteps stepi_arm64_ext 1 u = t4 at f4 p4 l4 st4
  obtain ⟨hb4, I4⟩ := called_inv (tgt := tgt.toNat) (cold := false) I rfl hrel hsize ho (by omega) E f4.err f4.mem_eq_of_pure
    (fun rn hn => f4.gpr rn (regBit_disj_of_ne (a := 30#5) (b := rn) (Ne.symm hn))) (l4.trans hret.symm)
  exact ⟨_, t4, r1.trans st4, hb4, ⟨loadedArm64_of_program_eq hu.at'.1 f4.prog, p4⟩, I4,
    fun x hx => (congrFun f4.mem_eq_of_pure x).trans (E.pushed.mem x (.inr hx))⟩

/-! ## The return -/

/-- `STP Xa, XZR, [SP, #-16]!`. -/
theorem pushzr {a : BitVec 5} {i : Nat} (ha : a ≠ 31#5) (hsp : CheckSPAlignment s)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hf : fetch_inst (wordAddr base i) s = some (encodeStp64Pre a 31#5 31#5 (BitVec.ofInt 7 (-2)))) :
    ∃ u, arm64HostMachine.step s u ∧ r .PC u = wordAddr base (i + 1) ∧ r .ERR u = .None ∧ u.program = s.program ∧
      r (.GPR 31#5) u = r (.GPR 31#5) s - 16#64 ∧ (∀ rn, rn ≠ 31#5 → r (.GPR rn) u = r (.GPR rn) s) ∧
      u.mem = (write_mem_bytes 16 (r (.GPR 31#5) s - 16#64) ((0#64 ++ r (.GPR a) s).cast (by decide)) s).mem := by
  have himm : r (.GPR 31#5) s + (BitVec.signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3) = r (.GPR 31#5) s - 16#64 := by
    rw [show (BitVec.signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3 : BitVec 64) = -16#64 by decide, ← BitVec.sub_eq_add_neg]
  have h : stepi_arm64_ext s = w .PC (wordAddr base i + 4#64) (w (.GPR 31#5) (r (.GPR 31#5) s - 16#64)
      (write_mem_bytes 16 (r (.GPR 31#5) s - 16#64) ((0#64 ++ r (.GPR a) s).cast (by decide)) s)) := by
    rw [stepi_arm64_ext_eq_of_fetch_decode s _ _ _ herr hpc hf (decode_encodeStp64Pre a 31#5 31#5 (BitVec.ofInt 7 (-2)))]
    simp [exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, exec_inst,
      LDST.exec_reg_pair_pre_indexed, LDST.exec_reg_pair_common, LDST.reg_pair_constrain_unpredictable,
      LDST.reg_pair_operation, ldst_read, read_gpr_zr, read_gpr, write_gpr, ha, hsp, read_pc, hpc, write_pc,
      show ¬lsb 2#2 0 = 1#1 by decide]
    rw [← himm]
    rfl'
  refine ⟨_, h.symm, r_of_w_same.trans (wordAddr_succ _ _), ?_, ?_, ?_, fun rn hn => ?_, ?_⟩
  · simp [r_of_w_different, r_of_write_mem_bytes, herr]
  · simp only [w_program, write_mem_bytes_program]
  · rw [r_of_w_different (by decide), r_of_w_same]
  · rw [r_of_w_different (by simp), r_of_w_different (by simp [hn]), r_of_write_mem_bytes]
  · rw [ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]

/-- `LDP Xa, XZR, [SP], #16`. -/
theorem popzr {a : BitVec 5} {j : Nat} {t : ArmState} (ha : a ≠ 31#5) (hsp : CheckSPAlignment t)
    (hpc : r .PC t = wordAddr base j) (herr : r .ERR t = .None)
    (hf : fetch_inst (wordAddr base j) t = some (encodeLdp64Post a 31#5 31#5 2#7)) :
    ∃ u, arm64HostMachine.step t u ∧ r .PC u = wordAddr base (j + 1) ∧ r .ERR u = .None ∧ u.program = t.program ∧
      u.mem = t.mem ∧ r (.GPR 31#5) u = r (.GPR 31#5) t + 16#64 ∧
      r (.GPR a) u = extractLsb' 0 64 (read_mem_bytes 16 (r (.GPR 31#5) t) t) ∧
      ∀ rn, rn ≠ 31#5 → rn ≠ a → r (.GPR rn) u = r (.GPR rn) t := by
  have h : stepi_arm64_ext t = w .PC (wordAddr base j + 4#64) (w (.GPR 31#5) (r (.GPR 31#5) t + 16#64)
      (w (.GPR a) (extractLsb' 0 64 (read_mem_bytes 16 (r (.GPR 31#5) t) t)) t)) := by
    rw [stepi_arm64_ext_eq_of_fetch_decode t _ _ _ herr hpc hf (decode_encodeLdp64Post a 31#5 31#5 2#7)]
    simp [exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, exec_inst,
      LDST.exec_reg_pair_post_indexed, LDST.exec_reg_pair_common, LDST.reg_pair_constrain_unpredictable,
      LDST.reg_pair_operation, ldst_write, read_gpr, write_gpr, write_gpr_zr, ha, hsp, read_pc, hpc, write_pc,
      show lsb 2#2 0 = 0#1 by decide]
  refine ⟨_, h.symm, r_of_w_same.trans (wordAddr_succ _ _), ?_, ?_, ?_, ?_, ?_, fun rn h1 h2 => ?_⟩
  · simp [r_of_w_different, herr]
  · simp only [w_program]
  · simp only [ArmState.mem_w_eq_mem]
  · rw [r_of_w_different (by decide), r_of_w_same]
  · rw [r_of_w_different (by simp), r_of_w_different (by simp [ha]), r_of_w_same]
  · rw [r_of_w_different (by simp), r_of_w_different (by simp [h1]), r_of_w_different (by simp [h2])]

/-- Where the shared return helper puts things, entered at `s` with the innermost frame at the stack
    pointer. -/
structure Unwound (s t : ArmState) : Prop where
  pc  : r .PC t = r (.GPR 30#5) s
  err : r .ERR t = .None
  program : t.program = s.program
  mem : t.mem = s.mem
  sp  : r (.GPR 31#5) t = r (.GPR 31#5) s + 48#64
  dep : r (.GPR xCallDepth) t = r (.GPR xCallDepth) s - 1#64
  r6  : r (.GPR (sbpfGpr 6)) t = read_mem_bytes 8 (r (.GPR 31#5) s) s
  r7  : r (.GPR (sbpfGpr 7)) t = read_mem_bytes 8 (r (.GPR 31#5) s + 8#64) s
  r8  : r (.GPR (sbpfGpr 8)) t = read_mem_bytes 8 (r (.GPR 31#5) s + 16#64) s
  r9  : r (.GPR (sbpfGpr 9)) t = read_mem_bytes 8 (r (.GPR 31#5) s + 24#64) s
  r10 : r (.GPR (sbpfGpr 10)) t = read_mem_bytes 8 (r (.GPR 31#5) s + 32#64) s
  top : r (.GPR xFrameTop) t = read_mem_bytes 8 (r (.GPR 31#5) s + 40#64) s
  other : ∀ rn, rn ∉ ([31#5, xCallDepth, sbpfGpr 6, sbpfGpr 7, sbpfGpr 8, sbpfGpr 9, sbpfGpr 10, xFrameTop] : List (BitVec 5)) →
    r (.GPR rn) t = r (.GPR rn) s

theorem halves (s : ArmState) (a : BitVec 64) :
    extractLsb' 0 64 (read_mem_bytes 16 a s) = read_mem_bytes 8 a s ∧
    extractLsb' 64 64 (read_mem_bytes 16 a s) = read_mem_bytes 8 (a + 8#64) s := by
  rw [read_state, read_state, read_state]
  have h0 := read_half s.mem a 0 (.inl rfl)
  rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
  exact ⟨h0.symm, (read_half s.mem a 8 (.inr rfl)).symm⟩

/-- **The shared return helper.** -/
theorem calleeRet_host (h : Here base img b i s) (ext : CodeBufExtends (emitCalleeRetHelperToBuf b) cb)
    (hsp : CheckSPAlignment s) : ∃ k t, StepN arm64HostMachine k s t ∧ Unwound s t := by
  unfold emitCalleeRetHelperToBuf at ext
  dsimp only at ext
  have e4 := (CodeBufExtends.emitArm64Word _ _).trans ext
  have e3 := (CodeBufExtends.emitArm64Word _ _).trans e4
  have e2 := (CodeBufExtends.emitArm64Word _ _).trans e3
  have e1 := (CodeBufExtends.emitArm64Word _ _).trans e2
  obtain ⟨t1, h1, v1⟩ := run_word (.of_step fun a => stepSpec_subImm64 _ a xCallDepth xCallDepth 1#12 (by decide)) h e1
  have al1 : CheckSPAlignment t1 := CheckSPAlignment_of_r_sp_eq h1.frame.sp hsp
  obtain ⟨f2, p2, a2, b2⟩ := (stepSpec_ldp64Signed defaultZoneMap (wordAddr base (i + 1)) (gprOf 10) xFrameTop 31#5 4#7
    (by decide) (by decide) (by decide)).sound t1 h1.here.err
    ⟨h1.here.at'.2, fetch_emitted_word h1.here.wf h1.here.pos e2 h1.here.at'.1, fun _ => al1⟩
  generalize ht2 : runSteps stepi_arm64_ext 1 t1 = t2 at f2 p2 a2 b2
  have s2 : StepN arm64HostMachine 1 t1 t2 := ht2 ▸ stepN_arm64HostMachine_of_runSteps 1 t1
  have h2 := next h1.here (encodeLdp64Signed (gprOf 10) xFrameTop 31#5 4#7) f2.err f2.prog (p2.trans (wordAddr_succ _ _))
  have al2 : CheckSPAlignment t2 := CheckSPAlignment_of_r_sp_eq f2.sp al1
  obtain ⟨f3, p3, a3, b3⟩ := (stepSpec_ldp64Signed defaultZoneMap (wordAddr base (i + 1 + 1)) (gprOf 8) (gprOf 9) 31#5 2#7
    (by decide) (by decide) (by decide)).sound t2 h2.err
    ⟨h2.at'.2, fetch_emitted_word h2.wf h2.pos e3 h2.at'.1, fun _ => al2⟩
  generalize ht3 : runSteps stepi_arm64_ext 1 t2 = t3 at f3 p3 a3 b3
  have s3 : StepN arm64HostMachine 1 t2 t3 := ht3 ▸ stepN_arm64HostMachine_of_runSteps 1 t2
  have h3 := next h2 (encodeLdp64Signed (gprOf 8) (gprOf 9) 31#5 2#7) f3.err f3.prog (p3.trans (wordAddr_succ _ _))
  have hs4 := stepi_ext_encodeLdp64Post_sp t3 _ (gprOf 6) (gprOf 7) 6#7 (by decide) (by decide) (by decide)
    (CheckSPAlignment_of_r_sp_eq f3.sp al2) h3.err h3.at'.2 (fetch_emitted_word h3.wf h3.pos e4 h3.at'.1)
  dsimp only at hs4
  generalize ht4 : stepi_arm64_ext t3 = t4 at hs4
  have s4 : arm64HostMachine.step t3 t4 := ht4.symm
  have p4 : r .PC t4 = wordAddr base (i + 1 + 1 + 1 + 1) := by rw [hs4, r_of_w_same, wordAddr_succ]
  have er4 : r .ERR t4 = .None := by rw [hs4]; simp [r_of_w_different, h3.err]
  have g4 : t4.program = t3.program := by rw [hs4]; simp only [w_program]
  have m4 : t4.mem = t3.mem := by rw [hs4]; simp only [ArmState.mem_w_eq_mem]
  have sp4 : r (.GPR 31#5) t4 = r (.GPR 31#5) t3 + 48#64 := by
    rw [hs4, r_of_w_different (by decide), r_of_w_same]; rfl
  have a4 : r (.GPR (gprOf 6)) t4 = extractLsb' 0 64 (read_mem_bytes 16 (r (.GPR 31#5) t3) t3) := by
    rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]
  have b4 : r (.GPR (gprOf 7)) t4 = extractLsb' 64 64 (read_mem_bytes 16 (r (.GPR 31#5) t3) t3) := by
    rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]
  have o4 : ∀ rn, rn ≠ 31#5 → rn ≠ gprOf 6 → rn ≠ gprOf 7 → r (.GPR rn) t4 = r (.GPR rn) t3 := fun rn n1 n2 n3 => by
    rw [hs4, r_of_w_different (by simp), r_of_w_different (by simp [n1]), r_of_w_different (by simp [n3]),
      r_of_w_different (by simp [n2])]
  have h4 := next h3 (encodeLdp64Post (gprOf 6) (gprOf 7) 31#5 6#7) er4 g4 p4
  obtain ⟨f5, p5⟩ := (stepSpec_ret defaultZoneMap (wordAddr base (i + 1 + 1 + 1 + 1)) 30#5).sound t4 er4
    ⟨p4, fetch_emitted_word h4.wf h4.pos ext h4.at'.1⟩
  generalize ht5 : runSteps stepi_arm64_ext 1 t4 = t5 at f5 p5
  have s5 : StepN arm64HostMachine 1 t4 t5 := ht5 ▸ stepN_arm64HostMachine_of_runSteps 1 t4
  obtain ⟨k1, r1⟩ := h1.run
  have all5 : ∀ rn, r (.GPR rn) t5 = r (.GPR rn) t4 := fun rn => f5.gpr rn (by simp)
  have sp3 : r (.GPR 31#5) t3 = r (.GPR 31#5) s := f3.sp.trans (f2.sp.trans h1.frame.sp)
  have rd1 : ∀ n a, read_mem_bytes n a t1 = read_mem_bytes n a s := read_mem_bytes_of_mem_eq h1.frame.mem_eq_of_pure
  have rd2 : ∀ n a, read_mem_bytes n a t2 = read_mem_bytes n a s := fun n a =>
    (read_mem_bytes_of_mem_eq f2.mem_eq_of_pure n a).trans (rd1 n a)
  have rd3 : ∀ n a, read_mem_bytes n a t3 = read_mem_bytes n a s := fun n a =>
    (read_mem_bytes_of_mem_eq f3.mem_eq_of_pure n a).trans (rd2 n a)
  have o3 : ∀ rn, rn ≠ xCallDepth → rn ≠ gprOf 10 → rn ≠ xFrameTop → rn ≠ gprOf 8 → rn ≠ gprOf 9 →
      r (.GPR rn) t3 = r (.GPR rn) s := fun rn n1 n2 n3 n4 n5 =>
    (f3.gpr rn (spares_or (spares_regBit (Ne.symm n4)) (spares_regBit (Ne.symm n5)))).trans
      ((f2.gpr rn (spares_or (spares_regBit (Ne.symm n2)) (spares_regBit (Ne.symm n3)))).trans
        (h1.frame.gpr rn (spares_regBit (Ne.symm n1))))
  have e32 : (BitVec.signExtend 64 4#7 <<< 3 : BitVec 64) = 32#64 := by decide
  have e16 : (BitVec.signExtend 64 2#7 <<< 3 : BitVec 64) = 16#64 := by decide
  rw [f2.sp.symm.trans (f2.sp.trans h1.frame.sp), e32, rd1] at a2 b2
  rw [f2.sp.trans h1.frame.sp, e16, rd2] at a3 b3
  rw [sp3, rd3] at a4 b4
  refine ⟨_, t5, (((r1.trans s2).trans s3).trans (.succ s4 (.zero _))).trans s5, ⟨?_, f5.err, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [p5, o4 _ (by decide) (by decide) (by decide), o3 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [f5.prog, g4, f3.prog, f2.prog, h1.frame.prog]
  · rw [f5.mem_eq_of_pure, m4, f3.mem_eq_of_pure, f2.mem_eq_of_pure, h1.frame.mem_eq_of_pure]
  · rw [all5, sp4, sp3]
  · rw [all5, o4 _ (by decide) (by decide) (by decide), f3.gpr _ (by decide), f2.gpr _ (by decide), v1]; rfl
  · exact (all5 _).trans (a4.trans (halves _ _).1)
  · exact (all5 _).trans (b4.trans (halves _ _).2)
  · exact (all5 _).trans ((o4 _ (by decide) (by decide) (by decide)).trans (a3.trans (halves _ _).1))
  · exact (all5 _).trans ((o4 _ (by decide) (by decide) (by decide)).trans (b3.trans ((halves _ _).2.trans (by
      rw [BitVec.add_assoc]; rfl))))
  · exact (all5 _).trans ((o4 _ (by decide) (by decide) (by decide)).trans ((f3.gpr _ (by decide)).trans (a2.trans (halves _ _).1)))
  · exact (all5 _).trans ((o4 _ (by decide) (by decide) (by decide)).trans ((f3.gpr _ (by decide)).trans (b2.trans ((halves _ _).2.trans (by
      rw [BitVec.add_assoc]; rfl)))))
  · intro rn hrn
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hrn
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hrn
    rw [all5, o4 rn n1 n3 n4, o3 rn n2 n7 n8 n5 n6]

/-- The guest state after a return to the frame `cf`. -/
def returned (st : PackedIrState) (cf : CallFrame) : PackedIrState :=
  PackedIrState.clearWins
    { ((((({ st.vm with cu := st.vm.cu - 1 } : VmState).setReg 6 cf.savedR6).setReg 7 cf.savedR7).setReg 8 cf.savedR8).setReg 9
        cf.savedR9).setReg 10 cf.savedR10 with frames := st.vm.frames.pop, pc := cf.returnPc } false

theorem guest_exit (hop : ir.getSlot st.vm.pc = .exit) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) :
    stepPackedIr ir sys st = if st.vm.frames.size > 0 then .cont (returned st st.vm.frames.back!)
      else .halt .ok { st.vm with cu := st.vm.cu - 1 } := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, Bool.false_and]
  rfl

theorem regs_set {vm : VmState} (h : 11 ≤ vm.regs.size) (a b c d e : UInt64) :
    let v := ((((vm.setReg 6 a).setReg 7 b).setReg 8 c).setReg 9 d).setReg 10 e
    v.getReg 6 = a ∧ v.getReg 7 = b ∧ v.getReg 8 = c ∧ v.getReg 9 = d ∧ v.getReg 10 = e ∧
      ∀ k : Fin 11, k.val < 6 → v.getReg k.val.toUInt8 = vm.getReg k.val.toUInt8 := by
  intro v
  have sz : ∀ (vm : VmState) (r : Reg) (x : UInt64), (vm.setReg r x).regs.size = vm.regs.size := fun vm r x => by
    simp [VmState.setReg]
  have ne := fun (vm : VmState) (r r' : Reg) (x : UInt64) (h : r' ≠ r) => vmState_getReg_setReg_ne vm r r' x h
  refine ⟨?_, ?_, ?_, ?_, ?_, fun k hk => ?_⟩
  · exact (ne _ 10 6 _ (by decide)).trans ((ne _ 9 6 _ (by decide)).trans ((ne _ 8 6 _ (by decide)).trans
      ((ne _ 7 6 _ (by decide)).trans (vmState_getReg_setReg_self _ 6 _ (by show 6 < _; omega)))))
  · exact (ne _ 10 7 _ (by decide)).trans ((ne _ 9 7 _ (by decide)).trans ((ne _ 8 7 _ (by decide)).trans
      (vmState_getReg_setReg_self _ 7 _ (by rw [sz]; show 7 < _; omega))))
  · exact (ne _ 10 8 _ (by decide)).trans ((ne _ 9 8 _ (by decide)).trans
      (vmState_getReg_setReg_self _ 8 _ (by rw [sz, sz]; show 8 < _; omega)))
  · exact (ne _ 10 9 _ (by decide)).trans (vmState_getReg_setReg_self _ 9 _ (by rw [sz, sz, sz]; show 9 < _; omega))
  · exact vmState_getReg_setReg_self _ 10 _ (by rw [sz, sz, sz, sz]; show 10 < _; omega)
  · have key : ∀ k : Fin 11, k.val < 6 → k.val.toUInt8 ≠ 10 ∧ k.val.toUInt8 ≠ 9 ∧ k.val.toUInt8 ≠ 8 ∧ k.val.toUInt8 ≠ 7 ∧
        k.val.toUInt8 ≠ 6 := by decide
    obtain ⟨a1, a2, a3, a4, a5⟩ := key k hk
    exact (ne _ 10 _ _ a1).trans ((ne _ 9 _ _ a2).trans ((ne _ 8 _ _ a3).trans ((ne _ 7 _ _ a4).trans (ne _ 6 _ _ a5))))

theorem returned_regs (st : PackedIrState) (cf : CallFrame) (h : 11 ≤ st.vm.regs.size) :
    (returned st cf).vm.getReg 6 = cf.savedR6 ∧ (returned st cf).vm.getReg 7 = cf.savedR7 ∧
    (returned st cf).vm.getReg 8 = cf.savedR8 ∧ (returned st cf).vm.getReg 9 = cf.savedR9 ∧
    (returned st cf).vm.getReg 10 = cf.savedR10 ∧
    ∀ k : Fin 11, k.val < 6 → (returned st cf).vm.getReg k.val.toUInt8 = st.vm.getReg k.val.toUInt8 :=
  regs_set (vm := { st.vm with cu := st.vm.cu - 1 }) h cf.savedR6 cf.savedR7 cf.savedR8 cf.savedR9 cf.savedR10

/-- **`exit` inside a call**, up to the return address: the host runs the shared return helper. -/
theorem exit_unwinds {j : Nat} {bh : CodeBuf} (hcalls : emv.hasInternalCalls = true) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc .exit) cb)
    (hat : AtWord base img i s) (I : MemInv ir.version arena env fixed true fb ret st s) (hdeep : 0 < st.vm.frames.size)
    -- the shared helper is at word `j`
    (Lh : Link cb offs emv.helperCalleeRet (i + 1) 1 j 25) (wh : CodeBufFixupsWf bh) (ph : bh.bytes.size = 4 * j)
    (xh : CodeBufExtends (emitCalleeRetHelperToBuf bh) cb) : ∃ k t, StepN arm64HostMachine k s t ∧ Unwound s t := by
  obtain ⟨n', hn⟩ : ∃ n', st.vm.frames.size = n' + 1 := ⟨st.vm.frames.size - 1, by omega⟩
  have hroom := I.room
  have hf := fb.isLt
  have hb := (ret.off_bound st.vm.frames.size).1
  have here : Here base img b i s := ⟨hrel.1, hw, hsz, hat⟩
  simp only [emitOpToBuf, hcalls, ↓reduceIte] at ext
  have small := Lh.small
  have pre : ∀ (b' : CodeBuf) (t : UInt32), CodeBufExtends (emitBToTarget b' t) cb → CodeBufExtends b' cb := fun b' t e =>
    (CodeBufExtends.emitFixupWord b' (encodeB 0#26) t fixupB26 (Nat.lt_of_le_of_lt (by
      have := e.bytesPrefix.1; rw [emitBToTarget_size] at this; omega) small)).trans e
  have eB := (ext_mov _ _ _).trans ((CodeBufExtends.emitArm64Word _ _).trans (pre _ _ ext))
  have eC := pre _ _ eB
  -- the depth is not zero, so the host leaves for the helper
  have dne : r (.GPR xCallDepth) s ≠ 0#64 := by
    rw [I.inv.depth rfl, hn]
    intro h0
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega
  obtain ⟨t1, h1⟩ := (Arm64FaultPath.run_cbzSkip (rt := xCallDepth) (by decide) 2 (by decide) here eC).2 dne
  obtain ⟨k2, t2, r2, f2, a2⟩ := run_b h1.here eB Lh
  have h2 : Here base img bh j t2 := ⟨f2.err, wh, ph, a2⟩
  have same : ∀ rn, r (.GPR rn) t2 = r (.GPR rn) s := fun rn =>
    (f2.gpr rn (by simp)).trans (h1.frame.gpr rn (by simp))
  have mem2 : t2.mem = s.mem := f2.mem_eq_of_pure.trans h1.frame.mem_eq_of_pure
  have rd2 : ∀ n a, read_mem_bytes n a t2 = read_mem_bytes n a s := read_mem_bytes_of_mem_eq mem2
  obtain ⟨k3, t3, r3, U⟩ := calleeRet_host h2 xh (CheckSPAlignment_of_r_sp_eq (same _) I.spAligned)
  obtain ⟨k1, r1⟩ := h1.run
  have u6 := U.r6; have u7 := U.r7; have u8 := U.r8; have u9 := U.r9; have u10 := U.r10; have utop := U.top
  rw [same, rd2] at u6 u7 u8 u9 u10 utop
  exact ⟨_, t3, (r1.trans r2).trans r3, ⟨U.pc.trans (same _), U.err, U.program.trans (f2.prog.trans h1.frame.prog), U.mem.trans mem2,
    U.sp.trans (by rw [same]), U.dep.trans (by rw [same]), u6, u7, u8, u9, u10, utop, fun rn h => (U.other rn h).trans (same rn)⟩⟩

/-- **Behind the return helper**: the reload the call site left there, and the caller's state. -/
theorem return_tail {t3 : ArmState} {R : Nat} (hsize : 11 ≤ st.vm.regs.size) (hrel : Boundary s st (n + 1)) (code : CodeBuf.LoadedArm64 s base img)
    (I : MemInv ir.version arena env fixed true fb ret st s) (hdeep : 0 < st.vm.frames.size) (U : Unwound s t3)
    (ho : ret.out (st.vm.frames.size - 1) = false) (hret : ret.site st.vm.frames.back!.returnPc = wordAddr base R)
    (hpop : fetch_inst (wordAddr base R) s = some (encodeLdp64Post 30#5 31#5 31#5 2#7)) :
    ∃ k t, StepN arm64HostMachine k t3 t ∧ Boundary t (returned st st.vm.frames.back!) n ∧ AtWord base img (R + 1) t ∧
      MemInv ir.version arena env fixed true fb ret (returned st st.vm.frames.back!) t ∧ t.mem = s.mem := by
  obtain ⟨n', hn⟩ : ∃ n', st.vm.frames.size = n' + 1 := ⟨st.vm.frames.size - 1, by omega⟩
  have hroom := I.room
  have hf := fb.isLt
  have back : st.vm.frames.back! = st.vm.frames[n']'(by omega) := by
    simp [Array.back!, hn]
  generalize st.vm.frames.back! = cf at *
  -- the frame at the stack pointer is the innermost one
  rw [hn, Nat.add_sub_cancel] at ho
  have e1 : ret.span n' = 64 := by unfold Stk.span; rw [ho]; rfl
  have e2 : ret.linkAt n' = 48 := by unfold Stk.linkAt; rw [ho]; rfl
  have spF : r (.GPR 31#5) s = frameAt ret fb n' := by rw [I.inv.sp, hn]; rfl
  have Fs := I.inv.chain.saved n' (by omega)
  rw [← back] at Fs
  have lk := I.inv.chain.link n' (by omega)
  rw [ite_eq_left hn.symm, ← back, show ret.addr n' = ret.site from by unfold Stk.addr; rw [ho]; rfl] at lk
  have pc3 : r .PC t3 = wordAddr base R := by rw [U.pc, lk, hret]
  have pr3 : t3.program = s.program := U.program
  have sp3 : r (.GPR 31#5) t3 = frameAt ret fb n' + 48#64 := by rw [U.sp, spF]
  have al3 : CheckSPAlignment t3 := by
    exact aligned_sub s I.spAligned t3 3 (by rw [U.sp]; rfl)
  obtain ⟨t4, s4, p4, e4, g4, m4, sp4, l4, o4⟩ := popzr (a := 30#5) (by decide) al3 pc3 U.err (by
    unfold fetch_inst at hpop ⊢; rw [pr3]; exact hpop)
  obtain ⟨q6, q7, q8, q9, q10, qlo⟩ := returned_regs st cf hsize
  have m3 : t3.mem = s.mem := U.mem
  have keep : ∀ rn, rn ∉ ([31#5, xCallDepth, sbpfGpr 6, sbpfGpr 7, sbpfGpr 8, sbpfGpr 9, sbpfGpr 10, xFrameTop] : List (BitVec 5)) →
      rn ≠ 30#5 → rn ≠ 31#5 → r (.GPR rn) t4 = r (.GPR rn) s := fun rn h1 h2 h3 =>
    (o4 rn h3 h2).trans (U.other rn h1)
  have rest : ∀ rn, rn ≠ 31#5 → rn ≠ 30#5 → r (.GPR rn) t4 = r (.GPR rn) t3 := o4
  have u6 := U.r6; have u7 := U.r7; have u8 := U.r8; have u9 := U.r9; have u10 := U.r10; have utop := U.top
  rw [spF] at u6 u7 u8 u9 u10 utop
  refine ⟨_, t4, StepN.succ s4 (.zero _), ⟨e4, ?_, fun k => ?_⟩,
    ⟨loadedArm64_of_program_eq code (g4.trans pr3), p4⟩, ?_, m4.trans m3⟩
  · rw [keep xCu (by decide) (by decide) (by decide), hrel.2.1]
    exact cu_refund_step st.vm.cu n
  · have cases11 : k.val < 6 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by revert k; decide
    rcases cases11 with h | rfl | rfl | rfl | rfl | rfl
    · have key : ∀ k : Fin 11, k.val < 6 → sbpfGpr k.val ∉ ([31#5, xCallDepth, sbpfGpr 6, sbpfGpr 7, sbpfGpr 8, sbpfGpr 9,
          sbpfGpr 10, xFrameTop] : List (BitVec 5)) ∧ sbpfGpr k.val ≠ 30#5 ∧ sbpfGpr k.val ≠ 31#5 := by decide
      obtain ⟨a1, a2, a3⟩ := key k h
      exact (keep _ a1 a2 a3).trans ((hrel.2.2 k).trans (by rw [qlo k h]))
    · exact (rest _ (by decide) (by decide)).trans (u6.trans (Fs.r6.trans (by
        show _ = (VmState.getReg (returned st cf).vm 6).toBitVec
        rw [q6])))
    · exact (rest _ (by decide) (by decide)).trans (u7.trans (Fs.r7.trans (by
        show _ = (VmState.getReg (returned st cf).vm 7).toBitVec
        rw [q7])))
    · exact (rest _ (by decide) (by decide)).trans (u8.trans (Fs.r8.trans (by
        show _ = (VmState.getReg (returned st cf).vm 8).toBitVec
        rw [q8])))
    · exact (rest _ (by decide) (by decide)).trans (u9.trans (Fs.r9.trans (by
        show _ = (VmState.getReg (returned st cf).vm 9).toBitVec
        rw [q9])))
    · exact (rest _ (by decide) (by decide)).trans (u10.trans (Fs.r10.trans (by
        show _ = (VmState.getReg (returned st cf).vm 10).toBitVec
        rw [q10])))
  · refine memInv_pop I (n := n') hn (m4.trans m3) rfl rfl (keep _ (by decide) (by decide) (by decide))
      (keep _ (by decide) (by decide) (by decide)) ?_ ?_ ?_ ?_
    · rw [sp4, U.sp, e1, BitVec.add_assoc]; rfl
    · rw [rest _ (by decide) (by decide), U.dep]
    · rw [rest _ (by decide) (by decide), utop, q10]; exact Fs.top
    · rw [l4, sp3, (halves _ _).1, read_mem_bytes_of_mem_eq m3, e2]

/-- **`exit` inside a call.** The guest resumes after the call it returns to; the host runs the shared
    return helper and the reload the call site left behind, and stands at the word of that slot. -/
theorem return_slot {j R : Nat} {bh : CodeBuf} (hop : ir.getSlot st.vm.pc = .exit) (hcalls : emv.hasInternalCalls = true)
    (hsize : 11 ≤ st.vm.regs.size) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc .exit) cb)
    (hat : AtWord base img i s) (I : MemInv ir.version arena env fixed true fb ret st s)
    (hdeep : 0 < st.vm.frames.size)
    -- the shared helper is at word `j`
    (Lh : Link cb offs emv.helperCalleeRet (i + 1) 1 j 25) (wh : CodeBufFixupsWf bh) (ph : bh.bytes.size = 4 * j)
    (xh : CodeBufExtends (emitCalleeRetHelperToBuf bh) cb)
    -- the reload behind the call returned to is at word `R`
    (ho : ret.out (st.vm.frames.size - 1) = false) (hret : ret.site st.vm.frames.back!.returnPc = wordAddr base R)
    (hpop : fetch_inst (wordAddr base R) s = some (encodeLdp64Post 30#5 31#5 31#5 2#7)) :
    stepPackedIr ir sys st = .cont (returned st st.vm.frames.back!) ∧ ∃ k t, StepN arm64HostMachine k s t ∧
      Boundary t (returned st st.vm.frames.back!) n ∧ AtWord base img (R + 1) t ∧
      MemInv ir.version arena env fixed true fb ret (returned st st.vm.frames.back!) t ∧ t.mem = s.mem := by
  have hg := guest_exit (sys := sys) hop hcu hpc hcold
  rw [ite_eq_left hdeep] at hg
  obtain ⟨kU, t3, rU, U⟩ := exit_unwinds hcalls hrel hw hsz ext hat I hdeep Lh wh ph xh
  obtain ⟨k, t, r1, h1, h2, h3, h4⟩ := return_tail hsize hrel hat.1 I hdeep U ho hret hpop
  exact ⟨hg, _, t, rU.trans r1, h1, h2, h3, h4⟩

/-- **A top-level `exit`** ends at the C caller with exit code `ok`, and memory outside the context as the guest left it. -/
theorem exit_ends {ctx sp ra : BitVec 64} {bCom bOk : CodeBuf} {iOk iCom : Nat} {epCommon : UInt32}
    (hop : ir.getSlot st.vm.pc = .exit) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st 1) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc .exit) cb) (hat : AtWord base img i s)
    (htop : st.vm.frames.size = 0) (hdep : emv.hasInternalCalls = true → r (.GPR xCallDepth) s = 0#64)
    (Lok : Link cb offs emv.epOk i (measureOpWords emv st.vm.pc .exit) iOk 25)
    (wok : CodeBufFixupsWf bOk) (pok : bOk.bytes.size = 4 * iOk) (xok : CodeBufExtends (emitEpEntry epCommon bOk .ok) cb)
    (Lc : Link cb offs epCommon iOk 3 iCom 25) (E : Arm64FaultPath.Epilogue bCom cb iCom)
    (hc : r (.GPR xCtx) s = ctx) (hf : r (.GPR 29#5) s = fb) (C : Arm64FaultPath.Caller ctx sp ra fb s.mem) :
    stepPackedIr ir sys st = .halt .ok { st.vm with cu := st.vm.cu - 1 } ∧ ∃ k t, StepN arm64HostMachine k s t ∧
      haltRel ctx sp ra .ok { st.vm with cu := st.vm.cu - 1 } t ∧ Arm64FaultPath.EndKept ctx s.mem t := by
  have hg := guest_exit (sys := sys) hop hcu hpc hcold
  rw [ite_eq_right (by omega)] at hg
  refine ⟨hg, ?_⟩
  have here : Here base img b i s := ⟨hrel.1, hw, hsz, hat⟩
  have h1 := C.ctxHi
  have small := Lok.small
  have pre : ∀ (b' : CodeBuf) (t : UInt32), CodeBufExtends (emitBToTarget b' t) cb → CodeBufExtends b' cb := fun b' t e =>
    (CodeBufExtends.emitFixupWord b' (encodeB 0#26) t fixupB26 (Nat.lt_of_le_of_lt (by
      have := e.bytesPrefix.1; rw [emitBToTarget_size] at this; omega) small)).trans e
  -- past the test of the call depth
  have start : ∃ (b0 : CodeBuf) (i0 : Nat) (t0 : ArmState), HostRun base img 0 s b0 i0 t0 ∧
      CodeBufExtends (emitBToTarget ((emitMovImm64ToBuf b0 xTmp1 (UInt64.ofNat st.vm.pc)).emitArm64Word
        (encodeStr64 xTmp1 xCtx 24#12)) emv.epOk) cb ∧ i ≤ i0 ∧
      i0 + measureMovImm64Words (UInt64.ofNat st.vm.pc) + 2 = i + measureOpWords emv st.vm.pc .exit := by
    cases hcalls : emv.hasInternalCalls
    · simp only [emitOpToBuf, hcalls, Bool.false_eq_true, ↓reduceIte] at ext
      exact ⟨b, i, s, .refl here, ext, Nat.le_refl _, by simp only [measureOpWords, hcalls, Bool.false_eq_true, ↓reduceIte]; omega⟩
    · simp only [emitOpToBuf, hcalls, ↓reduceIte] at ext
      have eB := (ext_mov _ _ _).trans ((CodeBufExtends.emitArm64Word _ _).trans (pre _ _ ext))
      have eC := pre _ _ eB
      have hj := (Arm64FaultPath.run_cbzSkip (rt := xCallDepth) (by decide) 2 (by decide) here eC).1 (hdep hcalls)
      obtain ⟨t0, h0⟩ := fall hj ((hw.emitArm64Word (encodeCbz64 xCallDepth 2#19)).emitFixupWord (encodeB 0#26)
        emv.helperCalleeRet fixupB26 (Nat.lt_of_le_of_lt eC.bytesPrefix.1 small)) (by
          simp only [emitArm64Word_size, emitFixupWord_size, hsz]; omega)
      exact ⟨_, i + 2, t0, h0, ext, by omega, by simp only [measureOpWords, hcalls, ↓reduceIte]; omega⟩
  obtain ⟨b0, i0, t0, h0, e0, hi0, hlen⟩ := start
  have e2 := pre _ _ e0
  obtain ⟨t1, h1', v1⟩ := run_mov (rd := xTmp1) (by decide) (UInt64.ofNat st.vm.pc) h0.here ((CodeBufExtends.emitArm64Word _ _).trans e2)
  have w1 := ((Walk.start here).pure h0).pure h1'
  have c1 : r (.GPR xCtx) t1 = ctx := (w1.gpr _ (by unfold Spares; decide)).trans hc
  obtain ⟨t2, w2, o2⟩ := w1.str64 24#12 (by decide) (by decide) e2 (a := ctx + 192#64) (v := BitVec.ofNat 64 st.vm.pc)
    (by rw [c1]; rfl) v1
  obtain ⟨u, ⟨k, hk⟩, ha, he, hgpr, hm⟩ := w2.jumps (run_b w2.here e0 (Lok.sub (by omega) (by omega)))
  have key : ∀ j : Fin 11, Spares (0 ||| 0 ||| regBit xTmp1.toNat ||| 0) (sbpfGpr j.val) := by unfold Spares; decide
  have s192 : (ctx + 192#64).toNat = ctx.toNat + 192 := add_nat (i := 192) (by omega)
  obtain ⟨k', t, hk', hh, kept⟩ := Arm64FaultPath.entry_ends (vm := { st.vm with cu := st.vm.cu - 1 }) E
    (⟨he, wok, pok, ha⟩ : Here base img bOk iOk u) xok Lc
    ⟨he, by rw [hgpr xCu (by unfold Spares; decide), hrel.2.1]; exact cu_refund_step st.vm.cu 0,
      fun j => (hgpr _ (key j)).trans (hrel.2.2 j)⟩
    ((hgpr _ (by unfold Spares; decide)).trans hc) ((hgpr _ (by unfold Spares; decide)).trans hf)
    (by rw [hm]; exact C.write (d := 192) (by omega) _)
    (by rw [hm]; exact read_same (by omega) (by omega))
  refine ⟨_, t, hk.trans hk', hh, fun a n ha h => ?_⟩
  rw [kept a n ha h, hm]
  exact read_apart ha (by omega) (by omega)

theorem exit_slot {ctx sp ra : BitVec 64} {bCom bOk : CodeBuf} {iOk iCom : Nat} {epCommon : UInt32}
    (hop : ir.getSlot st.vm.pc = .exit) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st 1) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc .exit) cb) (hat : AtWord base img i s)
    (htop : st.vm.frames.size = 0) (hdep : emv.hasInternalCalls = true → r (.GPR xCallDepth) s = 0#64)
    (Lok : Link cb offs emv.epOk i (measureOpWords emv st.vm.pc .exit) iOk 25)
    (wok : CodeBufFixupsWf bOk) (pok : bOk.bytes.size = 4 * iOk) (xok : CodeBufExtends (emitEpEntry epCommon bOk .ok) cb)
    (Lc : Link cb offs epCommon iOk 3 iCom 25) (E : Arm64FaultPath.Epilogue bCom cb iCom)
    (hc : r (.GPR xCtx) s = ctx) (hf : r (.GPR 29#5) s = fb) (C : Arm64FaultPath.Caller ctx sp ra fb s.mem) :
    stepPackedIr ir sys st = .halt .ok { st.vm with cu := st.vm.cu - 1 } ∧ ∃ k t, StepN arm64HostMachine k s t ∧
      haltRel ctx sp ra .ok { st.vm with cu := st.vm.cu - 1 } t := by
  obtain ⟨h0, k, t, h1, h2, -⟩ := exit_ends (sys := sys) hop hcu hpc hcold hrel hw hsz ext hat htop hdep Lok wok pok xok Lc E hc hf C
  exact ⟨h0, k, t, h1, h2⟩

end Slot

#trjitt_verify_axioms depth_host
#trjitt_verify_axioms bump_host
#trjitt_verify_axioms frame_push_host
#trjitt_verify_axioms push_host
#trjitt_verify_axioms called_inv
#trjitt_verify_axioms call_slot
#trjitt_verify_axioms pushzr
#trjitt_verify_axioms popzr
#trjitt_verify_axioms calleeRet_host
#trjitt_verify_axioms exit_unwinds
#trjitt_verify_axioms return_tail
#trjitt_verify_axioms return_slot
#trjitt_verify_axioms exit_ends

end Trjitt.Backend.Arm64Call
