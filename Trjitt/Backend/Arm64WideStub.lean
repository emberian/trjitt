import Trjitt.Backend.Arm64Live

/-!
# The stub of a trap in a block that costs 65,536 units or more

The fault table has 16 bits for the refund. A block of more units is rare but legal, a straight line of 65,536 instructions is one, and its
traps get a stub that refunds the units and fills in the context by itself (`emitFaultStubToBuf`). `Stopped.wide` runs it back to the C
caller.
-/

namespace Trjitt.Backend.Arm64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Walk
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 sbpfGpr)

set_option autoImplicit false

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {base sp ra fb : BitVec 64}

/-- What a walk to an epilogue entry has to keep and to have written. -/
structure Homeward (env : HostEnv) (sp ra fb : BitVec 64) (vm : VmState) (M : Memory) (v : ArmState) : Prop where
  cu     : r (.GPR xCu) v = vm.cu.toBitVec
  regs   : ∀ j : Fin 11, r (.GPR (sbpfGpr j.val)) v = (vm.getReg j.val.toUInt8).toBitVec
  ctx    : r (.GPR xCtx) v = env.ctx
  fp     : r (.GPR 29#5) v = fb
  caller : Caller env.ctx sp ra fb M
  pc     : Memory.read_bytes 8 (env.ctx + 192#64) M = BitVec.ofNat 64 vm.pc

theorem Homeward.write {vm : VmState} {M : Memory} {v u : ArmState} (h : Homeward env sp ra fb vm M v) {d n : Nat} (hd : 200 ≤ d) (hn : d + n ≤ 0x118) (x : BitVec (n * 8))
    (hr : ∀ rn, r (.GPR rn) u = r (.GPR rn) v) : Homeward env sp ra fb vm (Memory.write_bytes n (env.ctx + BitVec.ofNat 64 d) x M) u := by
  have h1 := h.caller.ctxHi
  have e2 : (env.ctx + 192#64).toNat = env.ctx.toNat + 192 := add_toNat (i := 192) (by omega)
  refine ⟨(hr _).trans h.cu, fun j => (hr _).trans (h.regs j), (hr _).trans h.ctx, (hr _).trans h.fp, h.caller.write hn x, ?_⟩
  by_cases h0 : n = 0
  · subst h0; exact h.pc
  · have e1 : (env.ctx + BitVec.ofNat 64 d).toNat = env.ctx.toNat + d := add_toNat (by omega)
    rw [read_apart (by omega) (by omega) (by omega)]; exact h.pc

theorem Homeward.keep {vm : VmState} {M : Memory} {v u : ArmState} (h : Homeward env sp ra fb vm M v)
    (hr : ∀ rn, rn ≠ xTmp1 → r (.GPR rn) u = r (.GPR rn) v) : Homeward env sp ra fb vm M u :=
  ⟨(hr _ (by decide)).trans h.cu, fun j => (hr _ (Arm64IsaLemmas.sbpfGpr_ne_xTmp1 j.isLt)).trans (h.regs j), (hr _ (by decide)).trans h.ctx, (hr _ (by decide)).trans h.fp,
    h.caller, h.pc⟩

/-- An epilogue entry's branch to the common epilogue. -/
theorem entry_link (R : relocOk (fin ir plan).1 (fin ir plan).2 = true) {b : CodeBuf} {q : Nat} {code : ExitCode} (z : b.bytes.size = 4 * q)
    (x : CodeBufExtends (emitEpEntry (fid plan 14) b code) (fin ir plan).1) : Link (fin ir plan).1 (fin ir plan).2 (fid plan 14) q 3 (fidWord ir plan 14) 25 := by
  unfold emitEpEntry at x
  refine relocOk_link (op := encodeB 0#26) (kind := fixupB26) (q := q + 2) R x rfl ?_ (by omega) (by omega) (by decide)
  simp only [emitArm64Word_size, z]; omega

/-- **An epilogue entry** in front of the host leads back to the C caller. -/
theorem Homeward.enter (R : relocOk (fin ir plan).1 (fin ir plan).2 = true) {bCom : CodeBuf} (E : Epilogue bCom (fin ir plan).1 (fidWord ir plan 14))
    {vm : VmState} {M : Memory} {t v : ArmState} {b : CodeBuf} {i : Nat} {m : UInt32} (h : Homeward env sp ra fb vm M v) (W : Walk base (image ir plan) t m M b i v) {code : ExitCode}
    (x : CodeBufExtends (emitEpEntry (fid plan 14) b code) (fin ir plan).1) : ∃ n u, StepN arm64HostMachine n t u ∧ haltRel env.ctx sp ra code vm u := by
  obtain ⟨n0, h0⟩ := W.run
  obtain ⟨n1, w, h1, hh⟩ := entry_halt (vm := vm) E W.here x (entry_link R W.here.pos x)
    ⟨W.here.err, by rw [h.cu]; exact (BitVec.sub_zero _).symm, h.regs⟩ h.ctx h.fp (by rw [W.mem]; exact h.caller) (by rw [W.mem]; exact h.pc)
  exact ⟨_, w, h0.trans h1, hh⟩

/-- **By way of an epilogue entry back to the C caller.** -/
theorem Homeward.leave (F : Fits ir plan) (R : relocOk (fin ir plan).1 (fin ir plan).2 = true) {bCom : CodeBuf} (E : Epilogue bCom (fin ir plan).1 (fidWord ir plan 14))
    {vm : VmState} {M : Memory} {t v : ArmState} {b : CodeBuf} {i : Nat} {m : UInt32} (W : Walk base (image ir plan) t m M b i v) (h : Homeward env sp ra fb vm M v) {code : ExitCode} {k : UInt32}
    (P : Placed ir plan k (fun b => emitEpEntry (fid plan 14) b code)) (ext : CodeBufExtends (emitBToTarget b (fid plan k)) (fin ir plan).1) :
    ∃ n u, StepN arm64HostMachine n t u ∧ haltRel env.ctx sp ra code vm u := by
  obtain ⟨bO, y1, y2, y3⟩ := P.word F
  obtain ⟨k1, u, hk, hf, ha⟩ := run_b W.here ext (relocOk_link (op := encodeB 0#26) (kind := fixupB26) (q := i) R ext rfl W.here.pos (Nat.le_refl _) (by omega) (by decide))
  have g : ∀ rn, r (.GPR rn) u = r (.GPR rn) v := fun rn => hf.gpr rn (by simp)
  have hm : u.mem = M := hf.mem_eq_of_pure.trans W.mem
  obtain ⟨n0, h0⟩ := W.run
  obtain ⟨n1, w, h1, hh⟩ := Homeward.enter R E (t := u) (M := M) (v := u) (m := 0)
    ⟨(g _).trans h.cu, fun j => (g _).trans (h.regs j), (g _).trans h.ctx, (g _).trans h.fp, h.caller, h.pc⟩ ⟨⟨0, .zero _⟩, ⟨hf.err, y1, y2, ha⟩, fun _ _ => rfl, hm⟩ y3
  exact ⟨_, w, (h0.trans hk).trans h1, hh⟩

/-- **A trap whose refund does not fit the fault table.** -/
theorem Stopped.wide (F : Fits ir plan) (R : relocOk (fin ir plan).1 (fin ir plan).2 = true) {bCom : CodeBuf} (E : Epilogue bCom (fin ir plan).1 (fidWord ir plan 14))
    {vm : VmState} {n q : Nat} {t : ArmState} (h : Stopped ir plan env base sp ra fb vm n q t) {isl : UInt32} {x : QueuedFaultStub} (hx : FaultAt ir plan isl x)
    (hq : q = wordOf (fin ir plan).2 x.targetId) (hpc : x.haltPc = vm.pc) (hr : x.cuRefund = n) (big : 65536 ≤ n) (hn : n < 2 ^ 64)
    (hcode : x.exitCode = .accessViolation ∨ x.exitCode = .divByZeroOrOverflow ∨ x.exitCode = .callDepthExceeded ∨ x.exitCode = .invalidCallTarget) :
    ∃ k u, StepN arm64HostMachine k t u ∧ haltRel env.ctx sp ra x.exitCode vm u := by
  obtain ⟨P2, P3, P4, P5, -⟩ := F.exits
  obtain ⟨s, g, e, ext, -⟩ := hx
  have eb : (faultStep ir plan isl s x).buf = emitFaultStubToBuf s.buf (coldEnv ir plan isl) x.haltPc x.cuRefund x.exitCode x.faultKind x.faultLen := by
    unfold faultStep faultNext; rw [ite_eq_right (by omega)]
  rw [eb] at ext
  have gr : Grew s.buf (emitFaultStubToBuf s.buf (coldEnv ir plan isl) x.haltPc x.cuRefund x.exitCode x.faultKind x.faultLen) := inferInstance
  have hz : s.buf.bytes.size = 4 * q := by rw [hq]; exact word_of_offset g.al e (Nat.le_trans gr.le ext.bytesPrefix.1) F.code
  have small : ∀ {b' : CodeBuf}, CodeBufExtends b' (fin ir plan).1 → b'.bytes.size < 2 ^ 32 := fun e => Nat.lt_of_le_of_lt e.bytesPrefix.1 F.code
  have pre : ∀ {b' : CodeBuf} {tgt : UInt32}, CodeBufExtends (emitBToTarget b' tgt) (fin ir plan).1 → CodeBufExtends b' (fin ir plan).1 := fun {b' tgt} x =>
    ((inferInstance : Grew b' (emitBToTarget b' tgt)).ext (small x)).trans x
  unfold emitFaultStubToBuf at ext
  rw [hr, hpc] at ext
  simp only [beq_false_of_ne (show n ≠ 0 by omega), show ¬ n < 4096 by omega, Bool.false_eq_true, ↓reduceIte] at ext
  generalize hb2 : (emitMovImm64ToBuf ((emitMovImm64ToBuf s.buf xTmp1 (UInt64.ofNat n)).emitArm64Word (encodeAddReg64 xCu xCu xTmp1)) xTmp1 (UInt64.ofNat vm.pc)).emitArm64Word
    (encodeStr64 xTmp1 xCtx 24#12) = b2 at ext
  -- the refund and the halt pc
  have front : CodeBufExtends b2 (fin ir plan).1 → ∃ m j v, Walk base (image ir plan) t m (Memory.write_bytes 8 (env.ctx + 192#64) (BitVec.ofNat 64 vm.pc) t.mem) b2 j v ∧
      Homeward env sp ra fb vm (Memory.write_bytes 8 (env.ctx + 192#64) (BitVec.ofNat 64 vm.pc) t.mem) v := fun x3 => by
    subst hb2
    have x2 := (CodeBufExtends.emitArm64Word _ _).trans x3
    have x1 := ((inferInstance : Grew ((emitMovImm64ToBuf s.buf xTmp1 (UInt64.ofNat n)).emitArm64Word (encodeAddReg64 xCu xCu xTmp1)) (emitMovImm64ToBuf ((emitMovImm64ToBuf s.buf xTmp1 (UInt64.ofNat n)).emitArm64Word (encodeAddReg64 xCu xCu xTmp1)) xTmp1 (UInt64.ofNat vm.pc))).ext (small x2)).trans x2
    have x0 := (CodeBufExtends.emitArm64Word _ _).trans x1
    have hC := h.caller.ctxHi
    have w0 := Walk.start (⟨h.rel.1, g.wf, hz, h.at'⟩ : Here base (image ir plan) s.buf q t)
    obtain ⟨t1, h1, v1⟩ := run_mov (rd := xTmp1) (by decide) (UInt64.ofNat n) w0.here x0
    have w1 := w0.pure h1
    obtain ⟨t2, h2, v2⟩ := run_word (.of_step fun a => stepSpec_addReg64 _ a xCu xCu xTmp1 (by decide) (by decide) (by decide)) w1.here x1
    have w2 := w1.pure h2
    obtain ⟨t3, h3, v3⟩ := run_mov (rd := xTmp1) (by decide) (UInt64.ofNat vm.pc) w2.here x2
    have w3 := w2.pure h3
    obtain ⟨t4, w4, o4⟩ := w3.str64 24#12 (by decide) (by decide) x3 (a := env.ctx + 192#64) (v := BitVec.ofNat 64 vm.pc)
      (by rw [w3.gpr xCtx (by unfold Spares; decide), h.ctx]; rfl) (by rw [v3]; rfl)
    have key : ∀ j : Fin 11, Spares (0 ||| regBit xTmp1.toNat ||| regBit xCu.toNat ||| regBit xTmp1.toNat) (sbpfGpr j.val) := by unfold Spares; decide
    refine ⟨_, _, t4, w4, ⟨?_, fun j => ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [o4, h3.frame.gpr xCu (by decide), v2, h1.frame.gpr xCu (by decide), v1, h.rel.2.1]
      apply BitVec.eq_of_toNat_eq
      show ((vm.cu.toBitVec - BitVec.ofNat 64 n) + BitVec.ofNat 64 n).toNat = _
      rw [BitVec.sub_add_cancel]
    · exact (w4.gpr _ (key j)).trans (h.rel.2.2 j)
    · exact (w4.gpr _ (by unfold Spares; decide)).trans h.ctx
    · exact (w4.gpr _ (by unfold Spares; decide)).trans h.fp
    · exact h.caller.write (d := 192) (by omega) _
    · exact read_same (by rw [show (env.ctx + 192#64).toNat = env.ctx.toNat + 192 from add_toNat (i := 192) (by omega)]; omega) (by omega)
  clear eb gr
  generalize x.exitCode = code at *
  rcases hcode with rfl | rfl | rfl | rfl <;> dsimp only at ext
  · have x6 := pre ext
    have x5 := (CodeBufExtends.emitArm64Word _ _).trans x6
    have x4 := (CodeBufExtends.emitArm64Word _ _).trans x5
    have x3 := (CodeBufExtends.emitArm64Word _ _).trans x4
    obtain ⟨m, j, v, w, hv⟩ := front ((CodeBufExtends.emitArm64Word _ _).trans x3)
    obtain ⟨v1, w1, o1⟩ := w.str64 31#12 (by decide) (by decide) x3 (a := env.ctx + BitVec.ofNat 64 0xF8) (by rw [hv.ctx]; rfl) rfl
    have hv1 := hv.write (d := 0xF8) (n := 8) (by decide) (by decide) (r (.GPR xTmp3) v) o1
    obtain ⟨v2, w2, e2, o2⟩ := w1.word (Arm64OpSimDiv.word_movz64 (by decide) (BitVec.ofNat 16 x.faultLen.toNat) 0#2) x4
    have hv2 := hv1.keep o2
    obtain ⟨v3, w3, o3⟩ := w2.str32 64#12 (by decide) (by decide) x5 (a := env.ctx + BitVec.ofNat 64 0x100) (by rw [hv2.ctx]; rfl) rfl
    have hv3 := hv2.write (d := 0x100) (n := 4) (by decide) (by decide) (BitVec.setWidth 32 (r (.GPR xTmp1) v2)) o3
    obtain ⟨v4, w4, o4⟩ := w3.str32 65#12 (by decide) (by decide) x6 (a := env.ctx + BitVec.ofNat 64 0x104) (by rw [hv3.ctx]; rfl) rfl
    exact Homeward.leave F R E w4 (hv3.write (d := 0x104) (n := 4) (by decide) (by decide) _ o4) P3 ext
  · have x4 := pre ext
    have x3 := (CodeBufExtends.emitArm64Word _ _).trans x4
    obtain ⟨m, j, v, w, hv⟩ := front ((CodeBufExtends.emitArm64Word _ _).trans x3)
    obtain ⟨v2, w2, e2, o2⟩ := w.word (Arm64OpSimDiv.word_movz64 (by decide) (BitVec.ofNat 16 x.faultKind.toNat) 0#2) x3
    have hv2 := hv.keep o2
    obtain ⟨v4, w4, o4⟩ := w2.str32 65#12 (by decide) (by decide) x4 (a := env.ctx + BitVec.ofNat 64 0x104) (by rw [hv2.ctx]; rfl) rfl
    exact Homeward.leave F R E w4 (hv2.write (d := 0x104) (n := 4) (by decide) (by decide) _ o4) P2 ext
  · obtain ⟨m, j, v, w, hv⟩ := front (pre ext)
    exact Homeward.leave F R E w hv P4 ext
  · by_cases hk : (x.faultKind == 0) = true
    · simp only [hk, ↓reduceIte] at ext
      obtain ⟨m, j, v, w, hv⟩ := front (pre ext)
      exact Homeward.leave F R E w hv P5 ext
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at ext
      have x4 := pre ext
      have x3 := (CodeBufExtends.emitArm64Word _ _).trans x4
      obtain ⟨m, j, v, w, hv⟩ := front ((CodeBufExtends.emitArm64Word _ _).trans x3)
      obtain ⟨v2, w2, e2, o2⟩ := w.word (Arm64OpSimDiv.word_movz64 (by decide) (BitVec.ofNat 16 x.faultKind.toNat) 0#2) x3
      have hv2 := hv.keep o2
      obtain ⟨v4, w4, o4⟩ := w2.str32 65#12 (by decide) (by decide) x4 (a := env.ctx + BitVec.ofNat 64 0x104) (by rw [hv2.ctx]; rfl) rfl
      exact Homeward.leave F R E w4 (hv2.write (d := 0x104) (n := 4) (by decide) (by decide) _ o4) P5 ext

end

#trjitt_verify_axioms Stopped.wide

end Trjitt.Backend.Arm64ProgramSim
