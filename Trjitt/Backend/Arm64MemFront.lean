-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64MemOps

/-!
# The routine as one step of the handler

`mem_run`: entered with any hash and any registers, the routine either refuses, with everything as it was
(up to any `TRJITT_EXT_REGION_LAZY_READ` regions opened on the way), or the host asked for such answers
(`ctx.halt_pc`) and the routine did what the built-in handler does.
-/

namespace Trjitt.Backend.Arm64MemRoutine

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64Cold Trjitt.Backend.BitVecBridges
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.IndexedWinGuard
open Trjitt.Backend.X64HostOracle (HostLayout HostSide span)
open Trjitt.Backend.X64OpSimMem (WinPtr)
open Trjitt.SvmSyscalls Trjitt.Backend.MemSyscalls

set_option autoImplicit false

variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L0 L : HostLayout} {m : GuestMem} {F n : Nat}
  {base : Site} {z0 z : Sy} {t : ArmState} {c : SyscallCfg} {vm : VmState} {hash : UInt32}

/-! ## The compare -/

theorem split16 (a : BitVec 64) (M : Memory) : Memory.read_bytes 16 a M = two (Memory.read_bytes 8 a M) (Memory.read_bytes 8 (a + 8#64) M) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold two
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_append, Memory.getLsbD_read_bytes (by decide), Memory.getLsbD_read_bytes (by decide), Memory.getLsbD_read_bytes (by decide)]
  by_cases h : j < 64
  · simp [h, hj, show j < 8 * 8 by omega]
  · simp only [h, decide_false, Bool.cond_false, hj, decide_true, Bool.true_and, show j - 64 < 8 * 8 by omega]
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, show 8 + (j - 64) / 8 = j / 8 by omega, show (j - 64) % 8 = j % 8 by omega]
    simp

/-- The stack's entry of the table for stores: at most the stack. -/
theorem stack_entry (R : Ready ver env L m F z t) (hM : t.mem = z.M) (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false) :
    ((mkRegionTableEntry ver cfg (arenaFor default L) m true 2).effLen ≠ 0 →
      Memory.read_bytes 8 (z.G 29#5 + BitVec.ofNat 64 112) z.M = (mkRegionTableEntry ver cfg (arenaFor default L) m true 2).adjBase) ∧
    (Memory.read_bytes 8 (z.G 29#5 + BitVec.ofNat 64 120) z.M).toNat ≤ (mkRegionTableEntry ver cfg (arenaFor default L) m true 2).effLen.toNat := by
  let s : ArmState := w (.GPR 29#5) (BitVec.ofNat 64 F) t
  have hs : s.mem = t.mem := by simp only [s, ArmState.mem_w_eq_mem]
  have h29 : r (.GPR 29#5) s = BitVec.ofNat 64 F := r_of_w_same
  have hF : (BitVec.ofNat 64 F).toNat = F := by
    have := R.room; have hsc := R.wf.stack_canon; unfold HostSpan.canonicalLa48 la48UserLimit at hsc
    rw [BitVec.toNat_ofNat]; omega
  have T := tables_loaded (arena := arenaFor default L) (cfg := cfg) (R.mapped.frame (t := s) (fun _ _ _ _ _ => congrFun hs _) (fun _ _ => congrFun hs _))
    (by rw [h29, hF]; exact R.tables.congr (fun _ _ _ => congrFun hs _)) (arenaFor_ptr default L) hg true 2 (by decide)
  dsimp only at T
  rw [h29, Arm64Walk.read_state, hs, hM, split16, ← R.fp] at T
  obtain ⟨T1, T2⟩ := T
  refine ⟨fun h => ?_, ?_⟩
  · exact (pair_lo _ _).symm.trans (T1 h)
  · refine Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat ?_)) T2
    refine Eq.trans ?_ (pair_hi _ _).symm
    rw [BitVec.add_assoc]; rfl

theorem stack_limit (hz : m.stack.data.size ≤ 2 ^ 32) (cfg : AgaveConfig) (a : NativeArena) : (mkRegionTableEntry ver cfg a m true 2).effLen.toNat ≤ m.stack.data.size := by
  unfold mkRegionTableEntry
  rw [show tagToRegion? ver 2 = some .stack from rfl]
  dsimp only
  split
  · show (UInt64.ofNat m.stack.data.size).toNat ≤ _
    rw [UInt64.toNat_ofNat']; exact Nat.mod_le _ _
  · exact Nat.zero_le _

theorem byte_shift (r : BitVec 32) (i : Nat) : (r >>> (8 * i)).setWidth 8 = r.extractLsByte i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsByte, Nat.mul_comm i 8]
  simp [hj, show j ≤ 7 by omega]

theorem stackWord_congr {z1 z2 : Sy} (h29 : z2.G 29#5 = z1.G 29#5) (hF : z1.G 29#5 = BitVec.ofNat 64 F)
    (hfit : F + 160 ≤ 2 ^ 64) (hm : ∀ a : BitVec 64, F ≤ a.toNat → a.toNat < F + 160 → z2.M a = z1.M a) :
    Memory.read_bytes 8 (z2.G 29#5 + BitVec.ofNat 64 120) z2.M =
      Memory.read_bytes 8 (z1.G 29#5 + BitVec.ofNat 64 120) z1.M := by
  rw [h29]
  refine read_same (by decide) fun i hi => hm _ ?_ ?_ <;>
    (rw [hF, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]; omega)

/-- Re-verify `(r4 % 2^32) + 4 ≤ wrTbl[stack].len` (`[x29 + 120]`) after a `lLoadSlow` callback. -/
theorem stackRecheck_run (hver : base.ver = ver) {k : Nat} (o : At base k z t)
    (I : In ver env L0 L vm.mem F z0 z t) (hr4 : z0.G 5#5 = (vm.getReg 4).toBitVec)
    (h1 : Sub k ([ubfx 14#5 5#5 0 32, addI 14#5 14#5 4#12, ldr 15#5 29#5 .b8 15#12, cmpR 15#5 14#5].map Arm64Cold.I.op))
    (h2 : Sub (k + 4) [encodeBcond Cond.cc (dist 19 (k + 4) 238)])
    (hk : k + 4 < 484) :
    Go t (fun u => Refused ver env L0 vm.mem F base z0 u ∨
      ∃ z', At base (k + 5) z' u ∧ In ver env L0 L vm.mem F z0 z' u ∧ z'.G 13#5 = z.G 13#5 ∧
        (vm.getReg 4).toNat % 2 ^ 32 + 4 ≤ (Memory.read_bytes 8 (z'.G 29#5 + BitVec.ofNat 64 120) z'.M).toNat) := by
  have h5 : (z.G 5#5).toNat = (vm.getReg 4).toNat := by rw [I.same 5#5 (by decide), hr4]; rfl
  refine Go.trans (o.code [ubfx 14#5 5#5 0 32, addI 14#5 14#5 4#12, ldr 15#5 29#5 .b8 15#12, cmpR 15#5 14#5] h1
    ⟨trivial, trivial, trivial, trivial, trivial⟩) fun t1 o1 => ?_
  generalize hz1 : exec [ubfx 14#5 5#5 0 32, addI 14#5 14#5 4#12, ldr 15#5 29#5 .b8 15#12, cmpR 15#5 14#5] z = z1 at o1
  have s1 : Same [14#5, 15#5] z.G z1.G := by
    rw [← hz1]; exact (((Same.refl _ _).up (rd := 14#5) (by decide) _).up (rd := 14#5) (by decide) _).up (rd := 15#5) (by decide) _
  have M1 : z1.M = z.M := by rw [← hz1]; rfl
  have g15 : z1.G 15#5 = Memory.read_bytes 8 (z.G 29#5 + BitVec.ofNat 64 120) z.M := by
    rw [← hz1]; exact BitVec.setWidth_eq _
  have g14 : (z1.G 14#5).toNat = (vm.getReg 4).toNat % 2 ^ 32 + 4 := by
    have e : z1.G 14#5 = (evalUbfx64 (.ofBitVec (z.G 5#5)) 0 32).toBitVec + zeroExtend 64 4#12 := by rw [← hz1]; rfl
    rw [e, low32, h5, BitVec.toNat_add, imm_toNat, BitVec.toNat_ofNat, show (4#12 : BitVec 12).toNat = 4 from rfl]; omega
  have f1 : z1.F Cond.cc = some (decide ((Memory.read_bytes 8 (z.G 29#5 + BitVec.ofNat 64 120) z.M).toNat < (vm.getReg 4).toNat % 2 ^ 32 + 4)) := by
    have : z1.F Cond.cc = some (decide ((z1.G 15#5).toNat < (z1.G 14#5).toNat)) := by rw [← hz1]; exact cc_of _ _
    rw [this, g14, g15]
  have I1 : In ver env L0 L vm.mem F z0 z1 t1 := I.regs (o1.mem.trans (M1.trans o.mem.symm)) M1 (s1.mono (by decide))
  refine Go.trans (At.bc o1 (j := 238) h2 f1 ⟨hk, by decide⟩) fun t2 o2 => ?_
  by_cases hl : (Memory.read_bytes 8 (z.G 29#5 + BitVec.ofNat 64 120) z.M).toNat < (vm.getReg 4).toNat % 2 ^ 32 + 4
  · rw [decide_eq_true hl] at o2
    exact (miss_run hver o2 (I1.regs (o2.mem.trans o1.mem.symm) rfl (Same.refl _ _))).mono (fun _ => .inl)
  · rw [decide_eq_false hl] at o2
    exact Go.refl (.inr ⟨z1, o2, I1.regs (o2.mem.trans o1.mem.symm) rfl (Same.refl _ _), s1 13#5 (by decide),
      by rw [s1 29#5 (by decide), M1]; exact Nat.not_lt.mp hl⟩)

/-- **`sol_memcmp_`** from its first word. -/
theorem compare_op (H : HostCallContract ver env sys) (g : HostSide) (hver : base.ver = ver)
    (o : At base 138 z t) (E : Entry ver env L c vm F n z t) :
    OGo H g t (Out ver env L c vm SYS_SOL_MEMCMP F base z) := by
  have hlt : n < 4096 := by have := E.short; omega
  have h4 : (z.G 5#5).toNat = (vm.getReg 4).toNat := by rw [E.r4]; rfl
  have lt4 := (vm.getReg 4).toNat_lt
  have hfitF : F + 160 ≤ 2 ^ 64 := by
    have := E.ready.room; have hsc := E.ready.wf.stack_canon
    unfold HostSpan.canonicalLa48 la48UserLimit at hsc; omega
  -- the place of the result
  refine OGo.trans (o.code [ubfx 14#5 5#5 32 32, cmpI 14#5 2#12] (by decide +kernel) ⟨trivial, trivial, trivial⟩).liftM fun t1 o1 => ?_
  have f1 : (exec [ubfx 14#5 5#5 32 32, cmpI 14#5 2#12] z).F Cond.ne = some (BitVec.ofNat 64 ((vm.getReg 4).toNat / 2 ^ 32) != zeroExtend 64 2#12) := by
    rw [← h4, ← high32]; rfl
  refine OGo.trans (At.bc o1 (j := 483) (by decide +kernel) f1).liftM fun t2 o2 => ?_
  have s1 : Same [14#5, 15#5] z.G (exec [ubfx 14#5 5#5 32 32, cmpI 14#5 2#12] z).G := (Same.refl _ _).up (rd := 14#5) (by decide) _
  by_cases hb : BitVec.ofNat 64 ((vm.getReg 4).toNat / 2 ^ 32) = zeroExtend 64 2#12
  rotate_left
  · rw [show (BitVec.ofNat 64 ((vm.getReg 4).toNat / 2 ^ 32) != zeroExtend 64 2#12) = true by rw [bne_iff_ne]; exact hb] at o2
    exact ((refuse_now hver E.ready E.mem o2 (s1.mono (by decide)) rfl).mono (fun _ => .inl)).liftM
  rw [show (BitVec.ofNat 64 ((vm.getReg 4).toNat / 2 ^ 32) != zeroExtend 64 2#12) = false by rw [bne_eq_false_iff_eq]; exact hb] at o2
  have band : (vm.getReg 4).toNat / 2 ^ 32 = 2 := by
    have := congrArg BitVec.toNat hb
    rw [BitVec.toNat_ofNat, imm_toNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
  generalize hz1 : exec [ubfx 14#5 5#5 32 32, cmpI 14#5 2#12] z = z1 at o2 s1
  have M1 : z1.M = z.M := by rw [← hz1]; rfl
  refine OGo.trans (o2.code [ubfx 14#5 5#5 0 2] (by decide +kernel) ⟨trivial, trivial⟩).liftM fun t3 o3 => ?_
  have s2 : Same [14#5, 15#5] z.G (exec [ubfx 14#5 5#5 0 2] z1).G := s1.up (rd := 14#5) (by decide) _
  refine OGo.trans (At.bnz o3 (d := 14#5) (j := 483) (by decide +kernel)).liftM fun t4 o4 => ?_
  have g14 : (exec [ubfx 14#5 5#5 0 2] z1).G 14#5 = BitVec.ofNat 64 ((vm.getReg 4).toNat % 4) := by
    rw [← h4, ← s1 5#5 (by decide)]; exact (up_self z1.G 14#5 _).trans (low2 _)
  by_cases ha : BitVec.ofNat 64 ((vm.getReg 4).toNat % 4) = 0#64
  rotate_left
  · rw [g14, ite_eq_left ha] at o4
    exact ((refuse_now hver E.ready E.mem o4 (s2.mono (by decide)) M1).mono (fun _ => .inl)).liftM
  rw [g14, ite_eq_right (fun h => h ha)] at o4
  have aligned : (vm.getReg 4).toNat % 4 = 0 := by
    have := congrArg BitVec.toNat ha
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
  generalize hz2 : exec [ubfx 14#5 5#5 0 2] z1 = z2 at o4 s2
  have M2 : z2.M = z.M := by rw [← hz2]; exact M1
  refine OGo.trans (o4.code [ubfx 14#5 5#5 0 32, addI 14#5 14#5 4#12, ldr 15#5 29#5 .b8 15#12, cmpR 15#5 14#5] (by decide +kernel) ⟨trivial, trivial, trivial, trivial, trivial⟩).liftM fun t5 o5 => ?_
  generalize hz3 : exec [ubfx 14#5 5#5 0 32, addI 14#5 14#5 4#12, ldr 15#5 29#5 .b8 15#12, cmpR 15#5 14#5] z2 = z3 at o5
  have s3 : Same [14#5, 15#5] z.G z3.G := by
    rw [← hz3]; exact ((s2.up (rd := 14#5) (by decide) _).up (rd := 14#5) (by decide) _).up (rd := 15#5) (by decide) _
  have M3 : z3.M = z.M := by rw [← hz3]; exact M2
  generalize hw : Memory.read_bytes 8 (z.G 29#5 + BitVec.ofNat 64 120) z.M = word0
  have g15 : z3.G 15#5 = word0 := by
    rw [← hz3, ← hw, ← M2, ← s2 29#5 (by decide)]; exact BitVec.setWidth_eq _
  have g14' : (z3.G 14#5).toNat = (vm.getReg 4).toNat % 2 ^ 32 + 4 := by
    have e : z3.G 14#5 = (evalUbfx64 (.ofBitVec (z2.G 5#5)) 0 32).toBitVec + zeroExtend 64 4#12 := by rw [← hz3]; rfl
    rw [e, low32, s2 5#5 (by decide), h4, BitVec.toNat_add, imm_toNat, BitVec.toNat_ofNat, show (4#12 : BitVec 12).toNat = 4 from rfl]; omega
  have f3 : z3.F Cond.cc = some (decide (word0.toNat < (vm.getReg 4).toNat % 2 ^ 32 + 4)) := by
    have : z3.F Cond.cc = some (decide ((z3.G 15#5).toNat < (z3.G 14#5).toNat)) := by rw [← hz3]; exact cc_of _ _
    rw [this, g14', g15]
  refine OGo.trans (At.bc o5 (j := 483) (by decide +kernel) f3).liftM fun t6 o6 => ?_
  by_cases hl : word0.toNat < (vm.getReg 4).toNat % 2 ^ 32 + 4
  · rw [decide_eq_true hl] at o6
    exact ((refuse_now hver E.ready E.mem o6 (s3.mono (by decide)) M3).mono (fun _ => .inl)).liftM
  rw [decide_eq_false hl] at o6
  have E' := E.move s3 M3 o6.mem
  have hfit3 : (vm.getReg 4).toNat % 2 ^ 32 + 4 ≤ (Memory.read_bytes 8 (z3.G 29#5 + BitVec.ofNat 64 120) z3.M).toNat := by
    rw [M3, s3 29#5 (by decide), hw]; exact Nat.not_lt.mp hl
  -- the operands
  suffices h : OGo H g t6 (Out ver env L c vm SYS_SOL_MEMCMP F base z3) from h.mono fun u h => h.back s3 M3
  refine OGo.trans (push_run o6 (by decide +kernel) E'.ready E'.room).liftM fun p1 ⟨y1, q1, I1, htab1⟩ => ?_
  have hfit1 : (vm.getReg 4).toNat % 2 ^ 32 + 4 ≤ (Memory.read_bytes 8 (y1.G 29#5 + BitVec.ofNat 64 120) y1.M).toNat := by
    rwa [stackWord_congr (I1.same 29#5 (by decide)) E'.ready.fp hfitF htab1]
  refine OGo.trans (findTo_run (k := 149) (missLbl := 452) false q1 I1 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) E'.r1 E'.n4 E.pos hlt c.vm E.gaps).liftM
    fun p1' ⟨y1', I1', htab1', h2⟩ => ?_
  -- Merge operand 1 fast hit (`152`) and `lLazyCmp1` (`452..463 -> 152`):
  have join1 : OGo H g p1' (fun u => Refused ver env L vm.mem F base z3 u ∨
      ∃ L1 y2, In ver env L L1 vm.mem F z3 y2 u ∧ At base 152 y2 u ∧
        WinPtr L1 vm.mem (vm.getReg 1).toNat n false (y2.G 13#5) ∧
        (vm.getReg 4).toNat % 2 ^ 32 + 4 ≤ (Memory.read_bytes 8 (y2.G 29#5 + BitVec.ofNat 64 120) y2.M).toNat) := by
    rcases h2 with qLazy | ⟨qHit, w1, -⟩
    · refine OGo.trans (lazyCall_run H g hver (k := 452) qLazy I1' (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
        E'.r1 E'.g4 E.pos hlt) fun pl1 ⟨L1, yl1, Il1, hl1⟩ => ?_
      rcases hl1 with qMiss | ⟨ql1, w1'⟩
      · exact ((miss_run hver qMiss Il1).mono (fun _ => .inl)).liftM
      refine OGo.trans (stackRecheck_run hver (k := 458) ql1 Il1 E'.r4 (by decide +kernel) (by decide +kernel) (by decide)).liftM
        fun pl2 hl2 => ?_
      rcases hl2 with hRef | ⟨yl2, ql2, Il2, e13, hfitL1⟩
      · exact (Go.refl (.inl hRef)).liftM
      refine ((At.b ql2 (j := 152) (by decide +kernel)).mono fun pl3 ql3 =>
        .inr ⟨L1, yl2, Il2.regs (ql3.mem.trans ql2.mem.symm) rfl (Same.refl _ _), ql3, by rw [e13]; exact w1', hfitL1⟩).liftM
    · have hfit2 : (vm.getReg 4).toNat % 2 ^ 32 + 4 ≤ (Memory.read_bytes 8 (y1'.G 29#5 + BitVec.ofNat 64 120) y1'.M).toNat := by
        rwa [stackWord_congr ((I1'.same 29#5 (by decide)).trans (I1.same 29#5 (by decide)).symm) I1.ready.fp hfitF htab1']
      exact (Go.refl (.inr ⟨L, y1', I1', qHit, w1, hfit2⟩)).liftM
  refine OGo.trans join1 fun p2 h2' => ?_
  rcases h2' with hRef | ⟨L1, y2, I2, q2, w1, hfit2⟩
  · exact (Go.refl (.inl hRef)).liftM
  refine OGo.trans (q2.code [movR 16#5 13#5] (by decide +kernel) ⟨trivial, trivial⟩).liftM fun p3 q3 => ?_
  have I3 : In ver env L L1 vm.mem F z3 (exec [movR 16#5 13#5] y2) p3 :=
    I2.regs (q3.mem.trans q2.mem.symm) rfl ((Same.refl _ _).up (rd := 16#5) (by decide) _)
  refine OGo.trans (findTo_run (k := 153) (missLbl := 464) false q3 I3 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) E'.r2 E'.n4 E.pos hlt c.vm E.gaps).liftM
    fun p3' ⟨y3', I3', htab3', h4'⟩ => ?_
  -- Merge operand 2 fast hit (`156`) and `lLazyCmp2` (`464..482 -> 156`):
  have join2 : OGo H g p3' (fun u => Refused ver env L vm.mem F base z3 u ∨
      ∃ L2 y4, In ver env L L2 vm.mem F z3 y4 u ∧ At base 156 y4 u ∧
        WinPtr L2 vm.mem (vm.getReg 1).toNat n false (y4.G 16#5) ∧
        WinPtr L2 vm.mem (vm.getReg 2).toNat n false (y4.G 13#5) ∧
        (vm.getReg 4).toNat % 2 ^ 32 + 4 ≤ (Memory.read_bytes 8 (y4.G 29#5 + BitVec.ofNat 64 120) y4.M).toNat) := by
    rcases h4' with qLazy | ⟨qHit, w2, h16⟩
    · refine OGo.trans (lazyCall_run H g hver (k := 464) qLazy I3' (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
        E'.r2 E'.g4 E.pos hlt) fun pl1 ⟨L2, yl1, Il1, hl1⟩ => ?_
      rcases hl1 with qMiss | ⟨ql1, w2'⟩
      · exact ((miss_run hver qMiss Il1).mono (fun _ => .inl)).liftM
      refine OGo.trans (stackRecheck_run hver (k := 470) ql1 Il1 E'.r4 (by decide +kernel) (by decide +kernel) (by decide)).liftM
        fun pl2 hl2 => ?_
      rcases hl2 with hRef | ⟨yl2, ql2, Il2, e13, hfitL2⟩
      · exact (Go.refl (.inl hRef)).liftM
      rw [← e13] at w2'
      refine OGo.trans (ql2.code [movR 16#5 13#5] (by decide +kernel) ⟨trivial, trivial⟩).liftM fun pl3 ql3 => ?_
      have Il3 : In ver env L L2 vm.mem F z3 (exec [movR 16#5 13#5] yl2) pl3 :=
        Il2.regs (ql3.mem.trans ql2.mem.symm) rfl ((Same.refl _ _).up (rd := 16#5) (by decide) _)
      refine OGo.trans (find_run (k := 476) false ql3 Il3 (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) E'.r1 E'.n4 E.pos hlt c.vm E.gaps).liftM
        fun pl4 ⟨yl4, Il4, htabL4, hl4⟩ => ?_
      rcases hl4 with qMiss | ⟨ql4, w1', h16'⟩
      · exact ((miss_run hver qMiss Il4).mono (fun _ => .inl)).liftM
      have h16' : yl4.G 16#5 = yl2.G 13#5 := h16'.trans (up_self yl2.G 16#5 (yl2.G 13#5))
      rw [← h16'] at w2'
      have hfitL4 : (vm.getReg 4).toNat % 2 ^ 32 + 4 ≤ (Memory.read_bytes 8 (yl4.G 29#5 + BitVec.ofNat 64 120) yl4.M).toNat := by
        rwa [stackWord_congr ((Il4.same 29#5 (by decide)).trans (Il2.same 29#5 (by decide)).symm) Il2.ready.fp hfitF htabL4]
      refine OGo.trans (swapWin_run (k := 479) ql4 Il4 (by decide +kernel)).liftM fun pl5 ⟨yl5, ql5, Il5, hM5, s16, s13⟩ => ?_
      refine ((At.b ql5 (j := 156) (by decide +kernel)).mono fun pl6 ql6 =>
        .inr ⟨L2, yl5, Il5.regs (ql6.mem.trans ql5.mem.symm) rfl (Same.refl _ _), ql6,
          by rw [s16]; exact w1', by rw [s13]; exact w2',
          by rwa [stackWord_congr ((Il5.same 29#5 (by decide)).trans (Il4.same 29#5 (by decide)).symm) Il4.ready.fp hfitF (fun a _ _ => congrFun hM5 a)]⟩).liftM
    · have h16 : y3'.G 16#5 = y2.G 13#5 := h16.trans (up_self y2.G 16#5 (y2.G 13#5))
      rw [← h16] at w1
      have hfit4 : (vm.getReg 4).toNat % 2 ^ 32 + 4 ≤ (Memory.read_bytes 8 (y3'.G 29#5 + BitVec.ofNat 64 120) y3'.M).toNat := by
        rwa [stackWord_congr ((I3'.same 29#5 (by decide)).trans (I2.same 29#5 (by decide)).symm) I2.ready.fp hfitF htab3']
      exact (Go.refl (.inr ⟨L1, y3', I3', qHit, w1, w2, hfit4⟩)).liftM
  refine OGo.trans join2 fun p4 h4'' => ?_
  rcases h4'' with hRef | ⟨L2, y4, I4, q4, w1, w2, hfit4⟩
  · exact (Go.refl (.inl hRef)).liftM
  have hm4 := I4.ready.mapped
  obtain ⟨b1, a1, R1, -, r1⟩ := read_slice hm4 E.gaps w1 E.pos E.n3
  obtain ⟨b2, a2, R2, -, r2⟩ := read_slice hm4 E.gaps w2 E.pos E.n3
  refine (Go.trans (q4.code [movR 14#5 4#5] (by decide +kernel) ⟨trivial, trivial⟩) fun p5 q5 => ?_).liftM
  have I5 : In ver env L L2 vm.mem F z3 (exec [movR 14#5 4#5] y4) p5 :=
    I4.regs (q5.mem.trans q4.mem.symm) rfl ((Same.refl _ _).up (rd := 14#5) (by decide) _)
  refine Go.trans (cmp_run (A := y4.G 16#5) (B := y4.G 13#5) (n := n) q5 rfl rfl
    ((show (exec [movR 14#5 4#5] y4).G 14#5 = y4.G 4#5 from rfl).trans ((I4.same _ (by decide)).trans E'.g4)) hlt)
    fun p6 ⟨y6, q6, M6, s6, D6⟩ => ?_
  have hr := diff_is D6 (fun i hi => by rw [← r1 i hi, q4.mem]; rfl) (fun i hi => by rw [← r2 i hi, q4.mem]; rfl)
  -- the result
  refine Go.trans (q6.code [ldr 17#5 29#5 .b8 14#12, addR 17#5 17#5 5#5, str32I 15#5 17#5 0#12] (by decide +kernel) ⟨trivial, trivial, trivial, trivial⟩) fun p7 q7 => ?_
  generalize hz7 : exec [ldr 17#5 29#5 .b8 14#12, addR 17#5 17#5 5#5, str32I 15#5 17#5 0#12] y6 = y7 at q7
  have I6 : In ver env L L2 vm.mem F z3 y6 p6 := I5.regs (q6.mem.trans (M6.trans q5.mem.symm)) M6 (s6.mono (by decide))
  obtain ⟨adj, lim6⟩ := stack_entry I6.ready q6.mem c.vm E.gaps
  generalize hA : Memory.read_bytes 8 (y6.G 29#5 + BitVec.ofNat 64 112) y6.M = A at adj
  generalize hw6 : Memory.read_bytes 8 (y6.G 29#5 + BitVec.ofNat 64 120) y6.M = word6 at lim6
  have hfit6 : (vm.getReg 4).toNat % 2 ^ 32 + 4 ≤ word6.toNat := by
    rw [← hw6, show y6.G 29#5 = y4.G 29#5 from s6 29#5 (by decide), M6]; exact hfit4
  have g5 : y6.G 5#5 = BitVec.ofNat 64 (vm.getReg 4).toNat := by
    rw [I6.same _ (by decide), E'.r4]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt4]; rfl
  have w4 : WinPtr L2 vm.mem (vm.getReg 4).toNat 4 true (A + BitVec.ofNat 64 (vm.getReg 4).toNat) :=
    entry_win (ver := ver) (cfg := c.vm) (a := arenaFor default L2) (m := vm.mem) (arenaFor_ptr default L2) lt4 (by omega) (by decide)
      (by rw [band]; exact adj) (lim := word6) (by rw [band]; exact lim6) hfit6
  have hm6 := I6.ready.mapped
  obtain ⟨d, off, W, hwr, hoff, hv, hp, hfit⟩ := write_slice (len := 4) hm6 E.gaps w4 (by decide) rfl
  have fD := win_fits w4 hm6
  have hG7 : y7.G = up (up y6.G 17#5 A) 17#5 (A + BitVec.ofNat 64 (vm.getReg 4).toNat) := by
    rw [← hz7, ← hA, ← g5]
    show up (up y6.G 17#5 (setWidth 64 (Memory.read_bytes 8 (y6.G 29#5 + BitVec.ofNat 64 112) y6.M))) 17#5 (setWidth 64 (Memory.read_bytes 8 (y6.G 29#5 + BitVec.ofNat 64 112) y6.M) + y6.G 5#5) = _
    rw [BitVec.setWidth_eq]
  have hM7 : y7.M = Memory.write_bytes 4 (A + BitVec.ofNat 64 (vm.getReg 4).toNat + BitVec.ofNat 64 0) (setWidth 32 (y6.G 15#5)) y6.M := by
    rw [← hz7, ← hA, ← g5]
    show Memory.write_bytes 4 (setWidth 64 (Memory.read_bytes 8 (y6.G 29#5 + BitVec.ofNat 64 112) y6.M) + y6.G 5#5 + zeroExtend 64 0#12 <<< 2) (setWidth 32 (y6.G 15#5)) y6.M = _
    rw [BitVec.setWidth_eq]; rfl
  have dn : Done y6.M y7.M (A + BitVec.ofNat 64 (vm.getReg 4).toNat) (fun i => (setWidth 32 (y6.G 15#5)).extractLsByte i) 0 4 := by
    rw [hM7]
    exact (Done.none y6.M _ _ 0).above (n := 4) (Nat.le_refl _) (by omega) (by decide) (fun k hk => by rw [Nat.zero_add])
  refine Go.trans (At.b q7 (j := 228) (by decide +kernel)) fun p8 q8 => ?_
  have hs4 : (le32Bytes (compareBytesDiffAt b1 a1 b2 a2 n).toUInt32).size = 4 := rfl
  have hsv : vm.mem.stack.vaddr.toNat = 2 * 2 ^ 32 := by rw [show vm.mem.stack.vaddr = _ from hm6.flat_vaddr .stack (by decide)]; rfl
  have hst := stack_limit (ver := ver) (m := vm.mem) (hm6.flat_size .stack (by decide)) c.vm (arenaFor default L2)
  refine Go.mono (serve_run (data := blitBytesSlice (d.region vm.mem).data off (le32Bytes (compareBytesDiffAt b1 a1 b2 a2 n).toUInt32) 0 4) q8 I6 q6.mem
    (by rw [hG7]; exact ((Same.refl _ _).up (rd := 17#5) (by decide) _).up (rd := 17#5) (by decide) _) hv hfit blit_size (fun i hi => ?_)
    (fun j hj ho => blit_out (by rw [hs4]; omega) hoff (by rw [blit_size] at hj; exact hj) ho) (hp ▸ dn)) fun u S => .inr ⟨_, ?_, S⟩
  · rw [blit_in (by rw [hs4]; omega) hoff hi, Nat.zero_add, le32_get _ hi, hr, byte_shift]
  · exact compare_answer E.gaps E.cu0 E.cu E.n3 E.short R1 R2 W hwr hsv (by omega) (by omega) aligned

/-! ## Entry and dispatch -/

/-- A comparison with a hash: `xTmp2` gets it, and the flags say whether it is the one in `xTmp1`. -/
def hashIs (h : UInt32) : List I := [movz 14#5 (h.toBitVec.extractLsb' 0 16) 0#2, movk 14#5 (h.toBitVec.extractLsb' 16 16), cmpR 13#5 14#5]

/-- **One comparison.** `hv` holds for each of the four hashes by evaluation. -/
theorem hash_run {h : UInt32} (hv : BitVec.partInstall 16 16 (h.toBitVec.extractLsb' 16 16) (BitVec.partInstall ((0#2 : BitVec 2) ++ 0b0000#4).toNat 16 (h.toBitVec.extractLsb' 0 16) 0#64) = h.toBitVec.setWidth 64)
    {k : Nat} (hs : Sub k ((hashIs h).map I.op)) (o : At base k z t) :
    Go t (fun u => ∃ z', At base (k + 3) z' u ∧ Same [14#5] z.G z'.G ∧ z'.M = z.M ∧
      z'.F Cond.eq = some (z.G 13#5 == h.toBitVec.setWidth 64) ∧ z'.F Cond.ne = some (z.G 13#5 != h.toBitVec.setWidth 64)) := by
  refine Go.mono (o.code (hashIs h) hs ⟨trivial, trivial, trivial, trivial⟩) fun u o1 => ⟨_, o1, ?_, rfl, ?_, ?_⟩
  · exact ((Same.refl _ _).up (rd := 14#5) (by decide) _).up (rd := 14#5) (by decide) _
  · rw [← hv]; rfl
  · rw [← hv]; rfl

theorem hash_eq {x : BitVec 64} {hash h : UInt32} (hx : x.setWidth 32 = hash.toBitVec) (e : x = h.toBitVec.setWidth 64) : hash = h := by
  apply UInt32.eq_of_toBitVec_eq
  rw [← hx, e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := h.toBitVec.isLt
  omega

/-- What the host has done for a call: nothing, or all of it, and that only with the host's leave. -/
def FrontOut (ver : Version) (env : HostEnv) (L : HostLayout) (c : SyscallCfg) (vm : VmState) (hash : UInt32) (F : Nat) (base : Site) (z0 : Sy) (u : ArmState) : Prop :=
  Refused ver env L vm.mem F base z0 u ∨
    (Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) z0.M = memLeaveWord ∧ hash ∈ memHashes ∧ Answered ver env L c vm hash F base z0 u)

/-- **The routine**, from its first word. -/
theorem mem_run (H : HostCallContract ver env sys) (g : HostSide) (hver : base.ver = ver)
    (o : At base 0 z t) (R : Ready ver env L vm.mem F z t) (hM : t.mem = z.M)
    (room : env.stack.base.toNat + 160 ≤ (z.G 31#5).toNat) (hg : c.vm.enableStackFrameGaps = false)
    (h1 : z.G 2#5 = (vm.getReg 1).toBitVec) (h2 : z.G 3#5 = (vm.getReg 2).toBitVec)
    (h3 : z.G 4#5 = (vm.getReg 3).toBitVec) (h4 : z.G 5#5 = (vm.getReg 4).toBitVec)
    (h12 : z.G 12#5 = vm.cu.toBitVec) (h13 : (z.G 13#5).setWidth 32 = hash.toBitVec) (hcu : 0 ≤ vm.cu.toInt) :
    OGo H g t (FrontOut ver env L c vm hash F base z) := by
  have l3 := (vm.getReg 3).toNat_lt
  have n3 : (z.G 4#5).toNat = (vm.getReg 3).toNat := by rw [h3]; rfl
  -- the leave
  refine OGo.trans (o.code [ldr 14#5 0#5 .b8 24#12, cmn2 14#5] (by decide +kernel) ⟨trivial, trivial, trivial⟩).liftM fun t1 o1 => ?_
  have f1 : (exec [ldr 14#5 0#5 .b8 24#12, cmn2 14#5] z).F Cond.ne = some (!decide (Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) z.M = memLeaveWord)) := by
    show some (!decide (setWidth 64 (Memory.read_bytes 8 (z.G 0#5 + BitVec.ofNat 64 0xC0) z.M) = 0xFFFFFFFFFFFFFFFE#64)) = _
    rw [BitVec.setWidth_eq, R.ctx]
  have s1 : Same [14#5, 15#5] z.G (exec [ldr 14#5 0#5 .b8 24#12, cmn2 14#5] z).G := (Same.refl _ _).up (rd := 14#5) (by decide) _
  refine OGo.trans (At.bc o1 (j := 483) (by decide +kernel) f1).liftM fun t2 o2 => ?_
  by_cases hl : Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) z.M = memLeaveWord
  rotate_left
  · rw [decide_eq_false hl] at o2
    exact ((refuse_now hver R hM o2 (s1.mono (by decide)) rfl).mono (fun _ => .inl)).liftM
  rw [decide_eq_true hl] at o2
  generalize hz1 : exec [ldr 14#5 0#5 .b8 24#12, cmn2 14#5] z = z1 at o2 s1
  have M1 : z1.M = z.M := by rw [← hz1]; rfl
  -- the meter
  refine OGo.trans (o2.code [cmpI 12#5 10#12] (by decide +kernel) ⟨trivial, trivial⟩).liftM fun t3 o3 => ?_
  have f3 : (exec [cmpI 12#5 10#12] z1).F Cond.cc = some (decide (vm.cu.toUInt64.toNat < 10)) := by
    refine (cc_of _ _).trans ?_
    rw [s1 12#5 (by decide), h12, imm_toNat]; rfl
  refine OGo.trans (At.bc o3 (j := 483) (by decide +kernel) f3).liftM fun t4 o4 => ?_
  by_cases hc : vm.cu.toUInt64.toNat < 10
  · rw [decide_eq_true hc] at o4
    exact ((refuse_now hver R hM o4 (s1.mono (by decide)) M1).mono (fun _ => .inl)).liftM
  rw [decide_eq_false hc] at o4
  -- the length
  refine OGo.trans (o4.code [subI 14#5 4#5 1#12, cmpI 14#5 2749#12] (by decide +kernel) ⟨trivial, trivial, trivial⟩).liftM fun t5 o5 => ?_
  generalize hz2 : exec [subI 14#5 4#5 1#12, cmpI 14#5 2749#12] (exec [cmpI 12#5 10#12] z1) = z2 at o5
  have s2 : Same [14#5, 15#5] z.G z2.G := by rw [← hz2]; exact s1.up (rd := 14#5) (by decide) _
  have M2 : z2.M = z.M := by rw [← hz2]; exact M1
  have f5 : z2.F Cond.cs = some (decide (2749 ≤ ((vm.getReg 3).toBitVec - 1#64).toNat)) := by
    have : z2.F Cond.cs = some (decide ((zeroExtend 64 2749#12).toNat ≤ (z1.G 4#5 - zeroExtend 64 1#12).toNat)) := by rw [← hz2]; exact cs_of _ _
    rw [this, s1 4#5 (by decide), h3, imm_toNat]; rfl
  refine OGo.trans (At.bc o5 (j := 483) (by decide +kernel) f5).liftM fun t6 o6 => ?_
  by_cases hn : 2749 ≤ ((vm.getReg 3).toBitVec - 1#64).toNat
  · rw [decide_eq_true hn] at o6
    exact ((refuse_now hver R hM o6 (s2.mono (by decide)) M2).mono (fun _ => .inl)).liftM
  rw [decide_eq_false hn] at o6
  have hlen : 0 < (vm.getReg 3).toNat ∧ (vm.getReg 3).toNat < 2750 := by
    have e : ((vm.getReg 3).toBitVec - 1#64).toNat = (2 ^ 64 - 1 + (vm.getReg 3).toNat) % 2 ^ 64 := BitVec.toNat_sub _ _
    omega
  have E0 : Entry ver env L c vm F (vm.getReg 3).toNat z t := ⟨R, hM, room, hg, h1, h2, h3, h4, rfl, hlen.1, hlen.2, hcu, Nat.not_lt.mp hc⟩
  -- a call that is one of the four
  have fin : ∀ {h : UInt32} {z' : Sy} {t' : ArmState}, h ∈ memHashes → z.G 13#5 = h.toBitVec.setWidth 64 → Same [14#5, 15#5] z.G z'.G → z'.M = z.M →
      OGo H g t' (Out ver env L c vm h F base z') → OGo H g t' (FrontOut ver env L c vm hash F base z) := by
    intro h z' t' hm he hs hM' go
    obtain rfl := hash_eq h13 he
    exact go.mono fun u hu => (hu.back hs hM').imp id fun A => ⟨hl, hm, A⟩
  -- the four comparisons
  refine OGo.trans (hash_run (h := SYS_SOL_MEMCMP) (by decide) (by decide +kernel) o6).liftM fun t7 ⟨z3, o7, s3, M3, e3, _⟩ => ?_
  have s3' := s2.trans (s3.mono (by decide))
  rw [s2 13#5 (by decide)] at e3
  refine OGo.trans (At.bc o7 (j := 138) (by decide +kernel) e3).liftM fun t8 o8 => ?_
  by_cases c1 : z.G 13#5 = SYS_SOL_MEMCMP.toBitVec.setWidth 64
  · rw [beq_iff_eq.mpr c1] at o8
    exact fin (by decide) c1 s3' (M3.trans M2) (compare_op H g hver o8 (E0.move s3' (M3.trans M2) o8.mem))
  rw [beq_eq_false_iff_ne.mpr c1] at o8
  refine OGo.trans (hash_run (h := SYS_SOL_MEMSET) (by decide) (by decide +kernel) o8).liftM fun t9 ⟨z4, o9, s4, M4, e4, _⟩ => ?_
  have s4' := s3'.trans (s4.mono (by decide))
  rw [s3' 13#5 (by decide)] at e4
  refine OGo.trans (At.bc o9 (j := 181) (by decide +kernel) e4).liftM fun t10 o10 => ?_
  by_cases c2 : z.G 13#5 = SYS_SOL_MEMSET.toBitVec.setWidth 64
  · rw [beq_iff_eq.mpr c2] at o10
    exact fin (by decide) c2 s4' (M4.trans (M3.trans M2)) (fill_op hver o10 (E0.move s4' (M4.trans (M3.trans M2)) o10.mem)).liftM
  rw [beq_eq_false_iff_ne.mpr c2] at o10
  refine OGo.trans (hash_run (h := SYS_SOL_MEMMOVE) (by decide) (by decide +kernel) o10).liftM fun t11 ⟨z5, o11, s5, M5, e5, _⟩ => ?_
  have s5' := s4'.trans (s5.mono (by decide))
  have M5' : z5.M = z.M := M5.trans (M4.trans (M3.trans M2))
  rw [s4' 13#5 (by decide)] at e5
  refine OGo.trans (At.bc o11 (j := 30) (by decide +kernel) e5).liftM fun t12 o12 => ?_
  by_cases c3 : z.G 13#5 = SYS_SOL_MEMMOVE.toBitVec.setWidth 64
  · rw [beq_iff_eq.mpr c3] at o12
    exact fin (by decide) c3 s5' M5' (copy_op H g hver (.inr rfl) (fun h => absurd h (by decide)) o12 (E0.move s5' M5' o12.mem))
  rw [beq_eq_false_iff_ne.mpr c3] at o12
  refine OGo.trans (hash_run (h := SYS_SOL_MEMCPY) (by decide) (by decide +kernel) o12).liftM fun t13 ⟨z6, o13, s6, M6, _, e6⟩ => ?_
  have s6' := s5'.trans (s6.mono (by decide))
  have M6' : z6.M = z.M := M6.trans M5'
  rw [s5' 13#5 (by decide)] at e6
  refine OGo.trans (At.bc o13 (j := 483) (by decide +kernel) e6).liftM fun t14 o14 => ?_
  by_cases c4 : z.G 13#5 = SYS_SOL_MEMCPY.toBitVec.setWidth 64
  rotate_left
  · rw [bne_iff_ne.mpr c4] at o14
    exact ((refuse_now hver R hM o14 (s6'.mono (by decide)) M6').mono (fun _ => .inl)).liftM
  rw [bne_eq_false_iff_eq.mpr c4] at o14
  -- `sol_memcpy_` may not overlap
  have half : ∀ {k : Nat} {a b : BitVec 5} {x y : UInt64} {z' : Sy} {t' : ArmState} (ha : R2 14#5 a b),
      Sub k ([subR 14#5 a b ha, cmpR 14#5 4#5].map I.op) →
      Sub (k + 2) [encodeBcond Cond.cc (dist 19 (k + 2) 483)] →
      k + 2 < 484 → At base k z' t' → Same [14#5, 15#5] z.G z'.G → z'.M = z.M →
      a ∉ ([14#5, 15#5] : List (BitVec 5)) → b ∉ ([14#5, 15#5] : List (BitVec 5)) →
      z.G a = x.toBitVec → z.G b = y.toBitVec →
      Go t' (fun u => Refused ver env L vm.mem F base z u ∨ ∃ z'', At base (k + 3) z'' u ∧ Same [14#5, 15#5] z.G z''.G ∧ z''.M = z.M ∧ (vm.getReg 3).toNat ≤ (x - y).toNat) := by
    intro k a b x y z' t' ha w1 w2 hk o s M na nb hx hy
    refine Go.trans (o.code [subR 14#5 a b ha, cmpR 14#5 4#5] w1 ⟨trivial, trivial, trivial⟩) fun v1 q1 => ?_
    have f : (exec [subR 14#5 a b ha, cmpR 14#5 4#5] z').F Cond.cc = some (decide ((x - y).toNat < (vm.getReg 3).toNat)) := by
      refine (cc_of _ _).trans ?_
      show some (decide ((up z'.G 14#5 (z'.G a - z'.G b) 14#5).toNat < (z'.G 4#5).toNat)) = _
      rw [up_self, s a na, s b nb, hx, hy, s 4#5 (by decide), n3]; rfl
    have s' : Same [14#5, 15#5] z.G (exec [subR 14#5 a b ha, cmpR 14#5 4#5] z').G := s.up (rd := 14#5) (by decide) _
    refine Go.trans (At.bc q1 (j := 483) w2 f ⟨hk, by decide⟩) fun v2 q2 => ?_
    by_cases hlt : (x - y).toNat < (vm.getReg 3).toNat
    · rw [decide_eq_true hlt] at q2
      exact (refuse_now hver R hM q2 (s'.mono (by decide)) M).mono (fun _ => .inl)
    · rw [decide_eq_false hlt] at q2
      exact Go.refl (.inr ⟨_, q2, s', M, Nat.not_lt.mp hlt⟩)
  refine OGo.trans (half (k := 24) (a := 2#5) (b := 3#5) (by decide) (by decide +kernel) (by decide +kernel) (by decide) o14 s6' M6' (by decide) (by decide) h1 h2).liftM fun t15 h15 => ?_
  rcases h15 with h15 | ⟨z7, o15, s7, M7, d1⟩
  · exact (Go.refl (.inl h15)).liftM
  refine OGo.trans (half (k := 27) (a := 3#5) (b := 2#5) (by decide) (by decide +kernel) (by decide +kernel) (by decide) o15 s7 M7 (by decide) (by decide) h2 h1).liftM fun t16 h16 => ?_
  rcases h16 with h16 | ⟨z8, o16, s8, M8, d2⟩
  · exact (Go.refl (.inl h16)).liftM
  refine fin (by decide) c4 s8 M8 (copy_op H g hver (.inl rfl) (fun _ => ?_) o16 (E0.move s8 M8 o16.mem))
  unfold absDiffU64
  rw [UInt64.lt_iff_toNat_lt]
  split <;> omega

#trjitt_verify_axioms stackRecheck_run
#trjitt_verify_axioms compare_op
#trjitt_verify_axioms mem_run

end Trjitt.Backend.Arm64MemRoutine
