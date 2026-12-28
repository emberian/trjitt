-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64MemOps

/-!
# The routine as one step of the handler

`mem_run` allows either a refusal at the host helper or an authorized built-in answer.
On refusal, x14 through x18 may change and the host may have remapped regions.
`mem_run_served` proves that authorized, funded calls with eligible flat slices return
the built-in answer, including overlapping moves. These paths need no lazy callback.
-/

namespace Trjitt.Backend.Arm64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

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
  · simp [h, hj]
  · simp only [h, decide_false, hj, decide_true, Bool.true_and, show j - 64 < 8 * 8 by omega]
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
    exact Nat.le_of_eq (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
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
    (hk : k + 4 < 498) :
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

/-- Both the direct and the lazy lookups join here, after validating the result slot. -/
private theorem compare_found {L2 : HostLayout} {z3 y4 : Sy} {t3 p4 : ArmState}
    (E : Entry ver env L c vm F n z3 t3)
    (band : (vm.getReg 4).toNat / 2 ^ 32 = 2) (aligned : (vm.getReg 4).toNat % 4 = 0)
    (I4 : In ver env L L2 vm.mem F z3 y4 p4) (q4 : At base 156 y4 p4)
    (w1 : WinPtr L2 vm.mem (vm.getReg 1).toNat n false (y4.G 16#5))
    (w2 : WinPtr L2 vm.mem (vm.getReg 2).toNat n false (y4.G 13#5))
    (hfit4 : (vm.getReg 4).toNat % 2 ^ 32 + 4 ≤ (Memory.read_bytes 8 (y4.G 29#5 + BitVec.ofNat 64 120) y4.M).toNat) :
    Go p4 (Answered ver env L c vm SYS_SOL_MEMCMP F base z3) := by
  have hlt : n < 4096 := by have := E.short; omega
  have lt4 := (vm.getReg 4).toNat_lt
  have hm4 := I4.ready.mapped
  obtain ⟨b1, a1, R1, -, r1⟩ := read_slice hm4 E.gaps w1 E.pos E.n3
  obtain ⟨b2, a2, R2, -, r2⟩ := read_slice hm4 E.gaps w2 E.pos E.n3
  refine Go.trans (q4.code [movR 14#5 4#5] (by decide +kernel) ⟨trivial, trivial⟩) fun p5 q5 => ?_
  have I5 : In ver env L L2 vm.mem F z3 (exec [movR 14#5 4#5] y4) p5 :=
    I4.regs (q5.mem.trans q4.mem.symm) rfl ((Same.refl _ _).up (rd := 14#5) (by decide) _)
  refine Go.trans (cmp_run (A := y4.G 16#5) (B := y4.G 13#5) (n := n) q5 rfl rfl
    ((show (exec [movR 14#5 4#5] y4).G 14#5 = y4.G 4#5 from rfl).trans ((I4.same _ (by decide)).trans E.g4)) hlt)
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
    rw [I6.same _ (by decide), E.r4]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt4]; rfl
  have w4 : WinPtr L2 vm.mem (vm.getReg 4).toNat 4 true (A + BitVec.ofNat 64 (vm.getReg 4).toNat) :=
    entry_win (ver := ver) (cfg := c.vm) (a := arenaFor default L2) (m := vm.mem) (arenaFor_ptr default L2) (by omega) (by decide)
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
    (fun j hj ho => blit_out (by rw [hs4]; omega) hoff (by rw [blit_size] at hj; exact hj) ho) (hp ▸ dn)) fun u S => ⟨_, ?_, S⟩
  · rw [blit_in (by rw [hs4]; omega) hoff hi, Nat.zero_add, le32_get _ hi, hr, byte_shift]
  · exact compare_answer E.gaps E.cu0 E.cu E.n3 E.short R1 R2 W hwr hsv (by omega) (by omega) aligned

#trjitt_verify_axioms compare_found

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
  refine OGo.trans (At.bc o1 (j := 497) (by decide +kernel) f1).liftM fun t2 o2 => ?_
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
  refine OGo.trans (At.bnz o3 (d := 14#5) (j := 497) (by decide +kernel)).liftM fun t4 o4 => ?_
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
  refine OGo.trans (At.bc o5 (j := 497) (by decide +kernel) f3).liftM fun t6 o6 => ?_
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
  refine OGo.trans (findTo_run (k := 149) (missLbl := 466) false q1 I1 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) E'.r1 E'.n4 E.pos hlt c.vm E.gaps).liftM
    fun p1' ⟨y1', I1', htab1', h2⟩ => ?_
  -- Merge operand 1 fast hit (`152`) and `lLazyCmp1` (`466..477 -> 152`):
  have join1 : OGo H g p1' (fun u => Refused ver env L vm.mem F base z3 u ∨
      ∃ L1 y2, In ver env L L1 vm.mem F z3 y2 u ∧ At base 152 y2 u ∧
        WinPtr L1 vm.mem (vm.getReg 1).toNat n false (y2.G 13#5) ∧
        (vm.getReg 4).toNat % 2 ^ 32 + 4 ≤ (Memory.read_bytes 8 (y2.G 29#5 + BitVec.ofNat 64 120) y2.M).toNat) := by
    rcases h2 with qLazy | ⟨qHit, w1, -⟩
    · refine OGo.trans (lazyCall_run H g hver (k := 466) qLazy I1' (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
        E'.r1 E'.g4 E.pos hlt) fun pl1 ⟨L1, yl1, Il1, hl1⟩ => ?_
      rcases hl1 with qMiss | ⟨ql1, w1'⟩
      · exact ((miss_run hver qMiss Il1).mono (fun _ => .inl)).liftM
      refine OGo.trans (stackRecheck_run hver (k := 472) ql1 Il1 E'.r4 (by decide +kernel) (by decide +kernel) (by decide)).liftM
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
  refine OGo.trans (findTo_run (k := 153) (missLbl := 478) false q3 I3 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) E'.r2 E'.n4 E.pos hlt c.vm E.gaps).liftM
    fun p3' ⟨y3', I3', htab3', h4'⟩ => ?_
  -- Merge operand 2 fast hit (`156`) and `lLazyCmp2` (`478..496 -> 156`):
  have join2 : OGo H g p3' (fun u => Refused ver env L vm.mem F base z3 u ∨
      ∃ L2 y4, In ver env L L2 vm.mem F z3 y4 u ∧ At base 156 y4 u ∧
        WinPtr L2 vm.mem (vm.getReg 1).toNat n false (y4.G 16#5) ∧
        WinPtr L2 vm.mem (vm.getReg 2).toNat n false (y4.G 13#5) ∧
        (vm.getReg 4).toNat % 2 ^ 32 + 4 ≤ (Memory.read_bytes 8 (y4.G 29#5 + BitVec.ofNat 64 120) y4.M).toNat) := by
    rcases h4' with qLazy | ⟨qHit, w2, h16⟩
    · refine OGo.trans (lazyCall_run H g hver (k := 478) qLazy I3' (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
        E'.r2 E'.g4 E.pos hlt) fun pl1 ⟨L2, yl1, Il1, hl1⟩ => ?_
      rcases hl1 with qMiss | ⟨ql1, w2'⟩
      · exact ((miss_run hver qMiss Il1).mono (fun _ => .inl)).liftM
      refine OGo.trans (stackRecheck_run hver (k := 484) ql1 Il1 E'.r4 (by decide +kernel) (by decide +kernel) (by decide)).liftM
        fun pl2 hl2 => ?_
      rcases hl2 with hRef | ⟨yl2, ql2, Il2, e13, hfitL2⟩
      · exact (Go.refl (.inl hRef)).liftM
      rw [← e13] at w2'
      refine OGo.trans (ql2.code [movR 16#5 13#5] (by decide +kernel) ⟨trivial, trivial⟩).liftM fun pl3 ql3 => ?_
      have Il3 : In ver env L L2 vm.mem F z3 (exec [movR 16#5 13#5] yl2) pl3 :=
        Il2.regs (ql3.mem.trans ql2.mem.symm) rfl ((Same.refl _ _).up (rd := 16#5) (by decide) _)
      refine OGo.trans (find_run (k := 490) false ql3 Il3 (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) E'.r1 E'.n4 E.pos hlt c.vm E.gaps).liftM
        fun pl4 ⟨yl4, Il4, htabL4, hl4⟩ => ?_
      rcases hl4 with qMiss | ⟨ql4, w1', h16'⟩
      · exact ((miss_run hver qMiss Il4).mono (fun _ => .inl)).liftM
      have h16' : yl4.G 16#5 = yl2.G 13#5 := h16'.trans (up_self yl2.G 16#5 (yl2.G 13#5))
      rw [← h16'] at w2'
      have hfitL4 : (vm.getReg 4).toNat % 2 ^ 32 + 4 ≤ (Memory.read_bytes 8 (yl4.G 29#5 + BitVec.ofNat 64 120) yl4.M).toNat := by
        rwa [stackWord_congr ((Il4.same 29#5 (by decide)).trans (Il2.same 29#5 (by decide)).symm) Il2.ready.fp hfitF htabL4]
      refine OGo.trans (swapWin_run (k := 493) ql4 Il4 (by decide +kernel)).liftM fun pl5 ⟨yl5, ql5, Il5, hM5, s16, s13⟩ => ?_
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
  exact ((compare_found E' band aligned I4 q4 w1 w2 hfit4).mono (fun _ => .inr)).liftM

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
def FrontOut (ver : Version) (env : HostEnv) (L : HostLayout) (c : SyscallCfg) (vm : VmState) (hash : UInt32) (F : Nat) (base : Site) (z0 : Sy) (u : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  Refused ver env L vm.mem F base z0 u policy ∨
    (Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) z0.M = memLeaveWord ∧ hash ∈ memHashes ∧ Answered ver env L c vm hash F base z0 u policy)

/-- With in-image answers disabled, the leave check alone selects the host helper. -/
theorem mem_run_host_dispatch (hver : base.ver = ver) (o : At base 0 z t)
    (R : Ready ver env L m F z t) (hM : t.mem = z.M) (hoff : env.answers = false) :
    Go t (Refused ver env L m F base z) := by
  have hn : Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) z.M ≠ memLeaveWord := by
    intro he
    apply Bool.noConfusion (hoff.symm.trans (R.mapped.leave ?_))
    rw [HostEnv.field64, Arm64Walk.read_state, hM]
    exact he
  refine Go.trans (o.code [ldr 14#5 0#5 .b8 24#12, cmn2 14#5] (by decide +kernel) ⟨trivial, trivial, trivial⟩) fun t1 o1 => ?_
  have f1 : (exec [ldr 14#5 0#5 .b8 24#12, cmn2 14#5] z).F Cond.ne = some (!decide (Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) z.M = memLeaveWord)) := by
    show some (!decide (setWidth 64 (Memory.read_bytes 8 (z.G 0#5 + BitVec.ofNat 64 0xC0) z.M) = 0xFFFFFFFFFFFFFFFE#64)) = _
    rw [BitVec.setWidth_eq, R.ctx]
  have s1 : Same [14#5, 15#5] z.G (exec [ldr 14#5 0#5 .b8 24#12, cmn2 14#5] z).G := (Same.refl _ _).up (rd := 14#5) (by decide) _
  refine Go.trans (At.bc o1 (j := 497) (by decide +kernel) f1) fun t2 o2 => ?_
  rw [decide_eq_false hn] at o2
  exact refuse_now hver R hM o2 (s1.mono (by decide)) rfl

#trjitt_verify_axioms mem_run_host_dispatch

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
  refine OGo.trans (At.bc o1 (j := 497) (by decide +kernel) f1).liftM fun t2 o2 => ?_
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
  refine OGo.trans (At.bc o3 (j := 497) (by decide +kernel) f3).liftM fun t4 o4 => ?_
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
  refine OGo.trans (At.bc o5 (j := 497) (by decide +kernel) f5).liftM fun t6 o6 => ?_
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
  refine OGo.trans (At.bc o13 (j := 497) (by decide +kernel) e6).liftM fun t14 o14 => ?_
  by_cases c4 : z.G 13#5 = SYS_SOL_MEMCPY.toBitVec.setWidth 64
  rotate_left
  · rw [bne_iff_ne.mpr c4] at o14
    exact ((refuse_now hver R hM o14 (s6'.mono (by decide)) M6').mono (fun _ => .inl)).liftM
  rw [bne_eq_false_iff_eq.mpr c4] at o14
  -- `sol_memcpy_` may not overlap
  have half : ∀ {k : Nat} {a b : BitVec 5} {x y : UInt64} {z' : Sy} {t' : ArmState} (ha : R2 14#5 a b),
      Sub k ([subR 14#5 a b ha, cmpR 14#5 4#5].map I.op) →
      Sub (k + 2) [encodeBcond Cond.cc (dist 19 (k + 2) 497)] →
      k + 2 < 498 → At base k z' t' → Same [14#5, 15#5] z.G z'.G → z'.M = z.M →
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
    refine Go.trans (At.bc q1 (j := 497) w2 f ⟨hk, by decide⟩) fun v2 q2 => ?_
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

#trjitt_verify_axioms split16
#trjitt_verify_axioms stack_limit
#trjitt_verify_axioms stackRecheck_run
#trjitt_verify_axioms compare_op
#trjitt_verify_axioms mem_run


/-! ## Progress through the flat tables -/

/-- The active read or write row at x29 covers the entire slice. The high
    half of each 16-byte row is its effective length, which can be shorter
    than the guest region (for example before copy-on-write). -/
def FlatSlice (F : Nat) (M : Memory) (wr : Bool) (v : UInt64) (n : Nat) : Prop :=
  v.toNat / 2 ^ 32 < 5 ∧ v.toNat % 2 ^ 32 + n ≤
    ((Memory.read_bytes 16 (BitVec.ofNat 64 F +
      BitVec.ofNat 64 ((if wr then 80 else 0) + v.toNat / 2 ^ 32 * 16)) M).extractLsb' 64 64).toNat

private theorem FlatSlice.push {M M' : Memory} {wr : Bool} {v : UInt64}
    (h : FlatSlice F M wr v n) (fit : F + 160 ≤ 2 ^ 64)
    (same : ∀ a : BitVec 64, F ≤ a.toNat → a.toNat < F + 160 → M' a = M a) :
    FlatSlice F M' wr v n := by
  obtain ⟨ht, h⟩ := h
  refine ⟨ht, ?_⟩
  have off : (if wr then 80 else 0) + v.toNat / 2 ^ 32 * 16 ≤ 144 := by split <;> omega
  rw [read_same (M := M) (by decide) (fun i hi => same _ ?_ ?_)]
  · exact h
  all_goals rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

#trjitt_verify_axioms FlatSlice.push

/-- The flat path returns directly, without touching memory or searching the account table. -/
private theorem look_flat {F n j : Nat} (wr : Bool) (o : At base (lk wr) z t) (R : Ready ver env L m F z t) {va : UInt64} (hv : z.G 13#5 = va.toBitVec)
    (hn : (z.G 4#5).toNat = n) (h0 : 0 < n) (hlt : n < 4096) (hj : z.G 30#5 = base.at j) (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false)
    (fit : FlatSlice F z.M wr va n) :
    Go t (fun u => ∃ z', At base j z' u ∧ Same lclob z.G z'.G ∧ z'.M = z.M ∧
      WinPtr L m va.toNat n wr (z'.G 13#5)) := by
  obtain ⟨tag, cap⟩ := fit
  rw [← R.fp] at cap
  have hva := va.toNat_lt
  have e13 : (z.G 13#5).toNat = va.toNat := by rw [hv]; rfl
  refine Go.trans (o.code [ubfx 15#5 13#5 32 32, cmpI 15#5 4#12] (by cases wr <;> decide +kernel) ⟨trivial, trivial, trivial⟩) fun t1 o1 => ?_
  have f1 : (exec [ubfx 15#5 13#5 32 32, cmpI 15#5 4#12] z).F Cond.hi = some (decide (4 < va.toNat / 2 ^ 32)) := by
    refine (hi_of _ _).trans ?_
    show some (decide ((zeroExtend 64 4#12).toNat < (up z.G 15#5 (evalUbfx64 (.ofBitVec (z.G 13#5)) 32 32).toBitVec 15#5).toNat)) = _
    rw [up_self, high32, imm_toNat, e13, show (BitVec.ofNat 64 (va.toNat / 2 ^ 32)).toNat = va.toNat / 2 ^ 32 by rw [BitVec.toNat_ofNat]; omega]; rfl
  refine Go.trans (At.bc o1 (j := lk wr + 11) (by cases wr <;> decide +kernel) f1 (by cases wr <;> decide)) fun t2 o2 => ?_
  have ht : ¬ 4 < va.toNat / 2 ^ 32 := by omega
  simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte] at o2
  have x15 : up z.G 15#5 (evalUbfx64 (.ofBitVec (z.G 13#5)) 32 32).toBitVec 15#5 = BitVec.ofNat 64 (va.toNat / 2 ^ 32) := by rw [up_self, high32, e13]
  -- the entry of the band
  have hm2 : t2.mem = t.mem := o2.mem.trans o.mem.symm
  have T := tables_loaded (arena := arenaFor default L) (cfg := cfg) (R.mapped.frame (t := t2) (fun _ _ _ _ _ => congrFun hm2 _) (fun _ _ => congrFun hm2 _)) (by
      rw [o2.gpr, show (exec [ubfx 15#5 13#5 32 32, cmpI 15#5 4#12] z).G 29#5 = z.G 29#5 from rfl, R.fp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have := R.room; have hsc := R.wf.stack_canon; unfold HostSpan.canonicalLa48 la48UserLimit at hsc; omega)]
      exact R.tables.congr (fun _ _ _ => congrFun hm2 _)) (arenaFor_ptr default L) hg wr (va.toNat / 2 ^ 32) (by omega)
  dsimp only at T
  rw [o2.gpr, Arm64Walk.read_state, o2.mem, show (exec [ubfx 15#5 13#5 32 32, cmpI 15#5 4#12] z).G 29#5 = z.G 29#5 from rfl, show (exec [ubfx 15#5 13#5 32 32, cmpI 15#5 4#12] z).M = z.M from rfl] at T
  obtain ⟨T1, T2⟩ := T
  let l3 : List I := [addLsl 15#5 29#5 15#5 4#6, ldp 15#5 15#5 14#5 (tbl wr), ubfx 17#5 13#5 0 32, addR 17#5 17#5 4#5, cmpR 14#5 17#5]
  refine Go.trans (o2.code l3 (by cases wr <;> decide +kernel) ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩) fun t3 o3 => ?_
  have ea : z.G 29#5 + (BitVec.ofNat 64 (va.toNat / 2 ^ 32) <<< (4#6 : BitVec 6).toNat) + BitVec.signExtend 64 (tbl wr) <<< 3 =
      z.G 29#5 + BitVec.ofNat 64 ((if wr then 80 else 0) + va.toNat / 2 ^ 32 * 16) := by
    rw [BitVec.add_assoc]; congr 1
    have : va.toNat / 2 ^ 32 = 0 ∨ va.toNat / 2 ^ 32 = 1 ∨ va.toNat / 2 ^ 32 = 2 ∨ va.toNat / 2 ^ 32 = 3 ∨ va.toNat / 2 ^ 32 = 4 := by omega
    rcases this with h | h | h | h | h <;> rw [h] <;> cases wr <;> decide
  generalize hfull : Memory.read_bytes 16 (z.G 29#5 + BitVec.ofNat 64 ((if wr then 80 else 0) + va.toNat / 2 ^ 32 * 16)) z.M = full at T1 T2
  have rd : Memory.read_bytes 16 (up z.G 15#5 (evalUbfx64 (.ofBitVec (z.G 13#5)) 32 32).toBitVec 29#5 +
      (up z.G 15#5 (evalUbfx64 (.ofBitVec (z.G 13#5)) 32 32).toBitVec 15#5 <<< (4#6 : BitVec 6).toNat) + BitVec.signExtend 64 (tbl wr) <<< 3) z.M = full := by
    rw [x15, up_ne _ _ (by decide), ea, hfull]
  generalize hz3 : exec l3 (exec [ubfx 15#5 13#5 32 32, cmpI 15#5 4#12] z) = z3 at o3
  have q15 : z3.G 15#5 = extractLsb' 0 64 full := by rw [← hz3, ← rd]; rfl
  have q14 : z3.G 14#5 = extractLsb' 64 64 full := by rw [← hz3, ← rd]; rfl
  have q13 : z3.G 13#5 = z.G 13#5 := by rw [← hz3]; rfl
  have q17 : z3.G 17#5 = (evalUbfx64 (.ofBitVec (z.G 13#5)) 0 32).toBitVec + z.G 4#5 := by rw [← hz3]; rfl
  have qF : z3.F Cond.cc = some (decide ((z3.G 14#5).toNat < (z3.G 17#5).toNat)) := by rw [← hz3]; exact cc_of _ _
  have qM : z3.M = z.M := by rw [← hz3]; rfl
  have sm3 : Same lclob z.G z3.G := by
    rw [← hz3]
    exact (((((Same.refl _ _).up (rd := 15#5) (by decide) _).up (rd := 15#5) (by decide) _).up (rd := 15#5) (by decide) _).up (rd := 14#5) (by decide) _ |>.up (rd := 17#5) (by decide) _).up (rd := 17#5) (by decide) _
  have n17 : (z3.G 17#5).toNat = va.toNat % 2 ^ 32 + n := by
    rw [q17, low32, e13, BitVec.toNat_add, BitVec.toNat_ofNat, hn]; omega
  rw [n17] at qF
  refine Go.trans (At.bc o3 (j := lk wr + 11) (by cases wr <;> decide +kernel) qF (by cases wr <;> decide)) fun t4 o4 => ?_
  have hl : ¬ (z3.G 14#5).toNat < va.toNat % 2 ^ 32 + n := by
    rw [q14, ← hfull]; exact Nat.not_lt.mpr cap
  simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte] at o4
  refine Go.trans (o4.code [addR 13#5 15#5 13#5] (by cases wr <;> decide +kernel) ⟨trivial, trivial⟩) fun t5 o5 => ?_
  refine Go.mono (At.back o5 (by cases wr <;> decide +kernel) (j := j) ((sm3 _ (by decide)).trans hj)) fun u ou => ⟨_, ou, sm3.up (rd := 13#5) (by decide) _, qM, ?_⟩
  show WinPtr L m va.toNat n wr (up z3.G 13#5 (z3.G 15#5 + z3.G 13#5) 13#5)
  rw [up_self, q13, hv, show va.toBitVec = BitVec.ofNat 64 va.toNat by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hva]; rfl]
  exact entry_win (arenaFor_ptr default L) (by omega) h0 (fun h => q15.trans (T1 h)) (lim := z3.G 14#5) (Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat q14)) T2) (by omega)

#trjitt_verify_axioms look_flat

/-- The zero sentinel cannot be the host address of the first byte of a mapped slice. -/
private theorem win_nonzero {va : Nat} {wr : Bool} {p : BitVec 64}
    (w : WinPtr L m va n wr p) (hm : GuestMapped ver env L m t) (hn : 0 < n) : p ≠ 0#64 := by
  haveI := hm.policy_ok
  obtain ⟨o, hv, hne, lo, hi, -, he⟩ := w.region hm.ext_ok
  have owns := X64HostOracle.owns_of_valid (L := L) hv
  have hc := hm.owned_canon _ owns
  have h0 := hm.owned_nonnull _ owns
  rw [X64HostOracle.span_of_ne hne] at hc h0
  unfold HostSpan.canonicalLa48 la48UserLimit at hc
  dsimp only at hc h0
  intro hz
  have hz := congrArg BitVec.toNat hz
  rw [he, show ZellicX86.Addr.add (L.base o) (va - (X64HostOracle.regionOf m o).vaddr.toNat) =
    L.base o + BitVec.ofNat 64 (va - (X64HostOracle.regionOf m o).vaddr.toNat) from rfl, add_toNat (by omega)] at hz
  apply h0 (by omega)
  apply BitVec.eq_of_toNat_eq
  change _ + _ = 0 at hz
  show _ = 0
  omega

#trjitt_verify_axioms win_nonzero

private theorem find_flat {k n missLbl : Nat} (wr : Bool) {rv : BitVec 5} (o : At base k z t)
    (I : In ver env L0 L m F z0 z t) (hrv : rv ≠ 31#5) (hrv' : rv ∉ inClob)
    (h1 : Sub k [(movR 13#5 rv ⟨by decide, hrv⟩).op])
    (h2 : Sub (k + 1) [encodeBl (dist 26 (k + 1) (lk wr))])
    (h3 : Sub (k + 2) [encodeCbz64 13#5 (dist 19 (k + 2) missLbl)])
    (hk : k + 2 < 498 ∧ missLbl ≤ 498)
    {va : UInt64} (hv : z0.G rv = va.toBitVec) (hn : (z0.G 4#5).toNat = n) (h0 : 0 < n) (hlt : n < 4096)
    (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false)
    (fit : FlatSlice F z.M wr va n) :
    Go t (fun u => ∃ z', In ver env L0 L m F z0 z' u ∧ z'.M = z.M ∧
      At base (k + 3) z' u ∧ WinPtr L m va.toNat n wr (z'.G 13#5) ∧ z'.G 16#5 = z.G 16#5) := by
  refine Go.trans (o.code [movR 13#5 rv ⟨by decide, hrv⟩] h1 ⟨trivial, trivial⟩) fun t1 o1 => ?_
  refine Go.trans (At.bl o1 (j := lk wr) h2 ⟨by simp; omega, by cases wr <;> decide⟩) fun t2 o2 => ?_
  have o2 : At base (lk wr) ⟨up (up z.G 13#5 (z.G rv)) 30#5 (base.at (k + 2)), z.F, z.M⟩ t2 := o2
  generalize hz2 : (⟨up (up z.G 13#5 (z.G rv)) 30#5 (base.at (k + 2)), z.F, z.M⟩ : Sy) = z2 at o2
  have hG : z2.G = up (up z.G 13#5 (z.G rv)) 30#5 (base.at (k + 2)) := by rw [← hz2]
  have I2 : In ver env L0 L m F z0 z2 t2 := I.regs (o2.mem.trans (by rw [← hz2]; exact o.mem.symm)) (by rw [← hz2])
    (by rw [hG]; exact ((Same.refl _ _).up (rd := 13#5) (by decide) _).up (rd := 30#5) (by decide) _)
  refine Go.trans (look_flat (j := k + 2) wr o2 I2.ready (va := va) (n := n) ?_ ?_ h0 hlt (by rw [hG, up_self]) cfg hg (by rw [← hz2]; exact fit)) fun t3 ⟨z3, o3, s3, c3, f3⟩ => ?_
  · rw [hG, up_ne _ _ (by decide), up_self, I.same rv hrv', hv]
  · rw [hG, up_ne _ _ (by decide), up_ne _ _ (by decide), I.same _ (by decide), hn]
  have I3 := I2.regs (z' := z3) (t' := t3) (o3.mem.trans (c3.trans o2.mem.symm)) c3 (s3.mono (by decide))
  refine Go.mono (At.bz o3 (d := 13#5) (j := missLbl) h3 (by decide) hk) fun u o4 => ?_
  rw [ite_eq_right (win_nonzero f3 I3.ready.mapped h0)] at o4
  refine ⟨z3, I3.regs (o4.mem.trans o3.mem.symm) rfl (Same.refl _ _), c3.trans (by rw [← hz2]),
    o4, f3, (s3 _ (by decide)).trans ?_⟩
  rw [hG, up_ne _ _ (by decide), up_ne _ _ (by decide)]

#trjitt_verify_axioms find_flat

private theorem Ready.frame_fits (R : Ready ver env L m F z t) : F + 160 ≤ 2 ^ 64 := by
  have := R.room
  have hc := R.wf.stack_canon
  unfold HostSpan.canonicalLa48 la48UserLimit at hc
  omega

#trjitt_verify_axioms Ready.frame_fits

private theorem Answered.back {u : ArmState} (h : Answered ver env L c vm hash F base z u)
    (hs : Same [14#5, 15#5] z0.G z.G) (hM : z.M = z0.M) :
    Answered ver env L c vm hash F base z0 u := by
  have g : ∀ rn, rn ∉ ([14#5, 15#5] : List (BitVec 5)) → z.G rn = z0.G rn := hs
  obtain ⟨m', hh, S⟩ := h
  refine ⟨m', hh, { S with
    pc := S.pc.trans (g _ (by decide))
    cu := by rw [S.cu, g _ (by decide)]
    top := by rw [S.top, g _ (by decide)]
    gpr := fun rn hn => (S.gpr rn hn).trans (g rn fun e => hn (by revert e; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h) <;> simp [h]))
    above := fun a h1 h2 h3 => (S.above a (by rw [g 31#5 (by decide)]; exact h1) h2 h3).trans (congrFun hM a) }⟩

/-- A returned answer spends ten units, whereas the helper receives the original meter. -/
theorem Answered.not_refused {u : ArmState} (h : Answered ver env L c vm hash F base z u) :
    ¬ Refused ver env L vm.mem F base z u := by
  obtain ⟨_, _, S⟩ := h
  intro refused
  obtain ⟨z', o, same⟩ := refused.atEnd
  have eq := S.cu
  rw [o.gpr, same 12#5 (by decide)] at eq
  have e := congrArg BitVec.toNat eq
  rw [BitVec.toNat_sub, show (10#64 : BitVec 64).toNat = 10 from rfl] at e
  omega

#trjitt_verify_axioms Answered.back
#trjitt_verify_axioms Answered.not_refused

private theorem fill_flat (o : At base 181 z t) (E : Entry ver env L c vm F n z t)
    (dst : FlatSlice F z.M true (vm.getReg 1) n) :
    Go t (Answered ver env L c vm SYS_SOL_MEMSET F base z) := by
  have hlt : n < 4096 := by have := E.short; omega
  refine Go.trans (push_run o (by decide +kernel) E.ready E.room) fun t1 ⟨z1, o1, I1, tab⟩ => ?_
  refine Go.trans (find_flat (k := 182) (missLbl := 238) true o1 I1 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) E.r1 E.n4 E.pos hlt c.vm E.gaps
    (dst.push E.ready.frame_fits tab)) fun t2 ⟨z2, I2, _, o2, w1, _⟩ => ?_
  have hm := I2.ready.mapped
  obtain ⟨d, off, W, hwr, hoff, hv, hp, hfit⟩ := write_slice hm E.gaps w1 E.pos E.n3
  refine Go.trans (o2.code [ubfx 15#5 3#5 0 8, addLsl 15#5 15#5 15#5 8#6, addLsl 15#5 15#5 15#5 16#6, addLsl 15#5 15#5 15#5 32#6, movR 14#5 4#5] (by decide +kernel)
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩) fun t3 o3 => ?_
  generalize hz3 : exec [ubfx 15#5 3#5 0 8, addLsl 15#5 15#5 15#5 8#6, addLsl 15#5 15#5 15#5 16#6, addLsl 15#5 15#5 15#5 32#6, movR 14#5 4#5] z2 = z3 at o3
  have s3 : Same [14#5, 15#5] z2.G z3.G := by
    rw [← hz3]
    exact ((((Same.refl _ _).up (rd := 15#5) (by decide) _).up (rd := 15#5) (by decide) _).up (rd := 15#5) (by decide) _ |>.up (rd := 15#5) (by decide) _).up (rd := 14#5) (by decide) _
  have M3 : z3.M = z2.M := by rw [← hz3]; rfl
  have g3 : z2.G 3#5 = (vm.getReg 2).toBitVec := (I2.same _ (by decide)).trans E.r2
  have g15 : ∀ i, i < 8 → (z3.G 15#5).extractLsByte i = (vm.getReg 2).toBitVec.setWidth 8 := fun i hi => by
    rw [← spread_byte (vm.getReg 2).toBitVec hi, ← low8, ← g3, ← hz3]; rfl
  refine Go.trans (fill_run (D := z2.G 13#5) o3 (s3 _ (by decide)) g15 (by rw [← hz3]; show z2.G 4#5 = _; rw [I2.same _ (by decide)]; exact E.g4) hlt (win_fits w1 hm)) fun t4 ⟨z4, o4, d4, s4⟩ => ?_
  have I3 : In ver env L L vm.mem F z z3 t3 := I2.regs (o3.mem.trans (M3.trans o2.mem.symm)) M3 (s3.mono (by decide))
  refine Go.mono (serve_run (data := fillBytes (d.region vm.mem).data off n (vm.getReg 2).toUInt8) o4 I3 o3.mem s4 hv hfit (fillBytes_size _ off n _) (fun i hi => ?_)
    (fun j hj ho => ?_) (hp ▸ d4)) fun u S => ⟨_, fill_answer E.cu0 E.cu E.n3 E.pos E.short W hwr, S⟩
  · rw [fill_get hoff, ite_eq_left (by omega)]; rfl
  · rw [fill_get hoff, ite_eq_right (by omega)]

#trjitt_verify_axioms fill_flat

/-- Both directions of memmove are allowed. Only memcpy needs disjoint operands. -/
private theorem copy_flat
    (hh : hash = SYS_SOL_MEMCPY ∨ hash = SYS_SOL_MEMMOVE)
    (hap : hash = SYS_SOL_MEMCPY → ¬ absDiffU64 (vm.getReg 1) (vm.getReg 2) < vm.getReg 3)
    (o : At base 30 z t) (E : Entry ver env L c vm F n z t)
    (dst : FlatSlice F z.M true (vm.getReg 1) n) (src : FlatSlice F z.M false (vm.getReg 2) n) :
    Go t (Answered ver env L c vm hash F base z) := by
  have hlt : n < 4096 := by have := E.short; omega
  refine Go.trans (push_run o (by decide +kernel) E.ready E.room) fun t1 ⟨z1, o1, I1, tab⟩ => ?_
  refine Go.trans (find_flat (k := 31) (missLbl := 238) true o1 I1 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) E.r1 E.n4 E.pos hlt c.vm E.gaps
    (dst.push E.ready.frame_fits tab)) fun t2 ⟨z2, I2, M2, o2, w1, _⟩ => ?_
  refine Go.trans (o2.code [movR 16#5 13#5] (by decide +kernel) ⟨trivial, trivial⟩) fun t3 o3 => ?_
  have I3 : In ver env L L vm.mem F z (exec [movR 16#5 13#5] z2) t3 :=
    I2.regs (o3.mem.trans o2.mem.symm) rfl ((Same.refl _ _).up (rd := 16#5) (by decide) _)
  have src2 : FlatSlice F z2.M false (vm.getReg 2) n := by rw [M2]; exact src.push E.ready.frame_fits tab
  refine Go.trans (find_flat (k := 35) (missLbl := 452) false o3 I3 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) E.r2 E.n4 E.pos hlt c.vm E.gaps src2)
    fun t4 ⟨z4, I4, _, o4, w2', h16⟩ => ?_
  have w1' : WinPtr L vm.mem (vm.getReg 1).toNat n true (z4.G 16#5) := by
    rw [h16.trans (up_self z2.G 16#5 (z2.G 13#5))]; exact w1
  generalize hD : z4.G 16#5 = D at w1'
  generalize hS : z4.G 13#5 = S at w2'
  have hm4 := I4.ready.mapped
  have fD := win_fits w1' hm4
  have fS := win_fits w2' hm4
  obtain ⟨d, off, W, hwr, hoff, hv, hp, hfit⟩ := write_slice hm4 E.gaps w1' E.pos E.n3
  obtain ⟨buf, so, R, hso, hrd⟩ := read_slice hm4 E.gaps w2' E.pos E.n3
  -- which way (`38..41`: `mov x14, x4; sub x15, x16, x13; cmp x15, x14; b.cc 99`)
  refine Go.trans (o4.code [movR 14#5 4#5, subR 15#5 16#5 13#5, cmpR 15#5 14#5] (by decide +kernel) ⟨trivial, trivial, trivial, trivial⟩) fun t5 o5 => ?_
  generalize hz5 : exec [movR 14#5 4#5, subR 15#5 16#5 13#5, cmpR 15#5 14#5] z4 = z5 at o5
  have s5 : Same [14#5, 15#5] z4.G z5.G := by rw [← hz5]; exact ((Same.refl _ _).up (rd := 14#5) (by decide) _).up (rd := 15#5) (by decide) _
  have M5 : z5.M = z4.M := by rw [← hz5]; rfl
  have g14 : z5.G 14#5 = BitVec.ofNat 64 n := by
    rw [← hz5]; show z4.G 4#5 = _; rw [I4.same _ (by decide)]; exact E.g4
  have g15 : z5.G 15#5 = D - S := by rw [← hz5, ← hD, ← hS]; rfl
  have f5 : z5.F Cond.cc = some (decide ((D - S).toNat < n)) := by
    have : z5.F Cond.cc = some (decide ((z5.G 15#5).toNat < (z5.G 14#5).toNat)) := by rw [← hz5]; exact cc_of _ _
    rw [this, g15, g14, nat64 hlt]
  have g13 : z5.G 13#5 = S := (s5 _ (by decide)).trans hS
  have g16 : z5.G 16#5 = D := (s5 _ (by decide)).trans hD
  have hsub : (D - S).toNat = (2 ^ 64 - S.toNat + D.toNat) % 2 ^ 64 := BitVec.toNat_sub _ _
  have dlt := D.isLt
  have slt := S.isLt
  have np := E.pos
  have fin : ∀ {z6 z7 : Sy} {t6 t7 : ArmState}, At base 228 z7 t7 → t6.mem = z6.M → z6.M = z4.M → Same [13#5, 14#5, 15#5, 16#5] z4.G z6.G → Done z6.M z7.M D (bytesAt z6.M S) 0 n → Same clob z6.G z7.G →
      Go t7 (Answered ver env L c vm hash F base z) := by
    intro z6 z7 t6 t7 o7 hm6 M6 s6 hd s7
    have I6 : In ver env L L vm.mem F z z6 t6 := I4.regs (hm6.trans (M6.trans o4.mem.symm)) M6 (s6.mono (by decide))
    refine Go.mono (serve_run (data := blitBytesSlice (d.region vm.mem).data off buf so n) o7 I6 hm6 s7 hv hfit blit_size (fun i hi => ?_)
      (fun j hj ho => blit_out hso hoff (by rw [blit_size] at hj; exact hj) ho) (hp ▸ hd)) fun u S7 => ⟨_, ?_, S7⟩
    · rw [blit_in hso hoff hi, ← hrd i hi, o4.mem, M6]
    · exact copy_answer hh E.cu0 E.cu E.n3 E.pos E.short hap R W hwr
  refine Go.trans (At.bc o5 (j := 99) (by decide +kernel) f5) fun t6 o6 => ?_
  by_cases hdir : (D - S).toNat < n
  · simp only [hdir, decide_true, ↓reduceIte] at o6
    refine Go.trans (o6.code [addR 13#5 13#5 14#5, addR 16#5 16#5 14#5] (by decide +kernel) ⟨trivial, trivial, trivial⟩) fun t7 o7 => ?_
    generalize hz7 : exec [addR 13#5 13#5 14#5, addR 16#5 16#5 14#5] z5 = z7 at o7
    have s7 : Same [13#5, 16#5] z5.G z7.G := by rw [← hz7]; exact ((Same.refl _ _).up (rd := 13#5) (by decide) _).up (rd := 16#5) (by decide) _
    have M7 : z7.M = z5.M := by rw [← hz7]; rfl
    refine Go.trans (down_run (S := S) (D := D) o7 (by rw [← hz7]; show z5.G 13#5 + z5.G 14#5 = _; rw [g13, g14]) (by rw [← hz7]; show z5.G 16#5 + z5.G 14#5 = _; rw [g16, g14])
      ((s7 _ (by decide)).trans g14) hlt fS fD (by omega)) fun t8 ⟨z8, o8, d8, s8⟩ => ?_
    exact Go.trans (At.b o8 (j := 228) (by decide +kernel)) fun t9 o9 => fin o9 o7.mem (M7.trans M5) ((s5.mono (by decide)).trans (s7.mono (by decide))) d8 s8
  · simp only [hdir, decide_false, Bool.false_eq_true, ↓reduceIte] at o6
    refine Go.trans (up_run (S := S) (D := D) o6 g13 g16 g14 hlt fS fD (by omega)) fun t8 ⟨z8, o8, d8, s8⟩ => ?_
    exact Go.trans (At.b o8 (j := 228) (by decide +kernel)) fun t9 o9 => fin o9 o6.mem M5 (s5.mono (by decide)) d8 s8

#trjitt_verify_axioms copy_flat


private theorem compare_flat (o : At base 138 z t) (E : Entry ver env L c vm F n z t)
    (a : FlatSlice F z.M false (vm.getReg 1) n) (b : FlatSlice F z.M false (vm.getReg 2) n)
    (band : (vm.getReg 4).toNat / 2 ^ 32 = 2) (aligned : (vm.getReg 4).toNat % 4 = 0)
    (cap : (vm.getReg 4).toNat % 2 ^ 32 + 4 ≤ (Memory.read_bytes 8 (BitVec.ofNat 64 F + BitVec.ofNat 64 120) z.M).toNat) :
    Go t (Answered ver env L c vm SYS_SOL_MEMCMP F base z) := by
  have hfitF := E.ready.frame_fits
  rw [← E.ready.fp] at cap
  have hlt : n < 4096 := by have := E.short; omega
  have h4 : (z.G 5#5).toNat = (vm.getReg 4).toNat := by rw [E.r4]; rfl
  -- the place of the result
  refine Go.trans (o.code [ubfx 14#5 5#5 32 32, cmpI 14#5 2#12] (by decide +kernel) ⟨trivial, trivial, trivial⟩) fun t1 o1 => ?_
  have f1 : (exec [ubfx 14#5 5#5 32 32, cmpI 14#5 2#12] z).F Cond.ne = some (BitVec.ofNat 64 ((vm.getReg 4).toNat / 2 ^ 32) != zeroExtend 64 2#12) := by
    rw [← h4, ← high32]; rfl
  refine Go.trans (At.bc o1 (j := 497) (by decide +kernel) f1) fun t2 o2 => ?_
  have s1 : Same [14#5, 15#5] z.G (exec [ubfx 14#5 5#5 32 32, cmpI 14#5 2#12] z).G := (Same.refl _ _).up (rd := 14#5) (by decide) _
  rw [band, show (BitVec.ofNat 64 2 != zeroExtend 64 2#12) = false from rfl] at o2
  generalize hz1 : exec [ubfx 14#5 5#5 32 32, cmpI 14#5 2#12] z = z1 at o2 s1
  have M1 : z1.M = z.M := by rw [← hz1]; rfl
  refine Go.trans (o2.code [ubfx 14#5 5#5 0 2] (by decide +kernel) ⟨trivial, trivial⟩) fun t3 o3 => ?_
  have s2 : Same [14#5, 15#5] z.G (exec [ubfx 14#5 5#5 0 2] z1).G := s1.up (rd := 14#5) (by decide) _
  refine Go.trans (At.bnz o3 (d := 14#5) (j := 497) (by decide +kernel)) fun t4 o4 => ?_
  have g14 : (exec [ubfx 14#5 5#5 0 2] z1).G 14#5 = BitVec.ofNat 64 ((vm.getReg 4).toNat % 4) := by
    rw [← h4, ← s1 5#5 (by decide)]; exact (up_self z1.G 14#5 _).trans (low2 _)
  rw [g14, aligned, ite_eq_right (fun h => h rfl)] at o4
  generalize hz2 : exec [ubfx 14#5 5#5 0 2] z1 = z2 at o4 s2
  have M2 : z2.M = z.M := by rw [← hz2]; exact M1
  refine Go.trans (o4.code [ubfx 14#5 5#5 0 32, addI 14#5 14#5 4#12, ldr 15#5 29#5 .b8 15#12, cmpR 15#5 14#5] (by decide +kernel) ⟨trivial, trivial, trivial, trivial, trivial⟩) fun t5 o5 => ?_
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
  refine Go.trans (At.bc o5 (j := 497) (by decide +kernel) f3) fun t6 o6 => ?_
  rw [hw] at cap
  have hl := Nat.not_lt.mpr cap
  rw [decide_eq_false hl] at o6
  have E' := E.move s3 M3 o6.mem
  have hfit3 : (vm.getReg 4).toNat % 2 ^ 32 + 4 ≤ (Memory.read_bytes 8 (z3.G 29#5 + BitVec.ofNat 64 120) z3.M).toNat := by
    rw [M3, s3 29#5 (by decide), hw]; exact Nat.not_lt.mp hl
  -- the operands
  suffices h : Go t6 (Answered ver env L c vm SYS_SOL_MEMCMP F base z3) from h.mono fun u h => h.back s3 M3
  refine Go.trans (push_run o6 (by decide +kernel) E'.ready E'.room) fun p1 ⟨y1, q1, I1, htab1⟩ => ?_
  have a1 : FlatSlice F y1.M false (vm.getReg 1) n := by
    apply FlatSlice.push _ hfitF htab1
    rw [M3]; exact a
  refine Go.trans (find_flat (k := 149) (missLbl := 466) false q1 I1 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) E'.r1 E'.n4 E.pos hlt c.vm E.gaps a1)
    fun p2 ⟨y2, I2, M2', q2, w1, _⟩ => ?_
  refine Go.trans (q2.code [movR 16#5 13#5] (by decide +kernel) ⟨trivial, trivial⟩) fun p3 q3 => ?_
  have I3 : In ver env L L vm.mem F z3 (exec [movR 16#5 13#5] y2) p3 :=
    I2.regs (q3.mem.trans q2.mem.symm) rfl ((Same.refl _ _).up (rd := 16#5) (by decide) _)
  have b2 : FlatSlice F y2.M false (vm.getReg 2) n := by
    rw [M2']
    apply FlatSlice.push _ hfitF htab1
    rw [M3]; exact b
  refine Go.trans (find_flat (k := 153) (missLbl := 478) false q3 I3 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) E'.r2 E'.n4 E.pos hlt c.vm E.gaps b2)
    fun p4 ⟨y4, I4, M4, q4, w2, h16⟩ => ?_
  refine compare_found E' band aligned I4 q4 ?_ w2 ?_
  · rw [h16.trans (up_self y2.G 16#5 (y2.G 13#5))]; exact w1
  · have hm4 : y4.M = y1.M := M4.trans M2'
    rw [stackWord_congr (I4.same 29#5 (by decide)) E'.ready.fp hfitF
      (fun a lo hi => (congrFun hm4 a).trans (htab1 a lo hi))]
    exact hfit3

#trjitt_verify_axioms compare_flat


/-- Hash-specific flat-table bounds. The result of a comparison must fit
    the aligned stack slot. Only memcpy checks both address differences. -/
def FlatArgs (F : Nat) (M : Memory) (vm : VmState) (hash : UInt32) : Prop :=
  let n := (vm.getReg 3).toNat
  if hash = SYS_SOL_MEMCMP then
    FlatSlice F M false (vm.getReg 1) n ∧ FlatSlice F M false (vm.getReg 2) n ∧
    (vm.getReg 4).toNat / 2 ^ 32 = 2 ∧ (vm.getReg 4).toNat % 4 = 0 ∧
    (vm.getReg 4).toNat % 2 ^ 32 + 4 ≤ (Memory.read_bytes 8 (BitVec.ofNat 64 F + BitVec.ofNat 64 120) M).toNat
  else if hash = SYS_SOL_MEMSET then FlatSlice F M true (vm.getReg 1) n
  else
    FlatSlice F M true (vm.getReg 1) n ∧ FlatSlice F M false (vm.getReg 2) n ∧
    (hash = SYS_SOL_MEMMOVE ∨ (hash = SYS_SOL_MEMCPY ∧
      n ≤ (vm.getReg 1 - vm.getReg 2).toNat ∧ n ≤ (vm.getReg 2 - vm.getReg 1).toNat))

/-- From the first word, a permitted, funded call on nonempty flat slices returns
    with the built-in handler's answer, using only ISA steps. The comparisons
    inspect all of x13, so the hash must be zero-extended. -/
theorem mem_run_served
    (o : At base 0 z t) (R : Ready ver env L vm.mem F z t) (hM : t.mem = z.M)
    (room : env.stack.base.toNat + 160 ≤ (z.G 31#5).toNat) (hg : c.vm.enableStackFrameGaps = false)
    (h1 : z.G 2#5 = (vm.getReg 1).toBitVec) (h2 : z.G 3#5 = (vm.getReg 2).toBitVec)
    (h3 : z.G 4#5 = (vm.getReg 3).toBitVec) (h4 : z.G 5#5 = (vm.getReg 4).toBitVec)
    (h12 : z.G 12#5 = vm.cu.toBitVec) (h13 : z.G 13#5 = hash.toBitVec.setWidth 64)
    (hl : Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) z.M = memLeaveWord)
    (hcu : 0 ≤ vm.cu.toInt) (fund : 10 ≤ vm.cu.toUInt64.toNat)
    (pos : 0 < (vm.getReg 3).toNat) (short : (vm.getReg 3).toNat < 2750)
    (args : FlatArgs F z.M vm hash) :
    Go t (fun u => Answered ver env L c vm hash F base z u ∧ ¬ Refused ver env L vm.mem F base z u) := by
  refine Go.mono (Q := Answered ver env L c vm hash F base z) ?_ (fun _ h => ⟨h, h.not_refused⟩)
  have E0 : Entry ver env L c vm F (vm.getReg 3).toNat z t :=
    ⟨R, hM, room, hg, h1, h2, h3, h4, rfl, pos, short, hcu, fund⟩
  have n3 : (z.G 4#5).toNat = (vm.getReg 3).toNat := by rw [h3]; rfl
  -- the leave
  refine Go.trans (o.code [ldr 14#5 0#5 .b8 24#12, cmn2 14#5] (by decide +kernel) ⟨trivial, trivial, trivial⟩) fun t1 o1 => ?_
  have f1 : (exec [ldr 14#5 0#5 .b8 24#12, cmn2 14#5] z).F Cond.ne = some (!decide (Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) z.M = memLeaveWord)) := by
    show some (!decide (setWidth 64 (Memory.read_bytes 8 (z.G 0#5 + BitVec.ofNat 64 0xC0) z.M) = 0xFFFFFFFFFFFFFFFE#64)) = _
    rw [BitVec.setWidth_eq, R.ctx]
  have s1 : Same [14#5, 15#5] z.G (exec [ldr 14#5 0#5 .b8 24#12, cmn2 14#5] z).G := (Same.refl _ _).up (rd := 14#5) (by decide) _
  refine Go.trans (At.bc o1 (j := 497) (by decide +kernel) f1) fun t2 o2 => ?_
  rw [decide_eq_true hl] at o2
  generalize hz1 : exec [ldr 14#5 0#5 .b8 24#12, cmn2 14#5] z = z1 at o2 s1
  have M1 : z1.M = z.M := by rw [← hz1]; rfl
  -- the meter
  refine Go.trans (o2.code [cmpI 12#5 10#12] (by decide +kernel) ⟨trivial, trivial⟩) fun t3 o3 => ?_
  have f3 : (exec [cmpI 12#5 10#12] z1).F Cond.cc = some (decide (vm.cu.toUInt64.toNat < 10)) := by
    refine (cc_of _ _).trans ?_
    rw [s1 12#5 (by decide), h12, imm_toNat]; rfl
  refine Go.trans (At.bc o3 (j := 497) (by decide +kernel) f3) fun t4 o4 => ?_
  rw [decide_eq_false (Nat.not_lt.mpr fund)] at o4
  -- the length
  refine Go.trans (o4.code [subI 14#5 4#5 1#12, cmpI 14#5 2749#12] (by decide +kernel) ⟨trivial, trivial, trivial⟩) fun t5 o5 => ?_
  generalize hz2 : exec [subI 14#5 4#5 1#12, cmpI 14#5 2749#12] (exec [cmpI 12#5 10#12] z1) = z2 at o5
  have s2 : Same [14#5, 15#5] z.G z2.G := by rw [← hz2]; exact s1.up (rd := 14#5) (by decide) _
  have M2 : z2.M = z.M := by rw [← hz2]; exact M1
  have f5 : z2.F Cond.cs = some (decide (2749 ≤ ((vm.getReg 3).toBitVec - 1#64).toNat)) := by
    have : z2.F Cond.cs = some (decide ((zeroExtend 64 2749#12).toNat ≤ (z1.G 4#5 - zeroExtend 64 1#12).toNat)) := by rw [← hz2]; exact cs_of _ _
    rw [this, s1 4#5 (by decide), h3, imm_toNat]; rfl
  refine Go.trans (At.bc o5 (j := 497) (by decide +kernel) f5) fun t6 o6 => ?_
  have hn : ¬ 2749 ≤ ((vm.getReg 3).toBitVec - 1#64).toNat := by
    have e : ((vm.getReg 3).toBitVec - 1#64).toNat =
      (2 ^ 64 - 1 + (vm.getReg 3).toNat) % 2 ^ 64 := BitVec.toNat_sub _ _
    omega
  rw [decide_eq_false hn] at o6
  have hlow : (z.G 13#5).setWidth 32 = hash.toBitVec := by
    rw [h13]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have := hash.toBitVec.isLt
    omega
  unfold FlatArgs at args
  dsimp only at args
  -- the four comparisons
  refine Go.trans (hash_run (h := SYS_SOL_MEMCMP) (by decide) (by decide +kernel) o6) fun t7 ⟨z3, o7, s3, M3, e3, _⟩ => ?_
  have s3' := s2.trans (s3.mono (by decide))
  rw [s2 13#5 (by decide)] at e3
  refine Go.trans (At.bc o7 (j := 138) (by decide +kernel) e3) fun t8 o8 => ?_
  by_cases c1 : hash = SYS_SOL_MEMCMP
  · rw [ite_eq_left c1] at args
    subst hash
    rw [beq_iff_eq.mpr h13] at o8
    have M := M3.trans M2
    rw [← M] at args
    obtain ⟨a, b, band, align, cap⟩ := args
    exact (compare_flat o8 (E0.move s3' M o8.mem) a b band align cap).mono fun _ h => h.back s3' M
  rw [ite_eq_right c1] at args
  rw [beq_eq_false_iff_ne.mpr (fun e => c1 (hash_eq hlow e))] at o8
  refine Go.trans (hash_run (h := SYS_SOL_MEMSET) (by decide) (by decide +kernel) o8) fun t9 ⟨z4, o9, s4, M4, e4, _⟩ => ?_
  have s4' := s3'.trans (s4.mono (by decide))
  rw [s3' 13#5 (by decide)] at e4
  refine Go.trans (At.bc o9 (j := 181) (by decide +kernel) e4) fun t10 o10 => ?_
  by_cases c2 : hash = SYS_SOL_MEMSET
  · rw [ite_eq_left c2] at args
    subst hash
    rw [beq_iff_eq.mpr h13] at o10
    have M := M4.trans (M3.trans M2)
    rw [← M] at args
    exact (fill_flat o10 (E0.move s4' M o10.mem) args).mono fun _ h => h.back s4' M
  rw [ite_eq_right c2] at args
  rw [beq_eq_false_iff_ne.mpr (fun e => c2 (hash_eq hlow e))] at o10
  obtain ⟨dst, src, which⟩ := args
  refine Go.trans (hash_run (h := SYS_SOL_MEMMOVE) (by decide) (by decide +kernel) o10) fun t11 ⟨z5, o11, s5, M5, e5, _⟩ => ?_
  have s5' := s4'.trans (s5.mono (by decide))
  have M5' : z5.M = z.M := M5.trans (M4.trans (M3.trans M2))
  rw [s4' 13#5 (by decide)] at e5
  refine Go.trans (At.bc o11 (j := 30) (by decide +kernel) e5) fun t12 o12 => ?_
  rcases which with hmove | ⟨hcopy, d1, d2⟩
  · subst hash
    rw [beq_iff_eq.mpr h13] at o12
    rw [← M5'] at dst src
    exact (copy_flat (.inr rfl) (fun h => absurd h (by decide)) o12
      (E0.move s5' M5' o12.mem) dst src).mono fun _ h => h.back s5' M5'
  subst hash
  rw [h13, show (SYS_SOL_MEMCPY.toBitVec.setWidth 64 == SYS_SOL_MEMMOVE.toBitVec.setWidth 64) = false by decide] at o12
  refine Go.trans (hash_run (h := SYS_SOL_MEMCPY) (by decide) (by decide +kernel) o12) fun t13 ⟨z6, o13, s6, M6, _, e6⟩ => ?_
  have s6' := s5'.trans (s6.mono (by decide))
  have M6' : z6.M = z.M := M6.trans M5'
  rw [s5' 13#5 (by decide)] at e6
  refine Go.trans (At.bc o13 (j := 497) (by decide +kernel) e6) fun t14 o14 => ?_
  rw [bne_eq_false_iff_eq.mpr h13] at o14
  -- `sol_memcpy_` may not overlap
  have half : ∀ {k : Nat} {a b : BitVec 5} {x y : UInt64} {z' : Sy} {t' : ArmState} (ha : R2 14#5 a b),
      Sub k ([subR 14#5 a b ha, cmpR 14#5 4#5].map I.op) →
      Sub (k + 2) [encodeBcond Cond.cc (dist 19 (k + 2) 497)] →
      k + 2 < 498 → At base k z' t' → Same [14#5, 15#5] z.G z'.G → z'.M = z.M →
      a ∉ ([14#5, 15#5] : List (BitVec 5)) → b ∉ ([14#5, 15#5] : List (BitVec 5)) →
      z.G a = x.toBitVec → z.G b = y.toBitVec →
      (vm.getReg 3).toNat ≤ (x - y).toNat →
      Go t' (fun u => ∃ z'', At base (k + 3) z'' u ∧ Same [14#5, 15#5] z.G z''.G ∧ z''.M = z.M) := by
    intro k a b x y z' t' ha w1 w2 hk o s M na nb hx hy apart
    refine Go.trans (o.code [subR 14#5 a b ha, cmpR 14#5 4#5] w1 ⟨trivial, trivial, trivial⟩) fun v1 q1 => ?_
    have f : (exec [subR 14#5 a b ha, cmpR 14#5 4#5] z').F Cond.cc = some (decide ((x - y).toNat < (vm.getReg 3).toNat)) := by
      refine (cc_of _ _).trans ?_
      show some (decide ((up z'.G 14#5 (z'.G a - z'.G b) 14#5).toNat < (z'.G 4#5).toNat)) = _
      rw [up_self, s a na, s b nb, hx, hy, s 4#5 (by decide), n3]; rfl
    have s' : Same [14#5, 15#5] z.G (exec [subR 14#5 a b ha, cmpR 14#5 4#5] z').G := s.up (rd := 14#5) (by decide) _
    refine Go.trans (At.bc q1 (j := 497) w2 f ⟨hk, by decide⟩) fun v2 q2 => ?_
    rw [decide_eq_false (Nat.not_lt.mpr apart)] at q2
    exact Go.refl ⟨_, q2, s', M⟩
  refine Go.trans (half (k := 24) (a := 2#5) (b := 3#5) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide) o14 s6' M6' (by decide) (by decide) h1 h2 d1) fun _ ⟨_, o15, s7, M7⟩ => ?_
  refine Go.trans (half (k := 27) (a := 3#5) (b := 2#5) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide) o15 s7 M7 (by decide) (by decide) h2 h1 d2) fun _ ⟨_, o16, s8, M8⟩ => ?_
  rw [← M8] at dst src
  refine (copy_flat (.inl rfl) (fun _ => ?_) o16 (E0.move s8 M8 o16.mem) dst src).mono fun _ h => h.back s8 M8
  unfold absDiffU64
  rw [UInt64.lt_iff_toNat_lt]
  split <;> omega

#trjitt_verify_axioms mem_run_served

end Trjitt.Backend.Arm64MemRoutine
