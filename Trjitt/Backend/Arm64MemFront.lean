-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64MemOps

/-!
# The routine as one step of the handler

`mem_run`: entered with any hash and any registers, the routine either refuses, with everything as it was, or the host asked for
such answers (`ctx.halt_pc`) and the routine did what the built-in handler does.
-/

namespace Trjitt.Backend.Arm64MemRoutine

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64Cold Trjitt.Backend.BitVecBridges
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.IndexedWinGuard
open Trjitt.Backend.X64HostOracle (HostLayout span)
open Trjitt.Backend.X64OpSimMem (WinPtr)
open Trjitt.SvmSyscalls Trjitt.Backend.MemSyscalls

set_option autoImplicit false

variable {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {F n : Nat} {base : Site} {z0 z : Sy} {t : ArmState} {c : SyscallCfg} {vm : VmState} {hash : UInt32}

/-! ## The compare -/

theorem split16 (a : BitVec 64) (M : Memory) : Memory.read_bytes 16 a M = two (Memory.read_bytes 8 a M) (Memory.read_bytes 8 (a + 8#64) M) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold two
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_append, Memory.getLsbD_read_bytes (by decide), Memory.getLsbD_read_bytes (by decide), Memory.getLsbD_read_bytes (by decide)]
  by_cases h : j < 64
  · simp [h, hj, show j < 8 * 8 by omega]
  · simp only [h, decide_false, cond_false, hj, decide_true, Bool.true_and, show j - 64 < 8 * 8 by omega]
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, show 8 + (j - 64) / 8 = j / 8 by omega, show (j - 64) % 8 = j % 8 by omega]
    simp

/-- The stack's entry of the table for stores. -/
theorem stack_entry (R : Ready ver env L m F z t) (hM : t.mem = z.M) (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false) :
    ((mkRegionTableEntry ver cfg (arenaFor default L) m true 2).effLen ≠ 0 →
      Memory.read_bytes 8 (z.G 29#5 + BitVec.ofNat 64 112) z.M = (mkRegionTableEntry ver cfg (arenaFor default L) m true 2).adjBase) ∧
    Memory.read_bytes 8 (z.G 29#5 + BitVec.ofNat 64 120) z.M = (mkRegionTableEntry ver cfg (arenaFor default L) m true 2).effLen.toBitVec := by
  -- a state whose `x29` is the table's address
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
  · refine Eq.trans ?_ ((pair_hi _ _).symm.trans T2)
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

/-- **`sol_memcmp_`** from its first word. -/
theorem compare_op (o : At base 138 z t) (E : Entry ver env L c vm F n z t) : Go t (Out ver env L c vm SYS_SOL_MEMCMP base z) := by
  have hlt : n < 4096 := by have := E.short; omega
  have h4 : (z.G 5#5).toNat = (vm.getReg 4).toNat := by rw [E.r4]; rfl
  have lt4 := (vm.getReg 4).toNat_lt
  -- the place of the result
  refine Go.trans (o.code [ubfx 14#5 5#5 32 32, cmpI 14#5 2#12] (by decide +kernel) ⟨trivial, trivial, trivial⟩) fun t1 o1 => ?_
  have f1 : (exec [ubfx 14#5 5#5 32 32, cmpI 14#5 2#12] z).F Cond.ne = some (BitVec.ofNat 64 ((vm.getReg 4).toNat / 2 ^ 32) != zeroExtend 64 2#12) := by
    rw [← h4, ← high32]; rfl
  refine Go.trans (At.bc o1 (j := 430) (by decide +kernel) f1) fun t2 o2 => ?_
  have s1 : Same [14#5, 15#5] z.G (exec [ubfx 14#5 5#5 32 32, cmpI 14#5 2#12] z).G := (Same.refl _ _).up (rd := 14#5) (by decide) _
  by_cases hb : BitVec.ofNat 64 ((vm.getReg 4).toNat / 2 ^ 32) = zeroExtend 64 2#12
  rotate_left
  · rw [show (BitVec.ofNat 64 ((vm.getReg 4).toNat / 2 ^ 32) != zeroExtend 64 2#12) = true by rw [bne_iff_ne]; exact hb] at o2
    exact Go.refl (.inl (refuse_now o2 (s1.mono (by decide)) rfl))
  rw [show (BitVec.ofNat 64 ((vm.getReg 4).toNat / 2 ^ 32) != zeroExtend 64 2#12) = false by rw [bne_eq_false_iff_eq]; exact hb] at o2
  have band : (vm.getReg 4).toNat / 2 ^ 32 = 2 := by
    have := congrArg BitVec.toNat hb
    rw [BitVec.toNat_ofNat, imm_toNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
  generalize hz1 : exec [ubfx 14#5 5#5 32 32, cmpI 14#5 2#12] z = z1 at o2 s1
  have M1 : z1.M = z.M := by rw [← hz1]; rfl
  refine Go.trans (o2.code [ubfx 14#5 5#5 0 2] (by decide +kernel) ⟨trivial, trivial⟩) fun t3 o3 => ?_
  have s2 : Same [14#5, 15#5] z.G (exec [ubfx 14#5 5#5 0 2] z1).G := s1.up (rd := 14#5) (by decide) _
  refine Go.trans (At.bnz o3 (d := 14#5) (j := 430) (by decide +kernel)) fun t4 o4 => ?_
  have g14 : (exec [ubfx 14#5 5#5 0 2] z1).G 14#5 = BitVec.ofNat 64 ((vm.getReg 4).toNat % 4) := by
    rw [← h4, ← s1 5#5 (by decide)]; exact (up_self z1.G 14#5 _).trans (low2 _)
  by_cases ha : BitVec.ofNat 64 ((vm.getReg 4).toNat % 4) = 0#64
  rotate_left
  · rw [g14, ite_eq_left ha] at o4
    exact Go.refl (.inl (refuse_now o4 (s2.mono (by decide)) M1))
  rw [g14, ite_eq_right (fun h => h ha)] at o4
  have aligned : (vm.getReg 4).toNat % 4 = 0 := by
    have := congrArg BitVec.toNat ha
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
  generalize hz2 : exec [ubfx 14#5 5#5 0 2] z1 = z2 at o4 s2
  have M2 : z2.M = z.M := by rw [← hz2]; exact M1
  refine Go.trans (o4.code [ubfx 14#5 5#5 0 32, addI 14#5 14#5 4#12, ldr 15#5 29#5 .b8 15#12, cmpR 15#5 14#5] (by decide +kernel) ⟨trivial, trivial, trivial, trivial, trivial⟩) fun t5 o5 => ?_
  generalize hz3 : exec [ubfx 14#5 5#5 0 32, addI 14#5 14#5 4#12, ldr 15#5 29#5 .b8 15#12, cmpR 15#5 14#5] z2 = z3 at o5
  have s3 : Same [14#5, 15#5] z.G z3.G := by
    rw [← hz3]; exact ((s2.up (rd := 14#5) (by decide) _).up (rd := 14#5) (by decide) _).up (rd := 15#5) (by decide) _
  have M3 : z3.M = z.M := by rw [← hz3]; exact M2
  obtain ⟨-, lim⟩ := stack_entry E.ready E.mem c.vm E.gaps
  have g15 : z3.G 15#5 = (mkRegionTableEntry ver c.vm (arenaFor default L) vm.mem true 2).effLen.toBitVec := by
    rw [← hz3, ← lim, ← M2, ← s2 29#5 (by decide)]; exact BitVec.setWidth_eq _
  have g14' : (z3.G 14#5).toNat = (vm.getReg 4).toNat % 2 ^ 32 + 4 := by
    have e : z3.G 14#5 = (evalUbfx64 (.ofBitVec (z2.G 5#5)) 0 32).toBitVec + zeroExtend 64 4#12 := by rw [← hz3]; rfl
    rw [e, low32, s2 5#5 (by decide), h4, BitVec.toNat_add, imm_toNat, BitVec.toNat_ofNat, show (4#12 : BitVec 12).toNat = 4 from rfl]; omega
  have f3 : z3.F Cond.cc = some (decide ((mkRegionTableEntry ver c.vm (arenaFor default L) vm.mem true 2).effLen.toNat < (vm.getReg 4).toNat % 2 ^ 32 + 4)) := by
    have : z3.F Cond.cc = some (decide ((z3.G 15#5).toNat < (z3.G 14#5).toNat)) := by rw [← hz3]; exact cc_of _ _
    rw [this, g14', g15]; rfl
  refine Go.trans (At.bc o5 (j := 430) (by decide +kernel) f3) fun t6 o6 => ?_
  by_cases hl : (mkRegionTableEntry ver c.vm (arenaFor default L) vm.mem true 2).effLen.toNat < (vm.getReg 4).toNat % 2 ^ 32 + 4
  · rw [decide_eq_true hl] at o6
    exact Go.refl (.inl (refuse_now o6 (s3.mono (by decide)) M3))
  rw [decide_eq_false hl] at o6
  have E' := E.move s3 M3 o6.mem
  -- the operands
  suffices h : Go t6 (Out ver env L c vm SYS_SOL_MEMCMP base z3) from h.mono fun u h => h.back s3 M3
  refine Go.trans (push_run o6 (by decide +kernel) E'.ready E'.room) fun p1 ⟨y1, q1, I1⟩ => ?_
  refine Go.trans (find_run (k := 149) false q1 I1 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) E'.r1 E'.n4 E.pos hlt c.vm E.gaps) fun p2 ⟨y2, I2, h2⟩ => ?_
  rcases h2 with q2 | ⟨q2, w1, -⟩
  · exact (miss_run q2 I2).mono fun _ => .inl
  refine Go.trans (q2.code [movR 16#5 13#5] (by decide +kernel) ⟨trivial, trivial⟩) fun p3 q3 => ?_
  have I3 : In ver env L vm.mem F z3 (exec [movR 16#5 13#5] y2) p3 := I2.regs (q3.mem.trans q2.mem.symm) rfl ((Same.refl _ _).up (rd := 16#5) (by decide) _)
  refine Go.trans (find_run (k := 153) false q3 I3 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) E'.r2 E'.n4 E.pos hlt c.vm E.gaps) fun p4 ⟨y4, I4, h4'⟩ => ?_
  rcases h4' with q4 | ⟨q4, w2, h16⟩
  · exact (miss_run q4 I4).mono fun _ => .inl
  have h16 : y4.G 16#5 = y2.G 13#5 := h16.trans (up_self y2.G 16#5 (y2.G 13#5))
  rw [← h16] at w1
  have hm4 := I4.ready.mapped
  obtain ⟨b1, a1, R1, -, r1⟩ := read_slice hm4 E.gaps w1 E.pos E.n3
  obtain ⟨b2, a2, R2, -, r2⟩ := read_slice hm4 E.gaps w2 E.pos E.n3
  refine Go.trans (q4.code [movR 14#5 4#5] (by decide +kernel) ⟨trivial, trivial⟩) fun p5 q5 => ?_
  have I5 : In ver env L vm.mem F z3 (exec [movR 14#5 4#5] y4) p5 := I4.regs (q5.mem.trans q4.mem.symm) rfl ((Same.refl _ _).up (rd := 14#5) (by decide) _)
  refine Go.trans (cmp_run (A := y4.G 16#5) (B := y4.G 13#5) (n := n) q5 rfl rfl ((show (exec [movR 14#5 4#5] y4).G 14#5 = y4.G 4#5 from rfl).trans ((I4.same _ (by decide)).trans E'.g4)) hlt)
    fun p6 ⟨y6, q6, M6, s6, D6⟩ => ?_
  have hr := diff_is D6 (fun i hi => by rw [← r1 i hi, q4.mem]; rfl) (fun i hi => by rw [← r2 i hi, q4.mem]; rfl)
  -- the result
  refine Go.trans (q6.code [ldr 17#5 29#5 .b8 14#12, addR 17#5 17#5 5#5, str32I 15#5 17#5 0#12] (by decide +kernel) ⟨trivial, trivial, trivial, trivial⟩) fun p7 q7 => ?_
  generalize hz7 : exec [ldr 17#5 29#5 .b8 14#12, addR 17#5 17#5 5#5, str32I 15#5 17#5 0#12] y6 = y7 at q7
  have I6 : In ver env L vm.mem F z3 y6 p6 := I5.regs (q6.mem.trans (M6.trans q5.mem.symm)) M6 (s6.mono (by decide))
  obtain ⟨adj, -⟩ := stack_entry I6.ready q6.mem c.vm E.gaps
  generalize hA : Memory.read_bytes 8 (y6.G 29#5 + BitVec.ofNat 64 112) y6.M = A at adj
  have g5 : y6.G 5#5 = BitVec.ofNat 64 (vm.getReg 4).toNat := by
    rw [I6.same _ (by decide), E'.r4]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt4]; rfl
  have w4 : WinPtr L vm.mem (vm.getReg 4).toNat 4 true (A + BitVec.ofNat 64 (vm.getReg 4).toNat) :=
    entry_win (ver := ver) (cfg := c.vm) (a := arenaFor default L) (m := vm.mem) (arenaFor_ptr default L) lt4 (by omega) (by decide) (by rw [band]; exact adj) (lim := (mkRegionTableEntry ver c.vm (arenaFor default L) vm.mem true 2).effLen.toBitVec) (by rw [band])
      (Nat.not_lt.mp hl)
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
  have hst := stack_limit (ver := ver) (m := vm.mem) (hm6.flat_size .stack (by decide)) c.vm (arenaFor default L)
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
def FrontOut (ver : Version) (env : HostEnv) (L : HostLayout) (c : SyscallCfg) (vm : VmState) (hash : UInt32) (base : Site) (z0 : Sy) (u : ArmState) : Prop :=
  Refused env base z0 u ∨
    (Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) z0.M = memLeaveWord ∧ hash ∈ memHashes ∧ Answered ver env L c vm hash base z0 u)

/-- **The routine**, from its first word. -/
theorem mem_run (o : At base 0 z t) (R : Ready ver env L vm.mem F z t) (hM : t.mem = z.M) (room : env.stack.base.toNat + 48 ≤ (z.G 31#5).toNat) (hg : c.vm.enableStackFrameGaps = false)
    (h1 : z.G 2#5 = (vm.getReg 1).toBitVec) (h2 : z.G 3#5 = (vm.getReg 2).toBitVec) (h3 : z.G 4#5 = (vm.getReg 3).toBitVec) (h4 : z.G 5#5 = (vm.getReg 4).toBitVec)
    (h12 : z.G 12#5 = vm.cu.toBitVec) (h13 : (z.G 13#5).setWidth 32 = hash.toBitVec) (hcu : 0 ≤ vm.cu.toInt) : Go t (FrontOut ver env L c vm hash base z) := by
  have l3 := (vm.getReg 3).toNat_lt
  have n3 : (z.G 4#5).toNat = (vm.getReg 3).toNat := by rw [h3]; rfl
  -- the leave
  refine Go.trans (o.code [ldr 14#5 0#5 .b8 24#12, cmn2 14#5] (by decide +kernel) ⟨trivial, trivial, trivial⟩) fun t1 o1 => ?_
  have f1 : (exec [ldr 14#5 0#5 .b8 24#12, cmn2 14#5] z).F Cond.ne = some (!decide (Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) z.M = memLeaveWord)) := by
    show some (!decide (setWidth 64 (Memory.read_bytes 8 (z.G 0#5 + BitVec.ofNat 64 0xC0) z.M) = 0xFFFFFFFFFFFFFFFE#64)) = _
    rw [BitVec.setWidth_eq, R.ctx]
  have s1 : Same [14#5, 15#5] z.G (exec [ldr 14#5 0#5 .b8 24#12, cmn2 14#5] z).G := (Same.refl _ _).up (rd := 14#5) (by decide) _
  refine Go.trans (At.bc o1 (j := 430) (by decide +kernel) f1) fun t2 o2 => ?_
  by_cases hl : Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) z.M = memLeaveWord
  rotate_left
  · rw [decide_eq_false hl] at o2
    exact Go.refl (.inl (refuse_now o2 (s1.mono (by decide)) rfl))
  rw [decide_eq_true hl] at o2
  generalize hz1 : exec [ldr 14#5 0#5 .b8 24#12, cmn2 14#5] z = z1 at o2 s1
  have M1 : z1.M = z.M := by rw [← hz1]; rfl
  -- the meter
  refine Go.trans (o2.code [cmpI 12#5 10#12] (by decide +kernel) ⟨trivial, trivial⟩) fun t3 o3 => ?_
  have f3 : (exec [cmpI 12#5 10#12] z1).F Cond.cc = some (decide (vm.cu.toUInt64.toNat < 10)) := by
    refine (cc_of _ _).trans ?_
    rw [s1 12#5 (by decide), h12, imm_toNat]; rfl
  refine Go.trans (At.bc o3 (j := 430) (by decide +kernel) f3) fun t4 o4 => ?_
  by_cases hc : vm.cu.toUInt64.toNat < 10
  · rw [decide_eq_true hc] at o4
    exact Go.refl (.inl (refuse_now o4 (s1.mono (by decide)) M1))
  rw [decide_eq_false hc] at o4
  -- the length
  refine Go.trans (o4.code [subI 14#5 4#5 1#12, cmpI 14#5 2749#12] (by decide +kernel) ⟨trivial, trivial, trivial⟩) fun t5 o5 => ?_
  generalize hz2 : exec [subI 14#5 4#5 1#12, cmpI 14#5 2749#12] (exec [cmpI 12#5 10#12] z1) = z2 at o5
  have s2 : Same [14#5, 15#5] z.G z2.G := by rw [← hz2]; exact s1.up (rd := 14#5) (by decide) _
  have M2 : z2.M = z.M := by rw [← hz2]; exact M1
  have f5 : z2.F Cond.cs = some (decide (2749 ≤ ((vm.getReg 3).toBitVec - 1#64).toNat)) := by
    have : z2.F Cond.cs = some (decide ((zeroExtend 64 2749#12).toNat ≤ (z1.G 4#5 - zeroExtend 64 1#12).toNat)) := by rw [← hz2]; exact cs_of _ _
    rw [this, s1 4#5 (by decide), h3, imm_toNat]; rfl
  refine Go.trans (At.bc o5 (j := 430) (by decide +kernel) f5) fun t6 o6 => ?_
  by_cases hn : 2749 ≤ ((vm.getReg 3).toBitVec - 1#64).toNat
  · rw [decide_eq_true hn] at o6
    exact Go.refl (.inl (refuse_now o6 (s2.mono (by decide)) M2))
  rw [decide_eq_false hn] at o6
  have hlen : 0 < (vm.getReg 3).toNat ∧ (vm.getReg 3).toNat < 2750 := by
    have e : ((vm.getReg 3).toBitVec - 1#64).toNat = (2 ^ 64 - 1 + (vm.getReg 3).toNat) % 2 ^ 64 := BitVec.toNat_sub _ _
    omega
  have E0 : Entry ver env L c vm F (vm.getReg 3).toNat z t := ⟨R, hM, room, hg, h1, h2, h3, h4, rfl, hlen.1, hlen.2, hcu, Nat.not_lt.mp hc⟩
  -- a call that is one of the four
  have fin : ∀ {h : UInt32} {z' : Sy} {t' : ArmState}, h ∈ memHashes → z.G 13#5 = h.toBitVec.setWidth 64 → Same [14#5, 15#5] z.G z'.G → z'.M = z.M →
      Go t' (Out ver env L c vm h base z') → Go t' (FrontOut ver env L c vm hash base z) := by
    intro h z' t' hm he hs hM' go
    obtain rfl := hash_eq h13 he
    exact go.mono fun u hu => (hu.back hs hM').imp id fun A => ⟨hl, hm, A⟩
  -- the four comparisons
  refine Go.trans (hash_run (h := SYS_SOL_MEMCMP) (by decide) (by decide +kernel) o6) fun t7 ⟨z3, o7, s3, M3, e3, _⟩ => ?_
  have s3' := s2.trans (s3.mono (by decide))
  rw [s2 13#5 (by decide)] at e3
  refine Go.trans (At.bc o7 (j := 138) (by decide +kernel) e3) fun t8 o8 => ?_
  by_cases c1 : z.G 13#5 = SYS_SOL_MEMCMP.toBitVec.setWidth 64
  · rw [beq_iff_eq.mpr c1] at o8
    exact fin (by decide) c1 s3' (M3.trans M2) (compare_op o8 (E0.move s3' (M3.trans M2) o8.mem))
  rw [beq_eq_false_iff_ne.mpr c1] at o8
  refine Go.trans (hash_run (h := SYS_SOL_MEMSET) (by decide) (by decide +kernel) o8) fun t9 ⟨z4, o9, s4, M4, e4, _⟩ => ?_
  have s4' := s3'.trans (s4.mono (by decide))
  rw [s3' 13#5 (by decide)] at e4
  refine Go.trans (At.bc o9 (j := 181) (by decide +kernel) e4) fun t10 o10 => ?_
  by_cases c2 : z.G 13#5 = SYS_SOL_MEMSET.toBitVec.setWidth 64
  · rw [beq_iff_eq.mpr c2] at o10
    exact fin (by decide) c2 s4' (M4.trans (M3.trans M2)) (fill_op o10 (E0.move s4' (M4.trans (M3.trans M2)) o10.mem))
  rw [beq_eq_false_iff_ne.mpr c2] at o10
  refine Go.trans (hash_run (h := SYS_SOL_MEMMOVE) (by decide) (by decide +kernel) o10) fun t11 ⟨z5, o11, s5, M5, e5, _⟩ => ?_
  have s5' := s4'.trans (s5.mono (by decide))
  have M5' : z5.M = z.M := M5.trans (M4.trans (M3.trans M2))
  rw [s4' 13#5 (by decide)] at e5
  refine Go.trans (At.bc o11 (j := 30) (by decide +kernel) e5) fun t12 o12 => ?_
  by_cases c3 : z.G 13#5 = SYS_SOL_MEMMOVE.toBitVec.setWidth 64
  · rw [beq_iff_eq.mpr c3] at o12
    exact fin (by decide) c3 s5' M5' (copy_op (.inr rfl) (fun h => absurd h (by decide)) o12 (E0.move s5' M5' o12.mem))
  rw [beq_eq_false_iff_ne.mpr c3] at o12
  refine Go.trans (hash_run (h := SYS_SOL_MEMCPY) (by decide) (by decide +kernel) o12) fun t13 ⟨z6, o13, s6, M6, _, e6⟩ => ?_
  have s6' := s5'.trans (s6.mono (by decide))
  have M6' : z6.M = z.M := M6.trans M5'
  rw [s5' 13#5 (by decide)] at e6
  refine Go.trans (At.bc o13 (j := 430) (by decide +kernel) e6) fun t14 o14 => ?_
  by_cases c4 : z.G 13#5 = SYS_SOL_MEMCPY.toBitVec.setWidth 64
  rotate_left
  · rw [bne_iff_ne.mpr c4] at o14
    exact Go.refl (.inl (refuse_now o14 (s6'.mono (by decide)) M6'))
  rw [bne_eq_false_iff_eq.mpr c4] at o14
  -- `sol_memcpy_` may not overlap
  have half : ∀ {k : Nat} {a b : BitVec 5} {x y : UInt64} {z' : Sy} {t' : ArmState} (ha : R2 14#5 a b), Sub k ([subR 14#5 a b ha, cmpR 14#5 4#5].map I.op) → Sub (k + 2) [encodeBcond Cond.cc (dist 19 (k + 2) 430)] →
      k + 2 < 430 → At base k z' t' → Same [14#5, 15#5] z.G z'.G → z'.M = z.M → a ∉ ([14#5, 15#5] : List (BitVec 5)) → b ∉ ([14#5, 15#5] : List (BitVec 5)) → z.G a = x.toBitVec → z.G b = y.toBitVec →
      Go t' (fun u => Refused env base z u ∨ ∃ z'', At base (k + 3) z'' u ∧ Same [14#5, 15#5] z.G z''.G ∧ z''.M = z.M ∧ (vm.getReg 3).toNat ≤ (x - y).toNat) := by
    intro k a b x y z' t' ha w1 w2 hk o s M na nb hx hy
    refine Go.trans (o.code [subR 14#5 a b ha, cmpR 14#5 4#5] w1 ⟨trivial, trivial, trivial⟩) fun v1 q1 => ?_
    have f : (exec [subR 14#5 a b ha, cmpR 14#5 4#5] z').F Cond.cc = some (decide ((x - y).toNat < (vm.getReg 3).toNat)) := by
      refine (cc_of _ _).trans ?_
      show some (decide ((up z'.G 14#5 (z'.G a - z'.G b) 14#5).toNat < (z'.G 4#5).toNat)) = _
      rw [up_self, s a na, s b nb, hx, hy, s 4#5 (by decide), n3]; rfl
    have s' : Same [14#5, 15#5] z.G (exec [subR 14#5 a b ha, cmpR 14#5 4#5] z').G := s.up (rd := 14#5) (by decide) _
    refine Go.mono (At.bc q1 (j := 430) w2 f ⟨hk, by decide⟩) fun v2 q2 => ?_
    by_cases hlt : (x - y).toNat < (vm.getReg 3).toNat
    · rw [decide_eq_true hlt] at q2
      exact .inl (refuse_now q2 (s'.mono (by decide)) M)
    · rw [decide_eq_false hlt] at q2
      exact .inr ⟨_, q2, s', M, Nat.not_lt.mp hlt⟩
  refine Go.trans (half (k := 24) (a := 2#5) (b := 3#5) (by decide) (by decide +kernel) (by decide +kernel) (by decide) o14 s6' M6' (by decide) (by decide) h1 h2) fun t15 h15 => ?_
  rcases h15 with h15 | ⟨z7, o15, s7, M7, d1⟩
  · exact Go.refl (.inl h15)
  refine Go.trans (half (k := 27) (a := 3#5) (b := 2#5) (by decide) (by decide +kernel) (by decide +kernel) (by decide) o15 s7 M7 (by decide) (by decide) h2 h1) fun t16 h16 => ?_
  rcases h16 with h16 | ⟨z8, o16, s8, M8, d2⟩
  · exact Go.refl (.inl h16)
  refine fin (by decide) c4 s8 M8 (copy_op (.inl rfl) (fun _ => ?_) o16 (E0.move s8 M8 o16.mem))
  unfold absDiffU64
  rw [UInt64.lt_iff_toNat_lt]
  split <;> omega

#trjitt_verify_axioms compare_op
#trjitt_verify_axioms mem_run

end Trjitt.Backend.Arm64MemRoutine
