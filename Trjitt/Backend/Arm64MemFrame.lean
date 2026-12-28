-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64MemLook
import Trjitt.Backend.Arm64MemGuest

/-!
# Between the push and the pop

`In`: the routine has pushed the link register and the hash, and zero or more `TRJITT_EXT_REGION_LAZY_READ`
callbacks may have opened input regions and refreshed `[F, F + 160)`. `findTo_run` / `find_run` look one
slice up in pure ISA, `lazyCall_run` upgrades a read slice through the embedded `lLoadSlow` helper on
`oracleMachine H`, `miss_run` puts everything back and reaches the helper behind the routine, and
`serve_run` ends an answered call.
-/

namespace Trjitt.Backend.Arm64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64Cold
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout HostSide span owns_of_valid)
open Trjitt.Backend.X64OpSimMem (WinPtr)
open Trjitt.SvmSyscalls Trjitt.Backend.MemSyscalls

set_option autoImplicit false

variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L0 L : HostLayout} {m : GuestMem} {F : Nat}
  {base : Site} {z0 z : Sy} {t : ArmState}

/-- Multi-step oracle-machine reachability preserving `g : HostSide`. -/
def OGo {policy : HostLayout → GuestMem → Prop} (H : HostCallContract ver env sys policy) (g : HostSide) (s : ArmState) (Q : ArmState → Prop) : Prop :=
  ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ Q t

theorem _root_.Trjitt.Backend.Arm64Cold.Go.liftM {policy : HostLayout → GuestMem → Prop} {H : HostCallContract ver env sys policy} {g : HostSide} {s : ArmState} {Q : ArmState → Prop}
    (h : Go s Q) : OGo H g s Q := by
  obtain ⟨k, t, a, q⟩ := h; exact ⟨k, t, stepN_oracle H g a, q⟩

theorem OGo.trans {policy : HostLayout → GuestMem → Prop} {H : HostCallContract ver env sys policy} {g : HostSide} {s : ArmState} {Q Q' : ArmState → Prop}
    (h : OGo H g s Q) (h' : ∀ t, Q t → OGo H g t Q') : OGo H g s Q' := by
  obtain ⟨k, t, a, q⟩ := h; obtain ⟨k', t', a', q'⟩ := h' t q; exact ⟨k + k', t', a.trans a', q'⟩

theorem OGo.mono {policy : HostLayout → GuestMem → Prop} {H : HostCallContract ver env sys policy} {g : HostSide} {s : ArmState} {Q Q' : ArmState → Prop}
    (h : OGo H g s Q) (h' : ∀ t, Q t → Q' t) : OGo H g s Q' := by
  obtain ⟨k, t, a, q⟩ := h; exact ⟨k, t, a, h' t q⟩

theorem read_same {n : Nat} {a : BitVec 64} {M M' : Memory} (hn : n < 2 ^ 64) (h : ∀ i, i < n → M' (a + BitVec.ofNat 64 i) = M (a + BitVec.ofNat 64 i)) :
    Memory.read_bytes n a M' = Memory.read_bytes n a M := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Memory.getLsbD_read_bytes (by omega), Memory.getLsbD_read_bytes (by omega), h _ (by omega)]

abbrev inClob : List (BitVec 5) := [13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 30#5, 31#5]

/-- Inside the routine, entered with `z0` under layout `L0` and currently under layout `L`. -/
structure In (ver : Version) (env : HostEnv) (L0 L : HostLayout) (m : GuestMem) (F : Nat) (z0 z : Sy) (t : ArmState)
    (policy : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  ready : Ready ver env L m F z t policy
  flat  : L.flatPtr = L0.flatPtr
  room  : env.stack.base.toNat + 160 ≤ (z0.G 31#5).toNat
  below : (z0.G 31#5).toNat ≤ F
  sp    : z.G 31#5 = z0.G 31#5 - 16#64
  saved : Memory.read_bytes 16 (z0.G 31#5 - 16#64) z.M = two (z0.G 30#5) (z0.G 13#5)
  same  : Same inClob z0.G z.G
  above : ∀ a : BitVec 64, (z0.G 31#5).toNat ≤ a.toNat →
            a.toNat < env.stack.base.toNat + env.stack.len →
            (a.toNat < F ∨ F + 160 ≤ a.toNat) → z.M a = z0.M a

theorem sub_sixteen {x : BitVec 64} (h : 16 ≤ x.toNat) : (x - 16#64).toNat = x.toNat - 16 := by
  rw [BitVec.toNat_sub]; have := x.isLt; simp only [BitVec.toNat_ofNat]; omega

/-- Registers move, memory stays. -/
theorem In.regs {policy : HostLayout → GuestMem → Prop} (I : In ver env L0 L m F z0 z t policy) {z' : Sy} {t' : ArmState} (hm : t'.mem = t.mem) (hM : z'.M = z.M)
    (hs : Same [13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 30#5] z.G z'.G) :
    In ver env L0 L m F z0 z' t' policy where
  ready := I.ready.keep hm (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide))
  flat  := I.flat
  room  := I.room
  below := I.below
  sp    := (hs _ (by decide)).trans I.sp
  saved := by rw [hM]; exact I.saved
  same  := I.same.trans (hs.mono (by decide))
  above := by rw [hM]; exact I.above

/-- **The push.** -/
theorem push_run {k : Nat} (o : At base k z t) (hc : Sub k [(push' 30#5 13#5 (BitVec.ofInt 7 (-2))).op])
    (R : Ready ver env L0 m F z t) (room : env.stack.base.toNat + 160 ≤ (z.G 31#5).toNat) :
    Go t (fun u => ∃ z', At base (k + 1) z' u ∧ In ver env L0 L0 m F z z' u ∧
      (∀ a : BitVec 64, F ≤ a.toNat → a.toNat < F + 160 → z'.M a = z.M a)) := by
  refine Go.mono (o.code [push' 30#5 13#5 (BitVec.ofInt 7 (-2))] hc ⟨R.align, trivial⟩) fun u o1 => ⟨_, o1, ?_, ?_⟩
  · have e : z.G 31#5 + signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3 = z.G 31#5 - 16#64 := by
      rw [show (signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3 : BitVec 64) = -16#64 by decide, ← BitVec.sub_eq_add_neg]
    generalize hz1 : exec [push' 30#5 13#5 (BitVec.ofInt 7 (-2))] z = z1 at o1
    have hG : z1.G = up z.G 31#5 (z.G 31#5 - 16#64) := by rw [← hz1, ← e]; rfl
    have hM : z1.M = Memory.write_bytes 16 (z.G 31#5 - 16#64) (two (z.G 30#5) (z.G 13#5)) z.M := by rw [← hz1, ← e]; rfl
    have hr := R.room
    have hsc := R.wf.stack_canon
    have hcs := R.wf.ctx_stack
    unfold HostSpan.canonicalLa48 la48UserLimit at hsc
    unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
    dsimp only at hcs
    have n16 := sub_sixteen (x := z.G 31#5) (by omega)
    have hq : ∀ a : BitVec 64, a.toNat < (z.G 31#5).toNat - 16 ∨ (z.G 31#5).toNat ≤ a.toNat → u.mem a = t.mem a := fun a ha => by
      rw [o1.mem, hM, o.mem]; exact write_out (by omega) (by omega)
    refine ⟨⟨R.mapped.frame (fun sp hsp a h1 h2 => hq a ?_) (fun i hi => hq _ ?_),
      R.tables.congr (fun a h1 h2 => hq a (.inr (by omega))),
      R.hostReady.congr R.wf (fun a hx => hq a (by have := R.wf.ready_apart hx; omega)),
      R.wf, by rw [hG]; exact (up_ne _ _ (by decide)).trans R.ctx,
      by rw [hG]; exact (up_ne _ _ (by decide)).trans R.fp, ?_, by rw [hG, up_self]; omega⟩,
      rfl, room, hr.2.1, by rw [hG, up_self], ?_, ?_, fun a h1 _ _ => ?_⟩
    · have hd := (R.mapped.owned_sep sp hsp).2
      unfold HostSpan.disjoint at hd; omega
    · rw [R.wf.ctx_add (by omega)]; omega
    · rw [hG, up_self, show z.G 31#5 - 16#64 = z.G 31#5 + BitVec.ofInt 64 (16 * (-1)) by rw [show BitVec.ofInt 64 (16 * (-1)) = -16#64 by decide, ← BitVec.sub_eq_add_neg]]
      exact aligned4_add_mul16 _ _ R.align
    · rw [hM]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hb : ∀ k, k < 16 → Memory.write_bytes 16 (z.G 31#5 - 16#64) (two (z.G 30#5) (z.G 13#5)) z.M (z.G 31#5 - 16#64 + BitVec.ofNat 64 k) = (two (z.G 30#5) (z.G 13#5)).extractLsByte k := fun k hk => by
        have ha : (z.G 31#5 - 16#64 + BitVec.ofNat 64 k).toNat = (z.G 31#5 - 16#64).toNat + k := add_toNat (by omega)
        rw [write_in (by omega) (by omega) (by omega), ha, Nat.add_sub_cancel_left]
      rw [Memory.getLsbD_read_bytes (by decide), hb _ (by omega), BitVec.getLsbD_extractLsByte, show j / 8 * 8 + j % 8 = j by omega]
      simp [hj, show j % 8 ≤ 7 by omega]
    · rw [hG]; exact (Same.refl _ _).up (rd := 31#5) (by decide) _
    · rw [hM]; exact write_out (by omega) (by omega)
  · intro a h1 h2
    have e : z.G 31#5 + signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3 = z.G 31#5 - 16#64 := by
      rw [show (signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3 : BitVec 64) = -16#64 by decide, ← BitVec.sub_eq_add_neg]
    have hr := R.room
    have hsc := R.wf.stack_canon
    unfold HostSpan.canonicalLa48 la48UserLimit at hsc
    have n16 := sub_sixteen (x := z.G 31#5) (by omega)
    show Memory.write_bytes 16 (z.G 31#5 + signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3) _ z.M a = z.M a
    rw [e]
    exact write_out (by omega) (by omega)

/-- **One slice, branching to `missLbl` on miss.** -/
theorem findTo_run {k n missLbl : Nat} (wr : Bool) {rv : BitVec 5} (o : At base k z t)
    (I : In ver env L0 L m F z0 z t) (hrv : rv ≠ 31#5) (hrv' : rv ∉ inClob)
    (h1 : Sub k [(movR 13#5 rv ⟨by decide, hrv⟩).op])
    (h2 : Sub (k + 1) [encodeBl (dist 26 (k + 1) (lk wr))])
    (h3 : Sub (k + 2) [encodeCbz64 13#5 (dist 19 (k + 2) missLbl)])
    (hk : k + 2 < 498 ∧ missLbl ≤ 498)
    {va : UInt64} (hv : z0.G rv = va.toBitVec) (hn : (z0.G 4#5).toNat = n) (h0 : 0 < n) (hlt : n < 4096)
    (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false) :
    Go t (fun u => ∃ z', In ver env L0 L m F z0 z' u ∧
      (∀ a : BitVec 64, F ≤ a.toNat → a.toNat < F + 160 → z'.M a = z.M a) ∧
      (At base missLbl z' u ∨ (At base (k + 3) z' u ∧ WinPtr L m va.toNat n wr (z'.G 13#5) ∧ z'.G 16#5 = z.G 16#5))) := by
  refine Go.trans (o.code [movR 13#5 rv ⟨by decide, hrv⟩] h1 ⟨trivial, trivial⟩) fun t1 o1 => ?_
  refine Go.trans (At.bl o1 (j := lk wr) h2 ⟨by simp; omega, by cases wr <;> decide⟩) fun t2 o2 => ?_
  have o2 : At base (lk wr) ⟨up (up z.G 13#5 (z.G rv)) 30#5 (base.at (k + 2)), z.F, z.M⟩ t2 := o2
  generalize hz2 : (⟨up (up z.G 13#5 (z.G rv)) 30#5 (base.at (k + 2)), z.F, z.M⟩ : Sy) = z2 at o2
  have hG : z2.G = up (up z.G 13#5 (z.G rv)) 30#5 (base.at (k + 2)) := by rw [← hz2]
  have I2 : In ver env L0 L m F z0 z2 t2 := I.regs (o2.mem.trans (by rw [← hz2]; exact o.mem.symm)) (by rw [← hz2])
    (by rw [hG]; exact ((Same.refl _ _).up (rd := 13#5) (by decide) _).up (rd := 30#5) (by decide) _)
  refine Go.trans (look_run (j := k + 2) wr o2 I2.ready (va := va) (n := n) ?_ ?_ h0 hlt (by rw [hG, up_self]) cfg hg) fun t3 ⟨z3, o3, s3, c3, f3⟩ => ?_
  · rw [hG, up_ne _ _ (by decide), up_self, I.same rv hrv', hv]
  · rw [hG, up_ne _ _ (by decide), up_ne _ _ (by decide), I.same _ (by decide), hn]
  have hr := I2.ready.room
  have hroom := I.room
  have hbel := I.below
  have hsc := I.ready.wf.stack_canon
  have hcs := I.ready.wf.ctx_stack
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  rw [I2.sp] at hr c3
  have hMz2 : z2.M = z.M := by rw [← hz2]
  have n16 := sub_sixteen (x := z0.G 31#5) (by omega)
  have hc3 : Calm env.ctx (z0.G 31#5 - 16#64) t2.mem t3.mem := by rw [o2.mem, o3.mem]; exact c3
  have htabEq : ∀ a : BitVec 64, F ≤ a.toNat → a.toNat < F + 160 → z3.M a = z.M a := fun a h1 h2 => by
    rw [← hMz2]; exact c3 a (by unfold Below; omega) (by unfold Hint; omega)
  have I3 : In ver env L0 L m F z0 z3 t3 := by
    refine ⟨I2.ready.calm (by rw [I2.sp]; exact hc3) (s3 _ (by decide)) (s3 _ (by decide)) (s3 _ (by decide)),
      I.flat, I.room, I.below, (s3 _ (by decide)).trans I2.sp, ?_, I2.same.trans (s3.mono (by decide)),
      fun a h1 h2 h3 => ?_⟩
    · rw [← I2.saved]
      refine read_same (by decide) fun i hi => c3 _ ?_ ?_ <;>
        (have ha : (z0.G 31#5 - 16#64 + BitVec.ofNat 64 i).toNat = (z0.G 31#5 - 16#64).toNat + i := add_toNat (by omega))
      · unfold Below; omega
      · unfold Hint; omega
    · exact (c3 a (by unfold Below; omega) (by unfold Hint; omega)).trans (I2.above a h1 h2 h3)
  refine Go.mono (At.bz o3 (d := 13#5) (j := missLbl) h3 (by decide) hk) fun u o4 =>
    ⟨z3, I3.regs (o4.mem.trans o3.mem.symm) rfl (Same.refl _ _), htabEq, ?_⟩
  by_cases h : z3.G 13#5 = 0#64
  · rw [ite_eq_left h] at o4; exact .inl o4
  · rw [ite_eq_right h] at o4
    refine .inr ⟨o4, f3.resolve_left h, (s3 _ (by decide)).trans ?_⟩
    rw [hG, up_ne _ _ (by decide), up_ne _ _ (by decide)]

/-- **One slice, branching to `lMiss` (`238`) on miss.** -/
theorem find_run {k n : Nat} (wr : Bool) {rv : BitVec 5} (o : At base k z t)
    (I : In ver env L0 L m F z0 z t) (hrv : rv ≠ 31#5) (hrv' : rv ∉ inClob)
    (h1 : Sub k [(movR 13#5 rv ⟨by decide, hrv⟩).op])
    (h2 : Sub (k + 1) [encodeBl (dist 26 (k + 1) (lk wr))])
    (h3 : Sub (k + 2) [encodeCbz64 13#5 (dist 19 (k + 2) 238)])
    (hk : k + 2 < 498)
    {va : UInt64} (hv : z0.G rv = va.toBitVec) (hn : (z0.G 4#5).toNat = n) (h0 : 0 < n) (hlt : n < 4096)
    (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false) :
    Go t (fun u => ∃ z', In ver env L0 L m F z0 z' u ∧
      (∀ a : BitVec 64, F ≤ a.toNat → a.toNat < F + 160 → z'.M a = z.M a) ∧
      (At base 238 z' u ∨ (At base (k + 3) z' u ∧ WinPtr L m va.toNat n wr (z'.G 13#5) ∧ z'.G 16#5 = z.G 16#5))) :=
  findTo_run wr o I hrv hrv' h1 h2 h3 ⟨hk, by decide⟩ hv hn h0 hlt cfg hg

/-- **Cold `TRJITT_EXT_REGION_LAZY_READ` slice lookup via `lLoadSlow` (`498`).** -/
theorem lazyCall_run {policy : HostLayout → GuestMem → Prop}
    (H : HostCallContract ver env sys policy) (g : HostSide) (hver : base.ver = ver)
    {k n : Nat} {rv : BitVec 5} (o : At base k z t) (I : In ver env L0 L m F z0 z t policy)
    (hrv : rv ≠ 31#5) (hrv' : rv ∉ inClob)
    (h1 : Sub k [(pop' 16#5 17#5 2#7).op, (movR 13#5 rv ⟨by decide, hrv⟩).op, (movR 14#5 4#5).op])
    (h2 : Sub (k + 3) [encodeBl (dist 26 (k + 3) 498)])
    (h3 : Sub (k + 4) [(push' 16#5 17#5 (BitVec.ofInt 7 (-2))).op])
    (h4 : Sub (k + 5) [encodeCbz64 13#5 (dist 19 (k + 5) 238)])
    (hk : k + 5 < 498)
    {va : UInt64} (hv : z0.G rv = va.toBitVec) (hn : z0.G 4#5 = BitVec.ofNat 64 n) (h0 : 1 ≤ n) (hlt : n < 4096) :
    OGo H g t (fun u => ∃ L' z', In ver env L0 L' m F z0 z' u policy ∧
      (At base 238 z' u ∨ (At base (k + 6) z' u ∧ WinPtr L' m va.toNat n false (z'.G 13#5)))) := by
  haveI := I.ready.mapped.policy_ok
  have hr := I.ready.room
  have hroom := I.room
  have hbel := I.below
  have hsc := I.ready.wf.stack_canon
  have hcs := I.ready.wf.ctx_stack
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  have n16 := sub_sixteen (x := z0.G 31#5) (by omega)
  -- 1..3: pop (x16, x17); mov x13, rv; mov x14, x4
  refine OGo.trans (o.code [pop' 16#5 17#5 2#7, movR 13#5 rv ⟨by decide, hrv⟩, movR 14#5 4#5] h1
    ⟨I.ready.align, trivial, trivial, trivial⟩).liftM fun t1 o1 => ?_
  -- 4: bl 498
  refine OGo.trans (At.bl o1 (j := 498) h2 ⟨by simp; omega, by decide⟩).liftM fun t2 o2 => ?_
  generalize hz2 : (⟨up (exec [pop' 16#5 17#5 2#7, movR 13#5 rv ⟨by decide, hrv⟩, movR 14#5 4#5] z).G
    30#5 (base.at (k + 4)),
    (exec [pop' 16#5 17#5 2#7, movR 13#5 rv ⟨by decide, hrv⟩, movR 14#5 4#5] z).F,
    (exec [pop' 16#5 17#5 2#7, movR 13#5 rv ⟨by decide, hrv⟩, movR 14#5 4#5] z).M⟩ : Sy) = z2 at o2
  have hM2 : z2.M = z.M := by rw [← hz2]; rfl
  have hm2 : t2.mem = t.mem := o2.mem.trans (hM2.trans o.mem.symm)
  have ePop : z.G 31#5 + signExtend 64 2#7 <<< 3 = z0.G 31#5 := by
    rw [I.sp, show (signExtend 64 2#7 <<< 3 : BitVec 64) = 16#64 by decide, BitVec.sub_add_cancel]
  let g1 := (exec [pop' 16#5 17#5 2#7, movR 13#5 rv ⟨by decide, hrv⟩, movR 14#5 4#5] z).G
  have hG2 : z2.G = up g1 30#5 (base.at (k + 4)) := by rw [← hz2]
  have hg1 : g1 = up (up (up (up (up z.G 16#5 (extractLsb' 0 64 (Memory.read_bytes 16 (z.G 31#5) z.M)))
      17#5 (extractLsb' 64 64 (Memory.read_bytes 16 (z.G 31#5) z.M)))
      31#5 (z.G 31#5 + signExtend 64 2#7 <<< 3))
      13#5 (up (up (up z.G 16#5 (extractLsb' 0 64 (Memory.read_bytes 16 (z.G 31#5) z.M)))
        17#5 (extractLsb' 64 64 (Memory.read_bytes 16 (z.G 31#5) z.M)))
        31#5 (z.G 31#5 + signExtend 64 2#7 <<< 3) rv))
      14#5 (up (up (up (up z.G 16#5 (extractLsb' 0 64 (Memory.read_bytes 16 (z.G 31#5) z.M)))
        17#5 (extractLsb' 64 64 (Memory.read_bytes 16 (z.G 31#5) z.M)))
        31#5 (z.G 31#5 + signExtend 64 2#7 <<< 3))
        13#5 (up (up (up z.G 16#5 (extractLsb' 0 64 (Memory.read_bytes 16 (z.G 31#5) z.M)))
          17#5 (extractLsb' 64 64 (Memory.read_bytes 16 (z.G 31#5) z.M)))
          31#5 (z.G 31#5 + signExtend 64 2#7 <<< 3) rv) 4#5) := rfl
  have g16 : z2.G 16#5 = z0.G 30#5 := by
    rw [hG2, hg1, up_ne _ _ (by decide), up_ne _ _ (by decide), up_ne _ _ (by decide), up_ne _ _ (by decide), up_ne _ _ (by decide), up_self, I.sp, I.saved]
    exact pair_lo _ _
  have g17 : z2.G 17#5 = z0.G 13#5 := by
    rw [hG2, hg1, up_ne _ _ (by decide), up_ne _ _ (by decide), up_ne _ _ (by decide), up_ne _ _ (by decide), up_self, I.sp, I.saved]
    exact pair_hi _ _
  have g31 : z2.G 31#5 = z0.G 31#5 := by
    rw [hG2, hg1, up_ne _ _ (by decide), up_ne _ _ (by decide), up_ne _ _ (by decide), up_self, ePop]
  have g30 : z2.G 30#5 = base.at (k + 4) := by
    rw [hG2]; exact up_self _ _ _
  have g13 : z2.G 13#5 = va.toBitVec := by
    have nr16 : rv ≠ 16#5 := fun e => hrv' (by rw [e]; decide)
    have nr17 : rv ≠ 17#5 := fun e => hrv' (by rw [e]; decide)
    rw [hG2, hg1, up_ne _ _ (by decide), up_ne _ _ (by decide), up_self, up_ne _ _ hrv, up_ne _ _ nr17, up_ne _ _ nr16, I.same rv hrv', hv]
  have g14 : z2.G 14#5 = BitVec.ofNat 64 n := by
    rw [hG2, hg1, up_ne _ _ (by decide), up_self, up_ne _ _ (by decide), up_ne _ _ (by decide), up_ne _ _ (by decide), up_ne _ _ (by decide), I.same 4#5 (by decide), hn]
  have gKeep : ∀ rn, rn ∉ ([13#5, 14#5, 16#5, 17#5, 30#5, 31#5] : List (BitVec 5)) → z2.G rn = z.G rn := fun rn h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at h
    rw [hG2, hg1, up_ne _ _ h.2.2.2.2.1, up_ne _ _ h.2.1, up_ne _ _ h.1, up_ne _ _ h.2.2.2.2.2, up_ne _ _ h.2.2.2.1, up_ne _ _ h.2.2.1]
  have al0 : Aligned (z0.G 31#5) 4 := by
    rw [show z0.G 31#5 = z.G 31#5 + BitVec.ofInt 64 (16 * 1) by
      rw [I.sp, show BitVec.ofInt 64 (16 * 1) = 16#64 by decide, BitVec.sub_add_cancel]]
    exact aligned4_add_mul16 _ 1 I.ready.align
  have hsp2 : CheckSPAlignment t2 := align_of o2 (by rw [g31]; exact al0)
  have hslow : HasWords base.B (base.J + 498) t2 (lazyLoadHelperWords ver) := by
    rw [← hver]; exact base.slowWords o2.at'.1
  have hm_t2 : GuestMapped ver env L m t2 policy :=
    I.ready.mapped.frame (fun _ _ _ _ _ => congrFun hm2 _) (fun _ _ => congrFun hm2 _)
  have htab_t2 : RegionTables ver L m F t2 :=
    I.ready.tables.congr (fun _ _ _ => congrFun hm2 _)
  have htr_t2 : HostReady env t2 :=
    I.ready.hostReady.congr I.ready.wf (fun _ _ => congrFun hm2 _)
  have hx_t2 : r (.GPR xCtx) t2 = env.ctx :=
    (o2.gpr 0#5).trans ((gKeep 0#5 (by decide)).trans I.ready.ctx)
  have hF_t2 : (r (.GPR 29#5) t2).toNat = F := by
    rw [o2.gpr 29#5, gKeep 29#5 (by decide), I.ready.fp, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have r31_t2 : r (.GPR 31#5) t2 = z0.G 31#5 := (o2.gpr 31#5).trans g31
  -- 5: run `lazyLoadHelper` on `oracleMachine H`
  obtain ⟨kh, t3, r3, out⟩ := lazyLoadHelper H base.B (base.J + 498) F t2 g o2.at'.2 o2.err hsp2 hslow
    I.ready.wf hm_t2 htr_t2 htab_t2 hx_t2 hF_t2 (by rw [r31_t2]; exact hroom) (by rw [r31_t2]; exact hbel) hr.2.2
    va h0 (by omega) ((o2.gpr 13#5).trans g13) ((o2.gpr 14#5).trans g14)
  obtain ⟨ret, htr3, _, _, L', hflat', hm3, htab3, hout3, _⟩ := out
  refine OGo.trans ⟨kh, t3, r3, rfl⟩ fun u' eu => ?_
  subst eu
  have a3 : AtWord base.B base.img (base.J + (k + 4)) t3 :=
    ⟨loadedArm64_of_program_eq o2.at'.1 ret.program, ret.pc.trans ((o2.gpr 30#5).trans g30)⟩
  have o3 : At base (k + 4) (here t3) t3 := On.start ret.err a3
  have r31_t3 : (here t3).G 31#5 = z0.G 31#5 :=
    (ret.gpr 31#5 (by decide) (by decide) (by decide) (by decide)).trans r31_t2
  have r16_t3 : (here t3).G 16#5 = z0.G 30#5 :=
    (ret.gpr 16#5 (by decide) (by decide) (by decide) (by decide)).trans ((o2.gpr 16#5).trans g16)
  have r17_t3 : (here t3).G 17#5 = z0.G 13#5 :=
    (ret.gpr 17#5 (by decide) (by decide) (by decide) (by decide)).trans ((o2.gpr 17#5).trans g17)
  have r0_t3 : (here t3).G 0#5 = env.ctx :=
    (ret.gpr 0#5 (by decide) (by decide) (by decide) (by decide)).trans hx_t2
  have r29_t3 : (here t3).G 29#5 = BitVec.ofNat 64 F :=
    (ret.gpr 29#5 (by decide) (by decide) (by decide) (by decide)).trans
      ((o2.gpr 29#5).trans ((gKeep 29#5 (by decide)).trans I.ready.fp))
  have same3 : ∀ rn, rn ∉ inClob → (here t3).G rn = z0.G rn := fun rn h => by
    have n1 : rn ≠ 13#5 := fun e => h (by rw [e]; decide)
    have n2 : rn ≠ 14#5 := fun e => h (by rw [e]; decide)
    have n3 : rn ≠ 15#5 := fun e => h (by rw [e]; decide)
    have n4 : rn ≠ 18#5 := fun e => h (by rw [e]; decide)
    have nk : rn ∉ ([13#5, 14#5, 16#5, 17#5, 30#5, 31#5] : List (BitVec 5)) := fun hm =>
      h (by revert hm; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide)
    exact ((ret.gpr rn n1 n2 n3 n4).trans ((o2.gpr rn).trans (gKeep rn nk))).trans (I.same rn h)
  -- 6: push (x16, x17) back onto `[z0.G 31#5 - 16, z0.G 31#5)`
  refine OGo.trans (o3.code [push' 16#5 17#5 (BitVec.ofInt 7 (-2))] h3
    ⟨by show Aligned ((here t3).G 31#5) 4; rw [r31_t3]; exact al0, trivial⟩).liftM fun t4 o4 => ?_
  have ePush : (here t3).G 31#5 + signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3 = z0.G 31#5 - 16#64 := by
    rw [r31_t3, show (signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3 : BitVec 64) = -16#64 by decide, ← BitVec.sub_eq_add_neg]
  generalize hz4 : exec [push' 16#5 17#5 (BitVec.ofInt 7 (-2))] (here t3) = z4 at o4
  have hG4 : z4.G = up (here t3).G 31#5 (z0.G 31#5 - 16#64) := by rw [← hz4, ← ePush]; rfl
  have hM4 : z4.M = Memory.write_bytes 16 (z0.G 31#5 - 16#64) (two (z0.G 30#5) (z0.G 13#5)) t3.mem := by
    rw [← hz4, ← ePush, ← r16_t3, ← r17_t3]; rfl
  have hq4 : ∀ a : BitVec 64, a.toNat < (z0.G 31#5).toNat - 16 ∨ (z0.G 31#5).toNat ≤ a.toNat → t4.mem a = t3.mem a :=
    fun a ha => by rw [o4.mem, hM4]; exact write_out (by omega) (by omega)
  have I4 : In ver env L0 L' m F z0 z4 t4 policy := by
    refine ⟨⟨hm3.frame (fun sp hsp a h1 h2 => hq4 a ?_) (fun i hi => hq4 _ ?_),
      htab3.congr (fun a h1 h2 => hq4 a (.inr (by omega))),
      htr3.congr I.ready.wf (fun a hx => hq4 a (by have := I.ready.wf.ready_apart hx; omega)),
      I.ready.wf,
      by rw [hG4, up_ne _ _ (by decide)]; exact r0_t3,
      by rw [hG4, up_ne _ _ (by decide)]; exact r29_t3,
      by rw [hG4, up_self, show z0.G 31#5 - 16#64 = z0.G 31#5 + BitVec.ofInt 64 (16 * (-1)) by
          rw [show BitVec.ofInt 64 (16 * (-1)) = -16#64 by decide, ← BitVec.sub_eq_add_neg]];
         exact aligned4_add_mul16 _ (-1) al0,
      by rw [hG4, up_self]; omega⟩,
      hflat'.trans I.flat, hroom, hbel, by rw [hG4, up_self], ?_, ?_, fun a h1 h2 h3 => ?_⟩
    · have hd := (hm3.owned_sep sp hsp).2; unfold HostSpan.disjoint at hd; omega
    · rw [I.ready.wf.ctx_add (by omega)]; omega
    · rw [hM4]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hb : ∀ q, q < 16 → Memory.write_bytes 16 (z0.G 31#5 - 16#64) (two (z0.G 30#5) (z0.G 13#5)) t3.mem
          (z0.G 31#5 - 16#64 + BitVec.ofNat 64 q) = (two (z0.G 30#5) (z0.G 13#5)).extractLsByte q := fun q hq => by
        have ha : (z0.G 31#5 - 16#64 + BitVec.ofNat 64 q).toNat = (z0.G 31#5 - 16#64).toNat + q := add_toNat (by omega)
        rw [write_in (by omega) (by omega) (by omega), ha, Nat.add_sub_cancel_left]
      rw [Memory.getLsbD_read_bytes (by decide), hb _ (by omega), BitVec.getLsbD_extractLsByte, show j / 8 * 8 + j % 8 = j by omega]
      simp [hj, show j % 8 ≤ 7 by omega]
    · intro rn hrn
      have n31 : rn ≠ 31#5 := fun e => hrn (by rw [e]; decide)
      rw [hG4, up_ne _ _ n31]; exact same3 rn hrn
    · rw [hM4, write_out (by omega) (.inr (by omega)), ret.above a (by rw [r31_t2]; exact h1) h2 h3, hm2, o.mem]
      exact I.above a h1 h2 h3
  have g13_4 : z4.G 13#5 = r (.GPR xTmp1) t3 := by rw [hG4, up_ne _ _ (by decide)]; rfl
  -- 7: cbz x13, 238
  refine (At.bz o4 (d := 13#5) (j := 238) h4 (by decide) ⟨hk, by decide⟩).liftM.mono fun u o5 =>
    ⟨L', z4, I4.regs (o5.mem.trans o4.mem.symm) rfl (Same.refl _ _), ?_⟩
  by_cases hz0_13 : z4.G 13#5 = 0#64
  · rw [ite_eq_left hz0_13] at o5; exact .inl o5
  · rw [ite_eq_right hz0_13] at o5
    exact .inr ⟨o5, winPtr_of_armLoadOut (by rw [← g13_4] at hout3; exact hout3) hz0_13⟩

/-- Swap `xWin0` (`16#5`) and `xTmp1` (`13#5`) via `xTmp3` (`15#5`). -/
theorem swapWin_run {k : Nat} (o : At base k z t) (I : In ver env L0 L m F z0 z t)
    (hs : Sub k ([movR 15#5 16#5, movR 16#5 13#5, movR 13#5 15#5].map Arm64Cold.I.op)) :
    Go t (fun u => ∃ z', At base (k + 3) z' u ∧ In ver env L0 L m F z0 z' u ∧
      z'.M = z.M ∧ z'.G 16#5 = z.G 13#5 ∧ z'.G 13#5 = z.G 16#5) := by
  refine Go.mono (o.code [movR 15#5 16#5, movR 16#5 13#5, movR 13#5 15#5] hs ⟨trivial, trivial, trivial, trivial⟩)
    fun u o1 => ⟨_, o1, I.regs (o1.mem.trans o.mem.symm) rfl ?_, rfl, ?_, ?_⟩
  · exact (((Same.refl _ _).up (rd := 15#5) (by decide) _).up (rd := 16#5) (by decide) _).up (rd := 13#5) (by decide) _
  · show up (up (up z.G 15#5 (z.G 16#5)) 16#5 (z.G 13#5)) 13#5 (z.G 16#5) 16#5 = z.G 13#5
    rw [up_ne _ _ (by decide), up_self]
  · show up (up (up z.G 15#5 (z.G 16#5)) 16#5 (z.G 13#5)) 13#5 (z.G 16#5) 13#5 = z.G 16#5
    rw [up_self]

/-- What the pop finds. -/
theorem pop_run {k : Nat} (o : At base k z t) (hc : Sub k [(pop' 30#5 13#5 2#7).op]) (ha : Aligned (z.G 31#5) 4) (sp : z.G 31#5 = z0.G 31#5 - 16#64)
    (saved : Memory.read_bytes 16 (z0.G 31#5 - 16#64) z.M = two (z0.G 30#5) (z0.G 13#5)) :
    Go t (fun u => ∃ z', At base (k + 1) z' u ∧ z'.M = z.M ∧ z'.G 30#5 = z0.G 30#5 ∧ z'.G 13#5 = z0.G 13#5 ∧ z'.G 31#5 = z0.G 31#5 ∧ Same [13#5, 30#5, 31#5] z.G z'.G) := by
  refine Go.mono (o.code [pop' 30#5 13#5 2#7] hc ⟨ha, trivial⟩) fun u o1 => ⟨_, o1, rfl, ?_⟩
  rw [show (exec [pop' 30#5 13#5 2#7] z).G = up (up (up z.G 30#5 (extractLsb' 0 64 (Memory.read_bytes 16 (z.G 31#5) z.M))) 13#5
    (extractLsb' 64 64 (Memory.read_bytes 16 (z.G 31#5) z.M))) 31#5 (z.G 31#5 + signExtend 64 2#7 <<< 3) from rfl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [up_ne _ _ (by decide), up_ne _ _ (by decide), up_self, sp, saved]; exact pair_lo _ _
  · rw [up_ne _ _ (by decide), up_self, sp, saved]; exact pair_hi _ _
  · rw [up_self, sp, show (signExtend 64 2#7 <<< 3 : BitVec 64) = 16#64 by decide, BitVec.sub_add_cancel]
  · exact (((Same.refl _ _).up (rd := 30#5) (by decide) _).up (rd := 13#5) (by decide) _).up (rd := 31#5) (by decide) _

/-- The routine refused: the host stands at `memEnd ver` (behind `lLoadSlow`) with all guest registers,
    `x30`, `x13` (hash), `sp`, and a valid mapped layout `L` (`L.flatPtr = L0.flatPtr`). -/
structure Refused (ver : Version) (env : HostEnv) (L0 : HostLayout) (m : GuestMem) (F : Nat)
    (base : Site) (z0 : Sy) (u : ArmState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  atEnd  : ∃ z', At base (memEnd ver) z' u ∧ Same [14#5, 15#5, 16#5, 17#5, 18#5] z0.G z'.G
  layout : ∃ L : HostLayout, L.flatPtr = L0.flatPtr ∧ GuestMapped ver env L m u ∧ RegionTables ver L m F u
  ready  : HostReady env u
  above  : ∀ a : BitVec 64, (z0.G 31#5).toNat ≤ a.toNat →
             a.toNat < env.stack.base.toNat + env.stack.len →
             (a.toNat < F ∨ F + 160 ≤ a.toNat) → u.mem a = z0.M a

/-- **The way out without an answer.** -/
theorem miss_run (hver : base.ver = ver) (o : At base 238 z t) (I : In ver env L0 L m F z0 z t) :
    Go t (Refused ver env L0 m F base z0) := by
  refine Go.trans (pop_run o (by decide +kernel) I.ready.align I.sp I.saved) fun t1 ⟨z1, o1, hM, h30, h13, h31, s1⟩ => ?_
  refine Go.trans (At.b o1 (j := 497) (by decide +kernel)) fun t2 o2 => ?_
  refine Go.mono (At.out o2) fun u o3 => ?_
  rw [hver] at o3
  have hMu : u.mem = t.mem := o3.mem.trans (hM.trans o.mem.symm)
  refine ⟨⟨z1, o3, fun rn hn => ?_⟩,
    ⟨L, I.flat, I.ready.mapped.frame (fun _ _ _ _ _ => congrFun hMu _) (fun _ _ => congrFun hMu _),
      I.ready.tables.congr (fun _ _ _ => congrFun hMu _)⟩,
    I.ready.hostReady.congr I.ready.wf (fun _ _ => congrFun hMu _),
    fun a h1 h2 h3 => (congrFun o3.mem a).trans ((congrFun hM a).trans (I.above a h1 h2 h3))⟩
  by_cases e1 : rn = 13#5
  · subst e1; exact h13
  by_cases e2 : rn = 30#5
  · subst e2; exact h30
  by_cases e3 : rn = 31#5
  · subst e3; exact h31
  simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hn
  exact (s1 rn (by simp [e1, e2, e3])).trans (I.same rn (by simp [inClob, e1, e2, e3, hn]))

/-! ## An answered call -/

/-- The routine answered: the guest memory is `m'`, `r0` and the exit code are 0, ten units are paid,
    and the host is back at the call site under a layout `L` (`L.flatPtr = L0.flatPtr`). -/
structure Served (ver : Version) (env : HostEnv) (L0 : HostLayout) (m m' : GuestMem) (F : Nat)
    (base : Site) (z0 : Sy) (u : ArmState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  pc     : r .PC u = z0.G 30#5
  err    : r .ERR u = .None
  loaded : CodeBuf.LoadedArm64 u base.B base.img
  r0     : r (.GPR 1#5) u = 0#64
  cu     : r (.GPR 12#5) u = z0.G 12#5 - 10#64
  code   : r (.GPR 13#5) u = 0#64
  top    : r (.GPR 20#5) u = L0.flatPtr .stack + (z0.G 11#5 - 0x200000000#64) - (if base.fixed then 4096#64 else 0#64)
  gpr    : ∀ rn, rn ∉ ([1#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 20#5] : List (BitVec 5)) → r (.GPR rn) u = z0.G rn
  host   : ∃ L : HostLayout, L.flatPtr = L0.flatPtr ∧ GuestMapped ver env L m' u ∧ RegionTables ver L m' F u
  ready  : HostReady env u
  above  : ∀ a : BitVec 64, (z0.G 31#5).toNat ≤ a.toNat →
             a.toNat < env.stack.base.toNat + env.stack.len →
             (a.toNat < F ∨ F + 160 ≤ a.toNat) → u.mem a = z0.M a

theorem setSlice_layout {d : SliceDst} {data : ByteArray} (hsz : data.size = (d.region m).data.size) :
    (∀ rid, (getRegion (m.setSlice d data) rid).vaddr = (getRegion m rid).vaddr ∧ (getRegion (m.setSlice d data) rid).data.size = (getRegion m rid).data.size ∧
      (getRegion (m.setSlice d data) rid).writable = (getRegion m rid).writable) ∧ (m.setSlice d data).extRegions.size = m.extRegions.size := by
  cases d with
  | ext i => exact ⟨fun rid => by cases rid <;> exact ⟨rfl, rfl, rfl⟩, by show (m.extRegions.set! i _).size = _; simp [Array.set!_eq_setIfInBounds]⟩
  | _ => exact ⟨fun rid => by cases rid <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, hsz, rfl⟩, rfl⟩

/-- **The way out with an answer.** `zC` is the state in front of the first new byte. -/
theorem serve_run {zC : Sy} {tC : ArmState} (o : At base 228 z t) (I : In ver env L0 L m F z0 zC tC) (hC : tC.mem = zC.M)
    (hs : Same [13#5, 14#5, 15#5, 16#5, 17#5] zC.G z.G) {d : SliceDst} {off n : Nat} (hv : (ownerOf d).Valid m) (hf : off + n ≤ (span L m (ownerOf d)).len)
    {data : ByteArray} {V : Nat → BitVec 8} (hsz : data.size = (d.region m).data.size) (hin : ∀ i, i < n → (data.get! (off + i)).toBitVec = V i)
    (hout : ∀ j, j < data.size → (j < off ∨ off + n ≤ j) → data.get! j = (d.region m).data.get! j)
    (hd : Done zC.M z.M ((span L m (ownerOf d)).base + BitVec.ofNat 64 off) V 0 n) :
    Go t (Served ver env L0 m (m.setSlice d data) F base z0) := by
  have hown := owns_of_valid (L := L) hv
  have hcan := I.ready.mapped.owned_canon _ hown
  have hsep := (I.ready.mapped.owned_sep _ hown).2
  have hsc := I.ready.wf.stack_canon
  have hr := I.ready.room
  have hroom := I.room
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan hsc
  unfold HostSpan.disjoint at hsep
  rw [I.sp] at hr
  have n16 := sub_sixteen (x := z0.G 31#5) (by omega)
  rw [n16] at hr
  have hD : ((span L m (ownerOf d)).base + BitVec.ofNat 64 off).toNat = (span L m (ownerOf d)).base.toNat + off := add_toNat (by omega)
  have out : ∀ x : BitVec 64, x.toNat < (span L m (ownerOf d)).base.toNat ∨ (span L m (ownerOf d)).base.toNat + (span L m (ownerOf d)).len ≤ x.toNat → z.M x = zC.M x := fun x hx => hd.other (by omega)
  have sp : z.G 31#5 = z0.G 31#5 - 16#64 := (hs _ (by decide)).trans I.sp
  have saved : Memory.read_bytes 16 (z0.G 31#5 - 16#64) z.M = two (z0.G 30#5) (z0.G 13#5) := by
    rw [← I.saved]
    refine read_same (by decide) fun i hi => out _ ?_
    have ha : (z0.G 31#5 - 16#64 + BitVec.ofNat 64 i).toNat = (z0.G 31#5 - 16#64).toNat + i := add_toNat (by omega)
    omega
  refine Go.trans (pop_run o (by decide +kernel) (by rw [hs _ (by decide)]; exact I.ready.align) sp saved) fun t1 ⟨z1, o1, hM, h30, h13, h31, s1⟩ => ?_
  let l : List Arm64Cold.I := [subI 12#5 12#5 10#12, movz 1#5 0#16 0#2, ldr 13#5 0#5 .b8 15#12, movz 14#5 2#16 2#2, subR 14#5 11#5 14#5, addR 20#5 13#5 14#5]
  refine Go.trans (o1.code l (by decide +kernel) ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) fun t2 o2 => ?_
  refine Go.trans (At.one o2 (topI base.fixed) (top_at _ _) trivial) fun t3 o3 => ?_
  refine Go.trans (o3.code [movz 13#5 0#16 0#2] (by decide +kernel) ⟨trivial, trivial⟩) fun t4 o4 => ?_
  have zero : BitVec.partInstall ((0#2 : BitVec 2) ++ 0b0000#4).toNat 16 0#16 0#64 = 0#64 := by decide
  have two' : BitVec.partInstall ((2#2 : BitVec 2) ++ 0b0000#4).toNat 16 2#16 0#64 = 0x200000000#64 := by decide
  generalize hz2 : exec [movz 13#5 0#16 0#2] ((topI base.fixed).f (exec l z1)) = z2 at o4
  let P := setWidth 64 (Memory.read_bytes 8 (z1.G 0#5 + BitVec.ofNat 64 0x78) z1.M)
  have hG : z2.G = up (up (up (up (up (up (up (up z1.G 12#5 (z1.G 12#5 - 10#64)) 1#5 0#64) 13#5 P) 14#5 0x200000000#64) 14#5 (z1.G 11#5 - 0x200000000#64))
      20#5 (P + (z1.G 11#5 - 0x200000000#64))) 20#5 (P + (z1.G 11#5 - 0x200000000#64) - (if base.fixed then 4096#64 else 0#64))) 13#5 0#64 := by
    rw [← hz2, ← zero, ← two']; rfl
  have hM2 : z2.M = z.M := by rw [← hz2]; exact hM
  have s2 : Same [1#5, 12#5, 13#5, 14#5, 20#5, 30#5, 31#5] z.G z2.G := by
    rw [hG]
    exact ((((((((s1.mono (by decide)).up (rd := 12#5) (by decide) _).up (rd := 1#5) (by decide) _).up (rd := 13#5) (by decide) _).up (rd := 14#5) (by decide) _).up (rd := 14#5) (by decide) _).up
      (rd := 20#5) (by decide) _).up (rd := 20#5) (by decide) _).up (rd := 13#5) (by decide) _
  have past : ∀ rn, rn ∉ ([1#5, 12#5, 13#5, 14#5, 20#5] : List (BitVec 5)) → z2.G rn = z1.G rn := fun rn hn => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hn
    obtain ⟨a, b, c, d, e⟩ := hn
    rw [hG, up_ne _ _ c, up_ne _ _ e, up_ne _ _ e, up_ne _ _ d, up_ne _ _ d, up_ne _ _ c, up_ne _ _ a, up_ne _ _ b]
  have k30 : z2.G 30#5 = z0.G 30#5 := (past _ (by decide)).trans h30
  have k31 : z2.G 31#5 = z0.G 31#5 := (past _ (by decide)).trans h31
  refine Go.mono (At.ret o4 (by decide +kernel)) fun u ⟨pc, err, pr, g, mm⟩ => ?_
  have hu : u.mem = z.M := mm.trans hM2
  have hz0 : ∀ rn, rn ∉ inClob → z.G rn = z0.G rn := fun rn h =>
    (hs rn (fun e => h (by revert e; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h | h | h | h) <;> simp [inClob, h]))).trans (I.same rn h)
  obtain ⟨l1, -⟩ := setSlice_layout (m := m) (d := d) hsz
  have mapped' : GuestMapped ver env L (m.setSlice d data) u := mapped_setSlice I.ready.mapped I.ready.wf hv hf hsz hin hout (by rw [hu, hC]; exact hd)
  have tables' : RegionTables ver L (m.setSlice d data) F u :=
    (I.ready.tables.congr (fun x h1 h2 => by rw [hu, out x (by omega), hC])).relayout rfl rfl l1
  have ready' : HostReady env u :=
    I.ready.hostReady.congr I.ready.wf (fun x hx => by
      rw [hu, out x (I.ready.mapped.ready_apart hx hown), hC])
  exact {
    pc := pc.trans k30
    err := err
    loaded := loadedArm64_of_program_eq o4.at'.1 pr
    r0 := by rw [g, hG]; rfl
    cu := by
      rw [g, ← hz0 12#5 (by decide), ← s1 12#5 (by decide), hG]; rfl
    code := by rw [g, hG, up_self]
    top := by
      have e : P = L0.flatPtr .stack := by
        have h := mapped'.flat_ptr .stack
        show setWidth 64 _ = _
        rw [BitVec.setWidth_eq, ← congrFun I.flat .stack, ← h, hM, ← hu, s1 _ (by decide), hz0 _ (by decide), ← I.same _ (by decide), I.ready.ctx]
        exact (Arm64Walk.read_state _ _ _).symm
      rw [g, ← e, ← hz0 11#5 (by decide), ← s1 11#5 (by decide), hG]; rfl
    gpr := fun rn hn => by
      rw [g]
      by_cases e2 : rn = 30#5
      · subst e2; exact k30
      by_cases e3 : rn = 31#5
      · subst e3; exact k31
      simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hn
      exact (s2 rn (by simp [e2, e3, hn])).trans (hz0 rn (by simp [inClob, e2, e3, hn]))
    host := ⟨L, I.flat, mapped', tables'⟩
    ready := ready'
    above := fun a h1 h2 h3 => by rw [hu, out a (by omega)]; exact I.above a h1 h2 h3 }

#trjitt_verify_axioms push_run
#trjitt_verify_axioms findTo_run
#trjitt_verify_axioms find_run
#trjitt_verify_axioms lazyCall_run
#trjitt_verify_axioms swapWin_run
#trjitt_verify_axioms miss_run
#trjitt_verify_axioms serve_run

end Trjitt.Backend.Arm64MemRoutine
