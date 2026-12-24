-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64MemLook
import Trjitt.Backend.Arm64MemGuest

/-!
# Between the push and the pop

`In`: the routine has pushed the link register and the hash. `find_run` looks one slice up from there, `miss_run` puts everything
back and reaches the helper behind the routine, and `serve_run` ends an answered call: the new bytes are in place, the guest memory
is the one with the same new bytes, and the host is back at the site.
-/

namespace Trjitt.Backend.Arm64MemRoutine

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64Cold
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout span)
open Trjitt.Backend.X64StoreFaultGuest (owns_span)
open Trjitt.Backend.X64OpSimMem (WinPtr)
open Trjitt.SvmSyscalls Trjitt.Backend.MemSyscalls

set_option autoImplicit false

variable {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {F : Nat} {base : Site} {z0 z : Sy} {t : ArmState}

theorem read_same {n : Nat} {a : BitVec 64} {M M' : Memory} (hn : n < 2 ^ 64) (h : ∀ i, i < n → M' (a + BitVec.ofNat 64 i) = M (a + BitVec.ofNat 64 i)) :
    Memory.read_bytes n a M' = Memory.read_bytes n a M := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Memory.getLsbD_read_bytes (by omega), Memory.getLsbD_read_bytes (by omega), h _ (by omega)]

/-- The bytes the routine may leave changed: 48 below the stack pointer, and the guess table. -/
def Quiet48 (env : HostEnv) (z0 : Sy) (M : Memory) : Prop :=
  ∀ a : BitVec 64, ¬ ((z0.G 31#5).toNat - 48 ≤ a.toNat ∧ a.toNat < (z0.G 31#5).toNat) → ¬ Hint env.ctx a → M a = z0.M a

/-- Inside the routine, entered with `z0`. -/
structure In (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem) (F : Nat) (z0 z : Sy) (t : ArmState) : Prop where
  ready : Ready ver env L m F z t
  room  : env.stack.base.toNat + 48 ≤ (z0.G 31#5).toNat
  sp    : z.G 31#5 = z0.G 31#5 - 16#64
  saved : Memory.read_bytes 16 (z0.G 31#5 - 16#64) z.M = two (z0.G 30#5) (z0.G 13#5)
  same  : Same [13#5, 14#5, 15#5, 16#5, 17#5, 30#5, 31#5] z0.G z.G
  mem   : Quiet48 env z0 z.M

theorem sub_sixteen {x : BitVec 64} (h : 16 ≤ x.toNat) : (x - 16#64).toNat = x.toNat - 16 := by
  rw [BitVec.toNat_sub]; have := x.isLt; simp only [BitVec.toNat_ofNat]; omega

/-- Registers move, memory stays. -/
theorem In.regs (I : In ver env L m F z0 z t) {z' : Sy} {t' : ArmState} (hm : t'.mem = t.mem) (hM : z'.M = z.M) (hs : Same [13#5, 14#5, 15#5, 16#5, 17#5, 30#5] z.G z'.G) :
    In ver env L m F z0 z' t' where
  ready := I.ready.keep hm (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide))
  room := I.room
  sp := (hs _ (by decide)).trans I.sp
  saved := by rw [hM]; exact I.saved
  same := I.same.trans (hs.mono (by decide))
  mem := by rw [hM]; exact I.mem

/-- **The push.** -/
theorem push_run {k : Nat} (o : At base k z t) (hc : Sub k [(push' 30#5 13#5 (BitVec.ofInt 7 (-2))).op]) (R : Ready ver env L m F z t) (room : env.stack.base.toNat + 48 ≤ (z.G 31#5).toNat) :
    Go t (fun u => ∃ z', At base (k + 1) z' u ∧ In ver env L m F z z' u) := by
  refine Go.mono (o.code [push' 30#5 13#5 (BitVec.ofInt 7 (-2))] hc ⟨R.align, trivial⟩) fun u o1 => ⟨_, o1, ?_⟩
  have e : z.G 31#5 + signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3 = z.G 31#5 - 16#64 := by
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
  refine ⟨⟨R.mapped.frame (fun sp hsp a h1 h2 => hq a ?_) (fun i hi => hq _ ?_), R.tables.congr (fun a h1 h2 => hq a (.inr (by omega))), R.wf, by rw [hG]; exact (up_ne _ _ (by decide)).trans R.ctx,
    by rw [hG]; exact (up_ne _ _ (by decide)).trans R.fp, ?_, by rw [hG, up_self]; omega⟩, room, by rw [hG, up_self], ?_, ?_, fun a h1 _ => ?_⟩
  · have hd := (R.mapped.owned_sep sp hsp).2
    unfold HostSpan.disjoint at hd
    omega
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

/-- **One slice.** Either nothing serves it, or `xTmp1` is its host address. -/
theorem find_run {k n : Nat} (wr : Bool) {rv : BitVec 5} (o : At base k z t) (I : In ver env L m F z0 z t) (hrv : rv ≠ 31#5) (hrv' : rv ∉ ([13#5, 14#5, 15#5, 16#5, 17#5, 30#5, 31#5] : List (BitVec 5)))
    (h1 : Sub k [(movR 13#5 rv ⟨by decide, hrv⟩).op]) (h2 : Sub (k + 1) [encodeBl (dist 26 (k + 1) (lk wr))]) (h3 : Sub (k + 2) [encodeCbz64 13#5 (dist 19 (k + 2) 238)]) (hk : k + 2 < 430)
    {va : UInt64} (hv : z0.G rv = va.toBitVec) (hn : (z0.G 4#5).toNat = n) (h0 : 0 < n) (hlt : n < 4096) (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false) :
    Go t (fun u => ∃ z', In ver env L m F z0 z' u ∧ ((At base 238 z' u) ∨ (At base (k + 3) z' u ∧ WinPtr L m va.toNat n wr (z'.G 13#5) ∧ z'.G 16#5 = z.G 16#5))) := by
  refine Go.trans (o.code [movR 13#5 rv ⟨by decide, hrv⟩] h1 ⟨trivial, trivial⟩) fun t1 o1 => ?_
  refine Go.trans (At.bl o1 (j := lk wr) h2 ⟨by show k + 1 < 430; omega, by cases wr <;> decide⟩) fun t2 o2 => ?_
  have o2 : At base (lk wr) ⟨up (up z.G 13#5 (z.G rv)) 30#5 (base.at (k + 2)), z.F, z.M⟩ t2 := o2
  generalize hz2 : (⟨up (up z.G 13#5 (z.G rv)) 30#5 (base.at (k + 2)), z.F, z.M⟩ : Sy) = z2 at o2
  have hG : z2.G = up (up z.G 13#5 (z.G rv)) 30#5 (base.at (k + 2)) := by rw [← hz2]
  have I2 : In ver env L m F z0 z2 t2 := I.regs (o2.mem.trans (by rw [← hz2]; exact o.mem.symm)) (by rw [← hz2])
    (by rw [hG]; exact ((Same.refl _ _).up (rd := 13#5) (by decide) _).up (rd := 30#5) (by decide) _)
  refine Go.trans (look_run (j := k + 2) wr o2 I2.ready (va := va) (n := n) ?_ ?_ h0 hlt (by rw [hG, up_self]) cfg hg) fun t3 ⟨z3, o3, s3, c3, f3⟩ => ?_
  · rw [hG, up_ne _ _ (by decide), up_self, I.same rv hrv', hv]
  · rw [hG, up_ne _ _ (by decide), up_ne _ _ (by decide), I.same _ (by decide), hn]
  -- the push is above what the lookup writes
  have hr := I2.ready.room
  have hroom := I.room
  have hsc := I.ready.wf.stack_canon
  have hcs := I.ready.wf.ctx_stack
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  rw [I2.sp] at hr c3
  have n16 := sub_sixteen (x := z0.G 31#5) (by omega)
  have hc3 : Calm env.ctx (z0.G 31#5 - 16#64) t2.mem t3.mem := by rw [o2.mem, o3.mem]; exact c3
  have I3 : In ver env L m F z0 z3 t3 := by
    refine ⟨I2.ready.calm (by rw [I2.sp]; exact hc3) (s3 _ (by decide)) (s3 _ (by decide)) (s3 _ (by decide)), I.room, (s3 _ (by decide)).trans I2.sp, ?_, I2.same.trans (s3.mono (by decide)), fun a h1 h2 => ?_⟩
    · rw [← I2.saved]
      refine read_same (by decide) fun i hi => c3 _ ?_ ?_ <;> (have ha : (z0.G 31#5 - 16#64 + BitVec.ofNat 64 i).toNat = (z0.G 31#5 - 16#64).toNat + i := add_toNat (by omega))
      · unfold Below; omega
      · unfold Hint; omega
    · exact (c3 a (by unfold Below; omega) h2).trans (I2.mem a h1 h2)
  refine Go.mono (At.bz o3 (d := 13#5) (j := 238) h3 (by decide) ⟨hk, by decide⟩) fun u o4 => ⟨z3, I3.regs (o4.mem.trans o3.mem.symm) rfl (Same.refl _ _), ?_⟩
  by_cases h : z3.G 13#5 = 0#64
  · rw [ite_eq_left h] at o4; exact .inl o4
  · rw [ite_eq_right h] at o4
    refine .inr ⟨o4, f3.resolve_left h, (s3 _ (by decide)).trans ?_⟩
    rw [hG, up_ne _ _ (by decide), up_ne _ _ (by decide)]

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

/-- The routine refused: the host is behind it with the registers it came with. -/
def Refused (env : HostEnv) (base : Site) (z0 : Sy) (u : ArmState) : Prop :=
  ∃ z', At base 430 z' u ∧ Same [14#5, 15#5, 16#5, 17#5] z0.G z'.G ∧ Quiet48 env z0 z'.M

/-- **The way out without an answer.** -/
theorem miss_run (o : At base 238 z t) (I : In ver env L m F z0 z t) : Go t (Refused env base z0) := by
  refine Go.trans (pop_run o (by decide +kernel) I.ready.align I.sp I.saved) fun t1 ⟨z1, o1, hM, h30, h13, h31, s1⟩ => ?_
  refine Go.mono (At.b o1 (j := 430) (by decide +kernel)) fun u o2 => ⟨z1, o2, fun rn hn => ?_, by rw [hM]; exact I.mem⟩
  by_cases e1 : rn = 13#5
  · subst e1; exact h13
  by_cases e2 : rn = 30#5
  · subst e2; exact h30
  by_cases e3 : rn = 31#5
  · subst e3; exact h31
  simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hn
  exact (s1 rn (by simp [e1, e2, e3])).trans (I.same rn (by simp [e1, e2, e3, hn]))

/-! ## An answered call -/

/-- The routine answered: the guest memory is `m'`, `r0` and the exit code are 0, ten units are paid, and the host is at the site. -/
structure Served (ver : Version) (env : HostEnv) (L : HostLayout) (m m' : GuestMem) (base : Site) (z0 : Sy) (u : ArmState) : Prop where
  pc     : r .PC u = z0.G 30#5
  err    : r .ERR u = .None
  loaded : CodeBuf.LoadedArm64 u base.B base.img
  r0     : r (.GPR 1#5) u = 0#64
  cu     : r (.GPR 12#5) u = z0.G 12#5 - 10#64
  code   : r (.GPR 13#5) u = 0#64
  top    : r (.GPR 20#5) u = L.flatPtr .stack + (z0.G 11#5 - 0x200000000#64) - (if base.fixed then 4096#64 else 0#64)
  gpr    : ∀ rn, rn ∉ ([1#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 20#5] : List (BitVec 5)) → r (.GPR rn) u = z0.G rn
  mapped : GuestMapped ver env L m' u
  fixed  : L.Fixed m → L.Fixed m'
  layout : ∀ rid, (getRegion m' rid).vaddr = (getRegion m rid).vaddr ∧ (getRegion m' rid).data.size = (getRegion m rid).data.size ∧ (getRegion m' rid).writable = (getRegion m rid).writable
  mem    : ∀ a : BitVec 64, ¬ ((z0.G 31#5).toNat - 48 ≤ a.toNat ∧ a.toNat < (z0.G 31#5).toNat) → ¬ Hint env.ctx a →
             (∀ sp, L.Owns m sp → a.toNat < sp.base.toNat ∨ sp.base.toNat + sp.len ≤ a.toNat) → u.mem a = z0.M a

theorem setSlice_layout {d : SliceDst} {data : ByteArray} (hsz : data.size = (d.region m).data.size) :
    (∀ rid, (getRegion (m.setSlice d data) rid).vaddr = (getRegion m rid).vaddr ∧ (getRegion (m.setSlice d data) rid).data.size = (getRegion m rid).data.size ∧
      (getRegion (m.setSlice d data) rid).writable = (getRegion m rid).writable) ∧ (m.setSlice d data).extRegions.size = m.extRegions.size := by
  cases d with
  | ext i => exact ⟨fun rid => by cases rid <;> exact ⟨rfl, rfl, rfl⟩, by show (m.extRegions.set! i _).size = _; simp [Array.set!_eq_setIfInBounds]⟩
  | _ => exact ⟨fun rid => by cases rid <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, hsz, rfl⟩, rfl⟩

/-- **The way out with an answer.** `zC` is the state in front of the first new byte. -/
theorem serve_run {zC : Sy} {tC : ArmState} (o : At base 228 z t) (I : In ver env L m F z0 zC tC) (hC : tC.mem = zC.M)
    (hs : Same [13#5, 14#5, 15#5, 16#5, 17#5] zC.G z.G) {d : SliceDst} {off n : Nat} (hv : (ownerOf d).Valid m) (hf : off + n ≤ (span L m (ownerOf d)).len)
    {data : ByteArray} {V : Nat → BitVec 8} (hsz : data.size = (d.region m).data.size) (hin : ∀ i, i < n → (data.get! (off + i)).toBitVec = V i)
    (hout : ∀ j, j < data.size → (j < off ∨ off + n ≤ j) → data.get! j = (d.region m).data.get! j)
    (hd : Done zC.M z.M ((span L m (ownerOf d)).base + BitVec.ofNat 64 off) V 0 n) :
    Go t (Served ver env L m (m.setSlice d data) base z0) := by
  have hown := owns_span (L := L) hv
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
  refine Go.trans (At.one o2 (topI base.fixed) (top_at _) trivial) fun t3 o3 => ?_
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
  have hz0 : ∀ rn, rn ∉ ([13#5, 14#5, 15#5, 16#5, 17#5, 30#5, 31#5] : List (BitVec 5)) → z.G rn = z0.G rn := fun rn h =>
    (hs rn (fun e => h (by revert e; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h | h | h | h) <;> simp [h]))).trans (I.same rn h)
  obtain ⟨l1, l2⟩ := setSlice_layout (m := m) (d := d) hsz
  have mapped' : GuestMapped ver env L (m.setSlice d data) u := mapped_setSlice I.ready.mapped I.ready.wf hv hf hsz hin hout (by rw [hu, hC]; exact hd)
  exact {
    pc := pc.trans k30
    err := err
    loaded := loadedArm64_of_program_eq o4.at'.1 pr
    r0 := by rw [g, hG]; rfl
    cu := by
      rw [g, ← hz0 12#5 (by decide), ← s1 12#5 (by decide), hG]; rfl
    code := by rw [g, hG, up_self]
    top := by
      have e : P = L.flatPtr .stack := by
        have h := mapped'.flat_ptr .stack
        show setWidth 64 _ = _
        rw [BitVec.setWidth_eq, ← h, hM, ← hu, s1 _ (by decide), hz0 _ (by decide), ← I.same _ (by decide), I.ready.ctx]
        exact (Arm64Walk.read_state _ _ _).symm
      rw [g, ← e, ← hz0 11#5 (by decide), ← s1 11#5 (by decide), hG]; rfl
    gpr := fun rn hn => by
      rw [g]
      by_cases e2 : rn = 30#5
      · subst e2; exact k30
      by_cases e3 : rn = 31#5
      · subst e3; exact k31
      simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hn
      exact (s2 rn (by simp [e2, e3, hn])).trans (hz0 rn (by simp [e2, e3, hn]))
    mapped := mapped'
    fixed := fun h i hi => h i (by rw [← l2]; exact hi)
    layout := l1
    mem := fun a h1 h2 h3 => by rw [hu, out a (h3 _ hown)]; exact I.mem a h1 h2 }

#trjitt_verify_axioms push_run
#trjitt_verify_axioms find_run
#trjitt_verify_axioms miss_run
#trjitt_verify_axioms serve_run

end Trjitt.Backend.Arm64MemRoutine
