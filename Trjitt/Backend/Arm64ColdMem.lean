import Trjitt.Backend.Arm64ColdLoop

/-!
# Guest memory in the ARM64 cold stepper

A load or store calls the shared lookup helper, whose contract keeps the native frame, every register but the scratch ones and
the guest's registers in the context. `load_step` and `store_step` then do the access, or go to the access-violation label. A
store may call the host for a copy-on-write region, so it runs on the oracle machine and may leave another layout behind.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64FrameHost Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64Driver (ImageAt)
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (upd RefAt WordAt TokAt rhsOf)
open Trjitt.Backend.BitVecBridges

set_option maxHeartbeats 400000
set_option autoImplicit false

/-- Steps of the machine with host calls that leave the host's side alone. -/
def OGo {policy : HostLayout → GuestMem → Prop} {ver : Version} {env : HostEnv} {sys : SyscallHandler} (H : HostCallContract ver env sys policy) (g : HostSide) (s : ArmState) (Q : ArmState → Prop) : Prop :=
  ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ Q t

section
variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ver env sys policy} {g : HostSide} {sp fb lr dep : BitVec 64} {HL : HostLayout} {m : GuestMem}
  {R : Nat → UInt64} {E : Memory} {s t : ArmState}
  {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {P : Par} {G G' : Regs} {pc : Nat} {md rf cu rd : BitVec 64} {k : Nat}

theorem Go.lift {Q : ArmState → Prop} (h : Go s Q) : OGo H g s Q := by
  obtain ⟨k, t, a, q⟩ := h; exact ⟨k, t, stepN_oracle H g a, q⟩
theorem OGo.trans {Q Q' : ArmState → Prop} (h : OGo H g s Q) (h' : ∀ t, Q t → OGo H g t Q') : OGo H g s Q' := by
  obtain ⟨k, t, a, q⟩ := h
  obtain ⟨k', t', a', q'⟩ := h' t q
  exact ⟨k + k', t', a.trans a', q'⟩
theorem OGo.mono {Q Q' : ArmState → Prop} (h : OGo H g s Q) (h' : ∀ t, Q t → Q' t) : OGo H g s Q' := by
  obtain ⟨k, t, a, q⟩ := h; exact ⟨k, t, a, h' t q⟩

/-- The lookup helpers of an image. -/
structure Helps (ver : Version) (base : BitVec 64) (img : ByteArray) (tl ts : Nat) : Prop where
  load  : ∀ s : ArmState, CodeBuf.LoadedArm64 s base img → HelperAt false base tl s (lazyLoadHelperWords ver)
  store : ∀ s : ArmState, CodeBuf.LoadedArm64 s base img → HelperAt true base ts s (storeHelperWords ver)

/-- What an access may change on the way. -/
abbrev memRegs : List (BitVec 5) := [9#5, 10#5, 13#5, 14#5, 15#5, 18#5, 30#5]

theorem width_word (w : MemWidth) : BitVec.partInstall ((0#2 : BitVec 2) ++ 0b0000#4).toNat 16 (BitVec.ofNat 16 w.bytes.toNat) 0#64 = BitVec.ofNat 64 w.bytes.toNat := by cases w <;> decide

theorem Cold.of_on {policy : HostLayout → GuestMem → Prop} (g : Ground env sp fb) {F : BitVec 4 → Option Bool} (h : On base img k ⟨G, F, t.mem⟩ t) (L : Loop env sp fb dep pc md rf cu G) (h1 : G 1#5 = rd)
    (H : Held ver env sp fb lr HL m R E t policy) : Cold ver env sp fb lr dep E base img HL m R pc md rf cu rd k t policy :=
  ⟨G, ⟨h.err, h.at', h.gpr, fun _ _ h => (by cases h), rfl⟩, L, h1, H⟩

theorem Ground.align16 (g : Ground env sp fb) : Aligned (sp - 16#64) 4 := by
  rw [show (sp - 16#64 : BitVec 64) = sp + BitVec.ofInt 64 (16 * (-1)) from by rw [BitVec.sub_eq_add_neg]; rfl]
  exact aligned4_add_mul16 sp (-1) g.align

/-- **A load.** A `TRJITT_EXT_REGION_LAZY_READ` region may open behind it. -/
theorem load_step {policy : HostLayout → GuestMem → Prop}
    {H : HostCallContract ver env sys policy} (g0 : Ground env sp fb) (Hp : Helps ver base img (T P.tl) (T P.ts)) {w : MemWidth} {st av : UInt32}
    (C : LAt base img T n k (ldL w av P.tl ++ [bTo st])) (h : On base img k ⟨G, noF, s.mem⟩ s) (L : Loop env sp fb dep pc md rf cu G) (h1 : G 1#5 = rd)
    (Hd : Held ver env sp fb lr HL m R E s policy) {b : Nat} {o : Int16} (hb : b < 11) (h7 : G 7#5 = BitVec.ofNat 64 b) (h8 : G 8#5 = (sextInt64 o.toInt).toBitVec) :
    OGo H g s (fun t => ∃ HL', HL'.flatPtr = HL.flatPtr ∧ match m.load w (R b + sextInt64 o.toInt) with
      | some x => ∃ G', On base img (T st) ⟨G', noF, t.mem⟩ t ∧ G' 10#5 = x.toBitVec ∧ Same memRegs G G' ∧ Held ver env sp fb lr HL' m R E t policy
      | none => Cold ver env sp fb lr dep E base img HL' m R pc md rf cu rd (T av) t policy) := by
  haveI := Hd.host.mapped.policy_ok
  pieces [ldL] at C
  obtain ⟨c1, ⟨c2, c3, c4, -⟩, c5, -⟩ := C
  obtain ⟨l1, l2, l3, l4⟩ := g0.lines
  have g1 := g0.lo
  have g2 := g0.le
  have g3 := g0.hi
  generalize hv : R b + sextInt64 o.toInt = v
  -- the address and the width
  refine OGo.trans (h.run _ c1 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩).lift fun u hu => ?_
  have e13 : hu.sy.G 13#5 = v.toBitVec := by
    show setWidth 64 (Memory.read_bytes 8 (G 0#5 + (G 7#5 <<< (3#6 : BitVec 6).toNat) + zeroExtend 64 0#12 <<< 3) s.mem) + G 8#5 = _
    rw [add0, L.ctx, h7, reg_addr, Hd.regs b hb, h8, ← hv]; exact congrArg (· + _) (BitVec.setWidth_eq _)
  have e14 : hu.sy.G 14#5 = BitVec.ofNat 64 w.bytes.toNat := width_word w
  have s1 : Same memRegs G hu.sy.G := by same
  refine OGo.trans (hu.bl c2).lift fun u1 hu1 => ?_
  have s2 : Same memRegs G hu1.sy.G := s1.up (by decide) _
  have H1 : Held ver env sp fb lr HL m R E u1 policy := Hd.congr g0 hu1.mem
  have L1 : Loop env sp fb dep pc md rf cu hu1.sy.G := L.same s2 (by decide)
  have x0 : r (.GPR xCtx) u1 = env.ctx := (hu1.gpr _).trans L1.ctx
  have xs : r (.GPR 31#5) u1 = sp - 16#64 := (hu1.gpr _).trans L1.sp
  -- the helper
  obtain ⟨kh, u2, r2, out⟩ := lazyLoadHelperAt H base (T P.tl) fb.toNat u1 g hu1.at'.2 hu1.err
    (align_of hu1 (by show Aligned (hu1.sy.G 31#5) 4; rw [L1.sp]; exact g0.align16))
    (Hp.load u1 hu1.at'.1) g0.wf H1.host.mapped H1.host.ready H1.host.tables x0
    (congrArg BitVec.toNat ((hu1.gpr _).trans L1.fb))
    (by rw [xs, l4]; omega) (by rw [xs, l4]; omega) (by omega)
    v (memWidth_bytes_pos w).1 (by cases w <;> decide) ((hu1.gpr _).trans e13) ((hu1.gpr _).trans e14)
  have ret := out.ret
  have a2 : AtWord base img (k + 6) u2 := atWord_next hu1.at' ret.program (ret.pc.trans ((hu1.gpr _).trans rfl))
  have hu2 := On.start ret.err a2
  have s3 : Same memRegs G (here u2).G := fun rn hn => by
    refine ((ret.gpr rn ?_ ?_ ?_ ?_).trans (hu1.gpr rn)).trans (s2 rn hn) <;> (rintro rfl; exact hn (by decide))
  obtain ⟨HL', e, H2, ans⟩ := H1.lazyLoaded g0 x0 xs out
  refine OGo.trans ⟨kh, u2, r2, rfl⟩ fun u' eu => ?_
  subst eu
  rcases armLoadOut_settled H2.host.mapped w v out.live ans with ⟨zero, hnone⟩ | ⟨hne, p, hp, hin, hl, hhost⟩
  · refine (hu2.zero c3 zero).lift.mono fun u3 hu3 => ⟨HL', e, ?_⟩
    rw [hnone]
    exact Cold.of_on g0 (hu3.weak (z' := ⟨(here u2).G, noF, u3.mem⟩) (fun _ => rfl) hu3.mem.symm (fun _ _ h => h))
      (L.same s3 (by decide)) ((s3 _ (by decide)).trans h1) (H2.congr g0 hu3.mem)
  · refine OGo.trans (hu2.nonzero c3 hne).lift fun u3 hu3 => ?_
    refine OGo.trans (hu3.run (T := T) (n := n) [ldr 10#5 13#5 w 0#12] ⟨c4, trivial⟩ ⟨trivial, trivial⟩).lift fun u4 hu4 => ?_
    refine (hu4.b c5).lift.mono fun u5 hu5 => ⟨HL', e, ?_⟩
    rw [hl]
    have m5 : u5.mem = u2.mem := hu5.mem
    refine ⟨hu5.sy.G, hu5.weak (fun _ => rfl) hu5.mem.symm (fun _ _ h => (by cases h)), ?_, s3.trans (by same), H2.congr g0 m5⟩
    show setWidth 64 (Memory.read_bytes w.bytes.toNat (r (.GPR 13#5) u2 + zeroExtend 64 0#12 <<< lg w) u2.mem) = _
    rw [add0, show r (.GPR 13#5) u2 = _ from hhost, ← Arm64Walk.read_state]
    refine lnsym_read_mem_bytes_eq_readRegionBytes u2 p.2 p.1 w _ (fun k hk => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact placed_synced H2.host.mapped p hp _ (by have := hin.2; omega)

/-- **A store.** The regions may have moved behind it. -/
theorem store_step {H : HostCallContract ver env sys} (hs : ServesFaults H) (g0 : Ground env sp fb) (Hp : Helps ver base img (T P.tl) (T P.ts)) {w : MemWidth} {nx av : UInt32}
    (C : LAt base img T n k (stL w av P.ts ++ [bTo nx])) (h : On base img k ⟨G, noF, s.mem⟩ s) (L : Loop env sp fb dep pc md rf cu G) (h1 : G 1#5 = rd)
    (Hd : Held ver env sp fb lr HL m R E s) {b : Nat} {o : Int16} (h10 : G 10#5 = (R b).toBitVec) (h8 : G 8#5 = (sextInt64 o.toInt).toBitVec) {x : UInt64}
    (h11 : G 11#5 = x.toBitVec) {cfg : AgaveConfig} (hg : cfg.enableStackFrameGaps = false) :
    OGo H g s (fun t => ∃ HL', HL'.flatPtr = HL.flatPtr ∧ match m.storeWithCfg cfg w (R b + sextInt64 o.toInt) x with
      | some m' => ExtMemLayoutEq m m' ∧ ∃ G', On base img (T nx) ⟨G', noF, t.mem⟩ t ∧ Same memRegs G G' ∧ Held ver env sp fb lr HL' m' R E t
      | none => Cold ver env sp fb lr dep E base img HL' m R pc md rf cu rd (T av) t) := by
  pieces [stL] at C
  obtain ⟨c1, ⟨c2, c3, c4, -⟩, c5, -⟩ := C
  obtain ⟨l1, l2, l3, l4⟩ := g0.lines
  have g1 := g0.lo
  have g2 := g0.le
  have g3 := g0.hi
  generalize hv : R b + sextInt64 o.toInt = v
  refine OGo.trans (h.run _ c1 ⟨trivial, trivial, trivial, trivial⟩).lift fun u hu => ?_
  have e13 : hu.sy.G 13#5 = v.toBitVec := by show G 10#5 + G 8#5 = _; rw [h10, h8, ← hv]; rfl
  have e14 : hu.sy.G 14#5 = BitVec.ofNat 64 w.bytes.toNat := width_word w
  have s1 : Same memRegs G hu.sy.G := by same
  refine OGo.trans (hu.bl c2).lift fun u1 hu1 => ?_
  have s2 : Same memRegs G hu1.sy.G := s1.up (by decide) _
  have H1 : Held ver env sp fb lr HL m R E u1 := Hd.congr g0 hu1.mem
  have L1 : Loop env sp fb dep pc md rf cu hu1.sy.G := L.same s2 (by decide)
  have x0 : r (.GPR xCtx) u1 = env.ctx := (hu1.gpr _).trans L1.ctx
  have xs : r (.GPR 31#5) u1 = sp - 16#64 := (hu1.gpr _).trans L1.sp
  obtain ⟨kh, u2, r2, out⟩ := storeHelperAt H hs base (T P.ts) fb.toNat u1 g hu1.at'.2 hu1.err (align_of hu1 (by show Aligned (hu1.sy.G 31#5) 4; rw [L1.sp]; exact g0.align16))
    (Hp.store u1 hu1.at'.1) g0.wf H1.host.mapped H1.host.ready H1.host.tables x0 (congrArg BitVec.toNat ((hu1.gpr _).trans L1.fb))
    (by rw [xs, l4]; omega) (by rw [xs, l4]; omega) (by omega) v w ((hu1.gpr _).trans e13) ((hu1.gpr _).trans e14)
  have ret := out.ret
  have a2 : AtWord base img (k + 4) u2 := atWord_next hu1.at' ret.program (ret.pc.trans ((hu1.gpr _).trans rfl))
  have hu2 := On.start ret.err a2
  have s3 : Same memRegs G (here u2).G := fun rn hn => by
    refine ((ret.gpr rn ?_ ?_ ?_ ?_).trans (hu1.gpr rn)).trans (s2 rn hn) <;> (rintro rfl; exact hn (by decide))
  obtain ⟨HL', e, H2, ans⟩ := H1.stored g0 x0 xs out
  refine OGo.trans ⟨kh, u2, r2, rfl⟩ fun u' eu => ?_
  subst eu
  cases ans with
  | none zero addr guest =>
    refine (hu2.zero c3 zero).lift.mono fun u3 hu3 => ⟨HL', e, ?_⟩
    rw [guest cfg x hg]
    exact Cold.of_on g0 (hu3.weak (z' := ⟨(here u2).G, noF, u3.mem⟩) (fun _ => rfl) hu3.mem.symm (fun _ _ h => h))
      (L.same s3 (by decide)) ((s3 _ (by decide)).trans h1) (H2.congr g0 hu3.mem)
  | hit ne to =>
    refine OGo.trans (hu2.nonzero c3 ne).lift fun u3 hu3 => ?_
    have H3 := H2.congr g0 hu3.mem
    have st := store_str w (rt := 11#5) (rn := 13#5) 0#12 (by decide) (wordAddr base (k + 5)) u3 hu3.err hu3.at'.2 (c4 u3 hu3.at'.1)
    rw [scaledOff_zero, BitVec.add_zero, show storeReg 11#5 u3 = x.toBitVec from (hu3.gpr _).trans ((s3 _ (by decide)).trans h11)] at st
    obtain ⟨m', em, S⟩ := mapped_store (t := stepi_arm64_ext u3) H3.host.mapped g0.wf (h := r (.GPR 13#5) u3) (by rw [hu3.gpr]; exact to) x hg
      (by rw [st, ArmState.mem_w_eq_mem])
    have hu4 : On base img (k + 6) ⟨(here u2).G, noF, (stepi_arm64_ext u3).mem⟩ (stepi_arm64_ext u3) := by
      refine ⟨?_, atWord_next hu3.at' ?_ ?_, fun rn => ?_, fun _ _ h => (by cases h), rfl⟩
      · rw [st, r_of_w_different (by decide), r_of_write_mem_bytes]; exact hu3.err
      · rw [st]; simp only [w_program, write_mem_bytes_program]
      · rw [st, r_of_w_same]; exact wordAddr_succ _ _
      · rw [st, r_of_w_different (by simp), r_of_write_mem_bytes]; exact hu3.gpr rn
    have H4 := H3.wrote g0 S
    refine OGo.trans (Go.one (Q := fun t => t = stepi_arm64_ext u3) rfl).lift fun u' eu => ?_
    subst eu
    refine (hu4.b c5).lift.mono fun u5 hu5 => ⟨HL', e, ?_⟩
    rw [em]
    exact ⟨S.layout, hu5.sy.G, hu5.weak (fun _ => rfl) hu5.mem.symm (fun _ _ h => h), s3, H4.congr g0 hu5.mem⟩

#trjitt_verify_axioms load_step
#trjitt_verify_axioms store_step

end

end Trjitt.Backend.Arm64Cold
