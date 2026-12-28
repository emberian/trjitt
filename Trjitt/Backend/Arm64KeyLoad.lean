-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64KeyCode
import Trjitt.Backend.Arm64LoadLazy
import Trjitt.Backend.Arm64ColdMem

/-!
# One load of a comparison of two keys on a cold path

`key_load`: the code of `keyLoadL` calls the lookup helper for word `k` of a key. On a hit it completes
in pure ISA with the word in its register (`Spare`); on a miss it runs on `oracleMachine H` (consulting
the host once if the candidate entry carries `TRJITT_EXT_REGION_LAZY_READ`) and lands `miss` words behind
its branch (`MissSpare`).
-/

namespace Trjitt.Backend.Arm64Cold

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.BitVecBridges
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1)

set_option maxHeartbeats 400000
set_option autoImplicit false

variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {HL : HostLayout} {m : GuestMem} {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n i : Nat} {s : ArmState}

/-- A branch over `d` words is one patched to go there. -/
theorem cbz_fix {j d : Nat} {rt : BitVec 5} (h : WordIs base img j (encodeCbz64 rt (BitVec.ofNat 19 d))) (hd : d < 2 ^ 18) : FixIs base img j (encodeCbz64 rt 0#19) fixupCbz64 (j + d) := by
  refine ⟨fun s hl => ?_, ?_, ?_⟩
  · rw [patchArm64Word_Cbz64_eq, show ((j + d : Nat) : Int) - (j : Int) = (d : Int) by omega, BitVec.ofInt_natCast]; exact h s hl
  all_goals rw [show bitsOf fixupCbz64 = 18 by decide]; omega

/-- The same for a conditional branch, in either direction. -/
theorem bcond_fix {j k : Nat} {c : BitVec 4} {d : Int} (h : WordIs base img j (encodeBcond c (BitVec.ofInt 19 d))) (hd : (k : Int) - j = d) (h1 : -(2 ^ 18 : Int) ≤ d) (h2 : d < 2 ^ 18) :
    FixIs base img j (encodeBcond c 0#19) fixupBcond19 k := by
  refine ⟨fun s hl => ?_, ?_, ?_⟩
  · rw [patchArm64Word_Bcond_eq, hd]; exact h s hl
  all_goals rw [show bitsOf fixupBcond19 = 18 by decide]; omega

/-- What a hit load leaves alone: every register but those of `l`, and memory outside `Below64 sp` and `Hint`. -/
structure Spare (l : List (BitVec 5)) (s t : ArmState) : Prop where
  err : r .ERR t = .None
  gpr : ∀ rn, rn ∉ l → r (.GPR rn) t = r (.GPR rn) s
  mem : ∀ a, ¬ Below64 (r (.GPR 31#5) s) a → ¬ Hint (r (.GPR xCtx) s) a → t.mem a = s.mem a

theorem Spare.trans {l : List (BitVec 5)} {s t u : ArmState} (h : Spare l s t) (h' : Spare l t u) (h1 : 31#5 ∉ l) (h2 : xCtx ∉ l) : Spare l s u :=
  ⟨h'.err, fun rn hn => (h'.gpr rn hn).trans (h.gpr rn hn), fun a ha hh => (h'.mem a (by rw [h.gpr _ h1]; exact ha) (by rw [h.gpr _ h2]; exact hh)).trans (h.mem a ha hh)⟩

theorem Spare.mono {l l' : List (BitVec 5)} {s t : ArmState} (h : Spare l s t) (hl : ∀ x ∈ l, x ∈ l') : Spare l' s t := ⟨h.err, fun rn hn => h.gpr rn fun hm => hn (hl rn hm), h.mem⟩

/-- What a faulting load leaves alone (an optional `FAULT_LOAD_AV` callback may clobber `x18` and refresh `[F, F + 160)`). -/
structure MissSpare (env : HostEnv) (F : Nat) (l : List (BitVec 5)) (s t : ArmState) : Prop where
  err   : r .ERR t = .None
  gpr   : ∀ rn, rn ∉ l → r (.GPR rn) t = r (.GPR rn) s
  above : ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat ≤ x.toNat →
            x.toNat < env.stack.base.toNat + env.stack.len →
            (x.toNat < F ∨ F + 160 ≤ x.toNat) → t.mem x = s.mem x

theorem MissSpare.mono {F : Nat} {l l' : List (BitVec 5)} {s t : ArmState}
    (h : MissSpare env F l s t) (hl : ∀ x ∈ l, x ∈ l') : MissSpare env F l' s t :=
  ⟨h.err, fun rn hn => h.gpr rn fun hm => hn (hl rn hm), h.above⟩

theorem MissSpare.trans {F : Nat} {l : List (BitVec 5)} {s t u : ArmState}
    (h : MissSpare env F l s t) (h' : MissSpare env F l t u) (h1 : 31#5 ∉ l) : MissSpare env F l s u :=
  ⟨h'.err, fun rn hn => (h'.gpr rn hn).trans (h.gpr rn hn),
   fun x ha hb hc => (h'.above x (by rw [h.gpr _ h1]; exact ha) hb hc).trans (h.above x ha hb hc)⟩

theorem Spare.toMiss {F : Nat} {l : List (BitVec 5)} {s t : ArmState}
    (hwf : EnvWf env) (hx : r (.GPR xCtx) s = env.ctx)
    (hlo : env.stack.base.toNat ≤ (r (.GPR 31#5) s).toNat)
    (h : Spare l s t) : MissSpare env F l s t := by
  have hcs := hwf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs; dsimp only at hcs
  refine ⟨h.err, h.gpr, fun x ha hb _ => h.mem x (by unfold Below64; omega) ?_⟩
  unfold Hint; rw [hx]; omega

theorem Spare.transMiss {F : Nat} {l : List (BitVec 5)} {s t u : ArmState}
    (hwf : EnvWf env) (hx : r (.GPR xCtx) s = env.ctx)
    (hlo : env.stack.base.toNat ≤ (r (.GPR 31#5) s).toNat)
    (h : Spare l s t) (h' : MissSpare env F l t u) (h1 : 31#5 ∉ l) : MissSpare env F l s u := by
  have hcs := hwf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs; dsimp only at hcs
  refine ⟨h'.err, fun rn hn => (h'.gpr rn hn).trans (h.gpr rn hn), fun x ha hb hc => ?_⟩
  refine (h'.above x (by rw [h.gpr _ h1]; exact ha) hb hc).trans (h.mem x (by unfold Below64; omega) ?_)
  unfold Hint; rw [hx]; omega

theorem key_load {F : Nat} (H : HostCallContract ver env sys) (g : HostSide)
    {rd b : BitVec 5} {off v : UInt64} {load : UInt32} {miss k : Nat} (C : LAt base img T n i (keyLoadL rd b off load miss)) (hrd : rd ≠ 31#5)
    (hb : b ≠ 31#5 ∧ b ≠ 13#5 ∧ b ≠ 15#5) (hmiss : miss < 2 ^ 18) (at' : AtWord base img i s) (err : r .ERR s = .None) (align : CheckSPAlignment s)
    (help : ∀ s : ArmState, CodeBuf.LoadedArm64 s base img → HelperAt false base (T load) s (lazyLoadHelperWords ver))
    (hm : HostMem ver env HL m F s) (hwf : EnvWf env) (hx : r (.GPR xCtx) s = env.ctx)
    (hF : (r (.GPR 29#5) s).toNat = F)
    (hlo : env.stack.base.toNat + 176 ≤ (r (.GPR 31#5) s).toNat)
    (hSF : (r (.GPR 31#5) s).toNat ≤ F)
    (hhi : F + 160 ≤ env.stack.base.toNat + env.stack.len)
    (hk : (evalUbfx64 (UInt64.ofBitVec (r (.GPR 17#5) s)) 3 3).toBitVec = BitVec.ofNat 64 k) (hv : r (.GPR b) s = v.toBitVec) :
    match m.load .b8 (v + off + UInt64.ofNat (8 * k)) with
    | some x => Go s fun t => AtWord base img (i + measureKeyLoadWords off) t ∧ Spare [13#5, 14#5, 15#5, rd] s t ∧ r (.GPR rd) t = x.toBitVec
    | none => OGo H g s fun t => AtWord base img (i + measureKeyLoadWords off - 2 + miss) t ∧ MissSpare env F [13#5, 14#5, 15#5, 18#5] s t := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, -⟩ := C
  -- the address
  have go := Go.trans ((On.start err at').mov (by decide) c1) fun u hu =>
    hu.run (T := T) (n := n) [ubfx 15#5 17#5 3 3, addLsl 13#5 13#5 15#5 3#6, addR 13#5 13#5 b ⟨by decide, by decide, hb.1⟩] ⟨c2, c3, c4, trivial⟩ ⟨trivial, trivial, trivial, trivial⟩
  obtain ⟨k0, u, r0, hu⟩ := go
  have s1 : Same [13#5, 15#5] (here s).G hu.sy.G := by same
  have keep : ∀ rn, rn ≠ 13#5 → rn ≠ 15#5 → r (.GPR rn) u = r (.GPR rn) s := fun rn h1 h2 => (hu.gpr rn).trans (s1 rn (by simp [h1, h2]))
  have e13 : r (.GPR xTmp1) u = (v + off + UInt64.ofNat (8 * k)).toBitVec := by
    refine (hu.gpr _).trans ?_
    have sb : ∀ x y, up (up (up (here s).G 13#5 off.toBitVec) 15#5 x) 13#5 y b = v.toBitVec := fun x y => by rw [up_ne _ _ hb.2.1, up_ne _ _ hb.2.2, up_ne _ _ hb.2.1]; exact hv
    show off.toBitVec + (evalUbfx64 (UInt64.ofBitVec (r (.GPR 17#5) s)) 3 3).toBitVec <<< (3#6 : BitVec 6).toNat + up (up (up (here s).G 13#5 off.toBitVec) 15#5 _) 13#5 _ b = _
    rw [sb, hk]
    apply BitVec.eq_of_toNat_eq
    simp only [UInt64.toBitVec_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, UInt64.toNat_toBitVec, UInt64.toNat_ofNat', BitVec.toNat_ofNat, Nat.shiftLeft_eq, show 2 ^ (3 % 2 ^ 6) = 8 from rfl]
    omega
  have mem : u.mem = s.mem := hu.mem
  have hl := hu.at'.1
  have Fix := cbz_fix c9 hmiss
  have hmu : HostMem ver env HL m F u := hm.congr hwf mem
  cases hld : m.load .b8 (v + off + UInt64.ofNat (8 * k)) with
  | some x =>
    obtain ⟨k1, t, r1, p, K, e⟩ := slowLoadLazy_hit (s := u) (L := HL) (m := m) base _ (T load) _ .b8 rd hrd
      hu.at'.2 hu.err (CheckSPAlignment_of_r_sp_eq (keep _ (by decide) (by decide)) align)
      (c5 u hl) (c6 u hl) (c7.word u hl) (c8 u hl) (Fix.word u hl) (c10 u hl) ⟨c7.lo, c7.hi⟩ ⟨Fix.lo, Fix.hi⟩
      (help u hl) hmu.mapped hwf ((keep _ (by decide) (by decide)).trans hx)
      (by rw [keep _ (by decide) (by decide)]; exact ⟨by omega, by omega⟩) _ x e13 hld
    refine ⟨_, t, r0.trans r1, ⟨loadedArm64_of_program_eq hl K.program, p.trans (by congr 1)⟩, ?_, e⟩
    refine ⟨K.err, fun rn h => ?_, fun a ha hh => (K.mem a (by rw [keep _ (by decide) (by decide)]; exact ha)
      (by rw [keep _ (by decide) (by decide)]; exact hh)).trans (congrFun mem a)⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, _root_.not_or] at h
    exact (K.gpr rn h.1 h.2.1 h.2.2.1 (fun e => h.2.2.2 (by injection e))).trans (keep rn h.1 h.2.2.1)
  | none =>
    obtain ⟨k1, t, r1, p, K, -, -⟩ := slowLoadLazy_miss (s := u) (L := HL) (m := m) H base _ (T load) _ F .b8 g
      hu.at'.2 hu.err (CheckSPAlignment_of_r_sp_eq (keep _ (by decide) (by decide)) align)
      (c5 u hl) (c6 u hl) (c7.word u hl) (c8 u hl) (Fix.word u hl) ⟨c7.lo, c7.hi⟩ ⟨Fix.lo, Fix.hi⟩
      (help u hl) hwf hmu ((keep _ (by decide) (by decide)).trans hx)
      ((congrArg BitVec.toNat (keep _ (by decide) (by decide))).trans hF)
      (by rw [keep _ (by decide) (by decide)]; exact hlo) (by rw [keep _ (by decide) (by decide)]; exact hSF) hhi _ e13 hld
    refine ⟨_, t, (stepN_oracle H g r0).trans r1, ⟨loadedArm64_of_program_eq hl K.program, p.trans (by congr 1)⟩,
      K.err, fun rn h => ?_, fun x ha hb hc => (K.above x (by rw [keep _ (by decide) (by decide)]; exact ha) hb hc).trans (congrFun mem x)⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, _root_.not_or] at h
    exact (K.gpr rn h.1 h.2.1 h.2.2.1 h.2.2.2).trans (keep rn h.1 h.2.2.1)

/-- A key word may be read under a new layout. The next word must use
the returned host memory. The callback may clobber x18 on either path. -/
theorem key_load_oracle {P : HostLayout → GuestMem → Prop}
    {F : Nat} (H : HostCallContract ver env sys P) (g : HostSide)
    {rd b : BitVec 5} {off v : UInt64} {load : UInt32} {miss k : Nat} (C : LAt base img T n i (keyLoadL rd b off load miss)) (hrd : rd ≠ 31#5)
    (hb : b ≠ 31#5 ∧ b ≠ 13#5 ∧ b ≠ 15#5) (hmiss : miss < 2 ^ 18) (at' : AtWord base img i s) (err : r .ERR s = .None) (align : CheckSPAlignment s)
    (help : ∀ s : ArmState, CodeBuf.LoadedArm64 s base img → HelperAt false base (T load) s (lazyLoadHelperWords ver))
    (hm : HostMem ver env HL m F s P) (hwf : EnvWf env) (hx : r (.GPR xCtx) s = env.ctx)
    (hF : (r (.GPR 29#5) s).toNat = F)
    (hlo : env.stack.base.toNat + 176 ≤ (r (.GPR 31#5) s).toNat)
    (hSF : (r (.GPR 31#5) s).toNat ≤ F)
    (hhi : F + 160 ≤ env.stack.base.toNat + env.stack.len)
    (hk : (evalUbfx64 (UInt64.ofBitVec (r (.GPR 17#5) s)) 3 3).toBitVec = BitVec.ofNat 64 k) (hv : r (.GPR b) s = v.toBitVec) :
    OGo H g s fun t => ∃ HL', HL'.flatPtr = HL.flatPtr ∧ HostMem ver env HL' m F t P ∧
    match m.load .b8 (v + off + UInt64.ofNat (8 * k)) with
    | some x => AtWord base img (i + measureKeyLoadWords off) t ∧ MissSpare env F [13#5, 14#5, 15#5, 18#5, rd] s t ∧ r (.GPR rd) t = x.toBitVec
    | none => AtWord base img (i + measureKeyLoadWords off - 2 + miss) t ∧ MissSpare env F [13#5, 14#5, 15#5, 18#5] s t := by
  haveI := hm.mapped.policy_ok
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, -⟩ := C
  -- the address
  have go := Go.trans ((On.start err at').mov (by decide) c1) fun u hu =>
    hu.run (T := T) (n := n) [ubfx 15#5 17#5 3 3, addLsl 13#5 13#5 15#5 3#6, addR 13#5 13#5 b ⟨by decide, by decide, hb.1⟩] ⟨c2, c3, c4, trivial⟩ ⟨trivial, trivial, trivial, trivial⟩
  obtain ⟨k0, u, r0, hu⟩ := go
  have s1 : Same [13#5, 15#5] (here s).G hu.sy.G := by same
  have keep : ∀ rn, rn ≠ 13#5 → rn ≠ 15#5 → r (.GPR rn) u = r (.GPR rn) s := fun rn h1 h2 => (hu.gpr rn).trans (s1 rn (by simp [h1, h2]))
  have e13 : r (.GPR xTmp1) u = (v + off + UInt64.ofNat (8 * k)).toBitVec := by
    refine (hu.gpr _).trans ?_
    have sb : ∀ x y, up (up (up (here s).G 13#5 off.toBitVec) 15#5 x) 13#5 y b = v.toBitVec := fun x y => by rw [up_ne _ _ hb.2.1, up_ne _ _ hb.2.2, up_ne _ _ hb.2.1]; exact hv
    show off.toBitVec + (evalUbfx64 (UInt64.ofBitVec (r (.GPR 17#5) s)) 3 3).toBitVec <<< (3#6 : BitVec 6).toNat + up (up (up (here s).G 13#5 off.toBitVec) 15#5 _) 13#5 _ b = _
    rw [sb, hk]
    apply BitVec.eq_of_toNat_eq
    simp only [UInt64.toBitVec_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, UInt64.toNat_toBitVec, UInt64.toNat_ofNat', BitVec.toNat_ofNat, Nat.shiftLeft_eq, show 2 ^ (3 % 2 ^ 6) = 8 from rfl]
    omega
  have mem : u.mem = s.mem := hu.mem
  have hl := hu.at'.1
  have Fix := cbz_fix c9 hmiss
  have hmu : HostMem ver env HL m F u P := hm.congr hwf mem
  cases hld : m.load .b8 (v + off + UInt64.ofNat (8 * k)) with
  | some x =>
    obtain ⟨k1, t, r1, p, val, err', prog, regs, above, HL', flat, -, host⟩ :=
      slowLoadLazy_served H base _ (T load) _ F .b8 rd hrd g
        hu.at'.2 hu.err (CheckSPAlignment_of_r_sp_eq (keep _ (by decide) (by decide)) align)
        (c5 u hl) (c6 u hl) (c7.word u hl) (c8 u hl) (Fix.word u hl) (c10 u hl) ⟨c7.lo, c7.hi⟩ ⟨Fix.lo, Fix.hi⟩
        (help u hl) hwf hmu ((keep _ (by decide) (by decide)).trans hx)
        ((congrArg BitVec.toNat (keep _ (by decide) (by decide))).trans hF)
        (by rw [keep _ (by decide) (by decide)]; exact hlo) (by rw [keep _ (by decide) (by decide)]; exact hSF) hhi _ e13 hld
    refine ⟨_, t, (stepN_oracle H g r0).trans r1, HL', flat, host,
      ⟨loadedArm64_of_program_eq hl prog, p.trans (by congr 1)⟩,
      ⟨err', fun rn h => ?_, fun x ha hb hc =>
        (above x (by rw [keep _ (by decide) (by decide)]; exact ha) hb hc).trans (congrFun mem x)⟩, val⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, _root_.not_or] at h
    exact (regs rn h.2.2.2.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1).trans (keep rn h.1 h.2.2.1)
  | none =>
    obtain ⟨k1, t, r1, p, K, -, HL', flat, host⟩ := slowLoadLazy_miss (s := u) (L := HL) (m := m) H base _ (T load) _ F .b8 g
      hu.at'.2 hu.err (CheckSPAlignment_of_r_sp_eq (keep _ (by decide) (by decide)) align)
      (c5 u hl) (c6 u hl) (c7.word u hl) (c8 u hl) (Fix.word u hl) ⟨c7.lo, c7.hi⟩ ⟨Fix.lo, Fix.hi⟩
      (help u hl) hwf hmu ((keep _ (by decide) (by decide)).trans hx)
      ((congrArg BitVec.toNat (keep _ (by decide) (by decide))).trans hF)
      (by rw [keep _ (by decide) (by decide)]; exact hlo) (by rw [keep _ (by decide) (by decide)]; exact hSF) hhi _ e13 hld
    refine ⟨_, t, (stepN_oracle H g r0).trans r1, HL', flat, host, ⟨loadedArm64_of_program_eq hl K.program, p.trans (by congr 1)⟩,
      K.err, fun rn h => ?_, fun x ha hb hc => (K.above x (by rw [keep _ (by decide) (by decide)]; exact ha) hb hc).trans (congrFun mem x)⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, _root_.not_or] at h
    exact (K.gpr rn h.1 h.2.1 h.2.2.1 h.2.2.2).trans (keep rn h.1 h.2.2.1)

#trjitt_verify_axioms key_load_oracle
#trjitt_verify_axioms key_load

end Trjitt.Backend.Arm64Cold
