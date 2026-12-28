-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64KeyLoad
import Trjitt.Backend.Arm64ColdMem
import Trjitt.Backend.X64PubkeySlowGuest

/-!
# The loop of a comparison of two keys on a cold path

`key_loop`: the host makes the eight loads in the order of the slots they stand for. It is behind the loop with the outcome in `x17`, or at the code for the first load that faulted.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.BitVecBridges
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64OpSimWinMacro (pkIdx pkAddr)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1)

set_option maxHeartbeats 400000
set_option autoImplicit false

/-- The registers the comparison writes on a hit, and on a faulting load. -/
abbrev keyRegs : List (BitVec 5) := [13#5, 14#5, 15#5, 16#5, 17#5]
abbrev keyMissRegs : List (BitVec 5) := [13#5, 14#5, 15#5, 16#5, 17#5, 18#5]

/-- What the comparison finds: the guest's memory, the region tables at `F`, and the bases of the keys in `a` and `b`. -/
structure KeyHost (ver : Version) (env : HostEnv) (HL : HostLayout) (m : GuestMem) (F : Nat) (a b : BitVec 5) (A B : UInt64) (s : ArmState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  err    : r .ERR s = .None
  align  : CheckSPAlignment s
  host   : HostMem ver env HL m F s
  ctx    : r (.GPR xCtx) s = env.ctx
  fp     : (r (.GPR 29#5) s).toNat = F
  lo     : env.stack.base.toNat + 176 ≤ (r (.GPR 31#5) s).toNat
  below  : (r (.GPR 31#5) s).toNat ≤ F
  hi     : F + 160 ≤ env.stack.base.toNat + env.stack.len
  first  : r (.GPR a) s = A.toBitVec
  second : r (.GPR b) s = B.toBitVec

variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {HL : HostLayout} {m : GuestMem} {F : Nat}
  {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n i : Nat} {s t : ArmState} {a b : BitVec 5} {A B offA offB : UInt64}

theorem KeyHost.next (h : KeyHost ver env HL m F a b A B s) (hwf : EnvWf env) (ha : a ∉ keyRegs) (hb : b ∉ keyRegs) (S : Spare keyRegs s t) : KeyHost ver env HL m F a b A B t := by
  have sp := S.gpr 31#5 (by decide)
  have hlo := h.lo; have hbel := h.below; have hhi := h.hi
  have hcc := hwf.ctx_canon; have hcs := hwf.ctx_stack
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcc hcs
  exact ⟨S.err, CheckSPAlignment_of_r_sp_eq sp h.align,
    ⟨mapped_below64 h.host.mapped hwf ⟨by omega, by omega⟩ (h.ctx ▸ S.mem),
     h.host.tables.congr (fun x h1 h2 => S.mem x (by unfold Below64; omega) (by unfold Hint; rw [h.ctx]; omega)),
     h.host.ready.congr hwf (fun x hx => S.mem x (by have := hwf.ready_apart hx; unfold Below64; omega) (by have := hwf.ready_apart hx; unfold Hint; rw [h.ctx]; omega))⟩,
    (S.gpr _ (by decide)).trans h.ctx, (congrArg BitVec.toNat (S.gpr 29#5 (by decide))).trans h.fp,
    by rw [sp]; exact h.lo, by rw [sp]; exact h.below, h.hi,
    (S.gpr _ ha).trans h.first, (S.gpr _ hb).trans h.second⟩

theorem KeyHost.nextOracle {HL' : HostLayout} (h : KeyHost ver env HL m F a b A B s) (ha : a ∉ keyMissRegs) (hb : b ∉ keyMissRegs)
    (S : MissSpare env F keyMissRegs s t) (hm' : HostMem ver env HL' m F t) : KeyHost ver env HL' m F a b A B t := by
  have sp := S.gpr 31#5 (by decide)
  exact ⟨S.err, CheckSPAlignment_of_r_sp_eq sp h.align, hm',
    (S.gpr _ (by decide)).trans h.ctx, (congrArg BitVec.toNat (S.gpr 29#5 (by decide))).trans h.fp,
    by rw [sp]; exact h.lo, by rw [sp]; exact h.below, h.hi,
    (S.gpr _ ha).trans h.first, (S.gpr _ hb).trans h.second⟩

theorem On.spare {l : List (BitVec 5)} {j : Nat} {z : Sy} (h : On base img j z t) (hs : Same l (here s).G z.G) (hm : z.M = s.mem) : Spare l s t :=
  ⟨h.err, fun rn hn => (h.gpr rn).trans (hs rn hn), fun _ _ _ => by rw [h.mem, hm]⟩

/-- `x17` after `k` words of which `c` differed. -/
abbrev tally (k c : Nat) : BitVec 64 := BitVec.ofNat 64 (8 * k + 64 * c)

theorem tally_index : ∀ k c : Nat, k ≤ 4 → c ≤ 4 → (evalUbfx64 (UInt64.ofBitVec (tally k c)) 3 3).toBitVec = BitVec.ofNat 64 k := by
  have : ∀ k : Fin 5, ∀ c : Fin 5, (evalUbfx64 (UInt64.ofBitVec (tally k.val c.val)) 3 3).toBitVec = BitVec.ofNat 64 k.val := by decide
  exact fun k c hk hc => this ⟨k, by omega⟩ ⟨c, by omega⟩

/-- Word `j` of the keys, in the order of the loads. -/
abbrev keyWord (m : GuestMem) (A B : UInt64) (j : Nat) : Option UInt64 := m.load .b8 (pkAddr A B j)

/-- The word behind the loop is `i + w` for a loop at `i`, and the code for a fault stands seven words behind that: for a load of the second key, and one word on for the first. -/
inductive RoundEnds (ver : Version) (env : HostEnv) (HL : HostLayout) (F : Nat) (m : GuestMem) (A B : UInt64) (base : BitVec 64) (img : ByteArray) (i w k c : Nat) (s t : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop
  | next (x y : UInt64) (h1 : keyWord m A B (2 * k) = some x) (h2 : keyWord m A B (2 * k + 1) = some y)
      (sp : MissSpare env F keyMissRegs s t) (host : ∃ HL' : HostLayout, HL'.flatPtr = HL.flatPtr ∧ HostMem ver env HL' m F t policy)
      (h17 : r (.GPR 17#5) t = tally (k + 1) (c + if x = y then 0 else 1)) (at' : AtWord base img (if k + 1 = 4 then i + w else i) t)
  | first (h1 : keyWord m A B (2 * k) = none) (sp : MissSpare env F keyMissRegs s t) (h16 : r (.GPR 16#5) t = 0#64) (h17 : r (.GPR 17#5) t = tally k c) (at' : AtWord base img (i + w + 8) t)
  | second (x : UInt64) (h1 : keyWord m A B (2 * k) = some x) (h2 : keyWord m A B (2 * k + 1) = none) (sp : MissSpare env F keyMissRegs s t) (h17 : r (.GPR 17#5) t = tally k c)
      (at' : AtWord base img (i + w + 7) t)

theorem addr_first (k : Nat) : pkAddr (A + offA) (B + offB) (2 * k) = A + offA + UInt64.ofNat (8 * k) := by
  unfold pkAddr; rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega]
theorem addr_second (k : Nat) : pkAddr (A + offA) (B + offB) (2 * k + 1) = B + offB + UInt64.ofNat (8 * k) := by
  unfold pkAddr; rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]

theorem mov_small (u : UInt64) : measureMovImm64Words u ≤ 4 := Arm64Relocation.mov_le u

/-- **One round.** -/
theorem key_round (H : HostCallContract ver env sys) (g : HostSide) {load : UInt32}
    (C : LAt base img T n i (keyRoundL a b offA offB load)) (ha : a ∉ keyMissRegs ∧ a ≠ 31#5) (hb : b ∉ keyMissRegs ∧ b ≠ 31#5) (hwf : EnvWf env)
    (help : ∀ s : ArmState, CodeBuf.LoadedArm64 s base img → HelperAt false base (T load) s (lazyLoadHelperWords ver))
    (h : KeyHost ver env HL m F a b A B s) (at' : AtWord base img i s) {k c : Nat} (hk : k < 4) (hc : c ≤ k)
    (h17 : r (.GPR 17#5) s = tally k c) :
    OGo H g s (RoundEnds ver env HL F m (A + offA) (B + offB) base img i (measureKeyRoundWords offA offB) k c s) := by
  obtain ⟨c0, C⟩ := lat_append.mp C
  obtain ⟨cA, C⟩ := lat_append.mp C
  obtain ⟨cB, C⟩ := lat_append.mp C
  obtain ⟨c1, c2, -⟩ := lat_append.mp C
  rw [len_keyLoad] at c1 c2 cB
  rw [len_keyLoad] at c1 c2
  simp only [ws_len, List.length_cons, List.length_nil, Nat.zero_add] at cA cB c1 c2
  have mA := mov_small offA
  have mB := mov_small offB
  have eA : measureKeyLoadWords offA = measureMovImm64Words offA + 9 := rfl
  have eB : measureKeyLoadWords offB = measureMovImm64Words offB + 9 := rfl
  have eW : measureKeyRoundWords offA offB = 1 + measureKeyLoadWords offA + measureKeyLoadWords offB + 7 := rfl
  have haK : a ∉ keyRegs := fun hm => ha.1 (by revert hm; simp [keyRegs, keyMissRegs]; grind)
  have hbK : b ∉ keyRegs := fun hm => hb.1 (by revert hm; simp [keyRegs, keyMissRegs]; grind)
  have na : a ≠ 13#5 ∧ a ≠ 15#5 := ⟨fun e => ha.1 (by rw [e]; decide), fun e => ha.1 (by rw [e]; decide)⟩
  have nb : b ≠ 13#5 ∧ b ≠ 15#5 := ⟨fun e => hb.1 (by rw [e]; decide), fun e => hb.1 (by rw [e]; decide)⟩
  have hlo0 : env.stack.base.toNat ≤ (r (.GPR 31#5) s).toNat := by have := h.lo; omega
  refine OGo.trans ((On.start h.err at').run _ c0 ⟨trivial, trivial⟩).lift fun u hu => ?_
  have S0 : Spare [16#5] s u := hu.spare (by same) rfl
  have S0' := S0.mono (l' := keyRegs) (by decide)
  have H0 := h.next hwf haK hbK S0'
  have e16 : r (.GPR 16#5) u = 0#64 := (hu.gpr _).trans (by show BitVec.partInstall _ _ _ _ = _; decide)
  have e17 : r (.GPR 17#5) u = tally k c := (S0.gpr _ (by decide)).trans h17
  have lA := key_load_oracle H g cA (rd := 16#5) (by decide) ⟨ha.2, na⟩ (by omega) hu.at' H0.err H0.align help H0.host hwf H0.ctx H0.fp H0.lo H0.below H0.hi (k := k) (by rw [e17]; exact tally_index k c (by omega) (by omega)) H0.first
  rw [← addr_first (B := B) (offB := offB)] at lA
  cases h1 : keyWord m (A + offA) (B + offB) (2 * k) with
  | none =>
    rw [show m.load .b8 _ = none from h1] at lA
    refine lA.mono fun t ⟨_, _, _, p, S⟩ => .first h1 ((S0'.mono (l' := keyMissRegs) (by decide)).transMiss hwf h.ctx hlo0 (S.mono (by decide)) (by decide))
      ((S.gpr _ (by decide)).trans e16) ((S.gpr _ (by decide)).trans e17) ?_
    rwa [show i + 1 + measureKeyLoadWords offA - 2 + (measureKeyLoadWords offB + 17) = i + measureKeyRoundWords offA offB + 8 by omega] at p
  | some x =>
  rw [show m.load .b8 _ = some x from h1] at lA
  refine OGo.trans lA fun v ⟨HL1, flat1, host1, p, S, ex⟩ => ?_
  have S1 : MissSpare env F keyMissRegs s v :=
    (S0'.mono (l' := keyMissRegs) (by decide)).transMiss hwf h.ctx hlo0 (S.mono (by decide)) (by decide)
  have H1 := h.nextOracle ha.1 hb.1 S1 host1
  have f17 : r (.GPR 17#5) v = tally k c := (S.gpr _ (by decide)).trans e17
  have lB := key_load_oracle H g cB (rd := 13#5) (by decide) ⟨hb.2, nb⟩ (by decide) p H1.err H1.align help H1.host hwf H1.ctx H1.fp H1.lo H1.below H1.hi (k := k) (by rw [f17]; exact tally_index k c (by omega) (by omega)) H1.second
  rw [← addr_second (A := A) (offA := offA)] at lB
  cases h2 : keyWord m (A + offA) (B + offB) (2 * k + 1) with
  | none =>
    rw [show m.load .b8 _ = none from h2] at lB
    refine lB.mono fun t ⟨_, _, _, p, S'⟩ => .second x h1 h2 (S1.trans (S'.mono (by decide)) (by decide))
      ((S'.gpr _ (by decide)).trans f17) ?_
    rwa [show i + 1 + measureKeyLoadWords offA + measureKeyLoadWords offB - 2 + 16 = i + measureKeyRoundWords offA offB + 7 by omega] at p
  | some y =>
  rw [show m.load .b8 _ = some y from h2] at lB
  refine OGo.trans lB fun w ⟨HL2, flat2, host2, p, S', ey⟩ => ?_
  have S2 : MissSpare env F keyMissRegs s w := S1.trans (S'.mono (by decide)) (by decide)
  have g17 : r (.GPR 17#5) w = tally k c := (S'.gpr _ (by decide)).trans f17
  have g16 : r (.GPR 16#5) w = x.toBitVec := (S'.gpr _ (by decide)).trans ex
  -- the comparison
  refine OGo.trans ((On.start S'.err p).run _ c1 ⟨trivial, trivial, rfl, trivial, trivial, trivial, trivial⟩).lift fun z hz => ?_
  have q17 : hz.sy.G 17#5 = tally (k + 1) (c + if x = y then 0 else 1) := by
    show (if (some (evalJcc64 .ne (.ofBitVec (r (.GPR 16#5) w)) (.ofBitVec (r (.GPR 13#5) w)))) = some true then r (.GPR 17#5) w + zeroExtend 64 64#12 else r (.GPR 17#5) w) + zeroExtend 64 8#12 = _
    rw [jcc_ne, g16, ey, g17]
    have key : ∀ k : Fin 4, ∀ c : Fin 4, tally k.val c.val + zeroExtend 64 64#12 + zeroExtend 64 8#12 = tally (k.val + 1) (c.val + 1) ∧ tally k.val c.val + zeroExtend 64 8#12 = tally (k.val + 1) (c.val + 0) := by decide
    obtain ⟨k1, k2⟩ := key ⟨k, hk⟩ ⟨c, by omega⟩
    by_cases e : x = y
    · rw [e, decide_eq_true rfl, ite_eq_right (by decide), ite_eq_left rfl]; exact k2
    · rw [decide_eq_false (fun h => e (UInt64.toBitVec_inj.mp h)), ite_eq_left (by decide), ite_eq_right e]; exact k1
  have cl : (c + if x = y then 0 else 1) ≤ 4 := by split <;> omega
  have q15 : hz.sy.F Cond.ne = some (!decide (k + 1 = 4)) := by
    show some (evalJcc64 .ne (.ofBitVec (evalUbfx64 (UInt64.ofBitVec (hz.sy.G 17#5)) 3 3).toBitVec) (.ofBitVec (zeroExtend 64 4#12))) = _
    rw [jcc_ne, q17, tally_index _ _ (by omega) cl]
    have key : ∀ k : Fin 4, decide (BitVec.ofNat 64 (k.val + 1) = zeroExtend 64 4#12) = decide (k.val + 1 = 4) := by decide
    exact congrArg (fun b => some (!b)) (key ⟨k, hk⟩)
  have B := bcond_fix (k := i) c2 (by omega) (by omega) (by omega)
  refine (hz.bcond B q15).lift.mono fun t ht => ?_
  have spTail : MissSpare env F keyMissRegs w t :=
    ⟨ht.err, fun rn hn => (ht.gpr rn).trans ((by same : Same keyMissRegs (here w).G hz.sy.G) rn hn),
     fun a _ _ _ => by rw [ht.mem]; rfl⟩
  refine .next x y h1 h2 (S2.trans spTail (by decide)) ⟨HL2, flat2.trans flat1, host2.congr hwf ht.mem⟩ ((ht.gpr _).trans q17) ?_
  have p := ht.at'
  by_cases e : k + 1 = 4
  · rw [decide_eq_true e] at p
    rw [ite_eq_left e]
    rwa [show i + measureKeyRoundWords offA offB = i + 1 + measureKeyLoadWords offA + measureKeyLoadWords offB + 6 + 1 by omega]
  · rw [decide_eq_false e] at p
    rw [ite_eq_right e]; exact p

/-- **Where the loop ends**: behind it, or in front of the code for the first load that faulted. -/
inductive LoopEnds (ver : Version) (env : HostEnv) (HL : HostLayout) (F : Nat) (m : GuestMem) (A B : UInt64) (base : BitVec 64) (img : ByteArray) (i w : Nat) (s t : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop
  | all (c : Nat) (ok : ∀ j, j < 8 → keyWord m A B j ≠ none) (hc : c ≤ 4) (same : c = 0 ↔ ∀ k, k < 4 → keyWord m A B (2 * k) = keyWord m A B (2 * k + 1))
      (sp : MissSpare env F keyMissRegs s t) (host : ∃ HL' : HostLayout, HL'.flatPtr = HL.flatPtr ∧ HostMem ver env HL' m F t policy)
      (h17 : r (.GPR 17#5) t = tally 4 c) (at' : AtWord base img (i + w) t)
  | miss (j c : Nat) (hj : j < 8) (ok : ∀ q, q < j → keyWord m A B q ≠ none) (bad : keyWord m A B j = none) (hc : c ≤ 4) (sp : MissSpare env F keyMissRegs s t)
      (h17 : r (.GPR 17#5) t = tally (j / 2) c) (h16 : j % 2 = 0 → r (.GPR 16#5) t = 0#64) (at' : AtWord base img (if j % 2 = 0 then i + w + 8 else i + w + 7) t)

/-- **The loop.** -/
theorem key_loop (H : HostCallContract ver env sys) (g : HostSide) {load : UInt32}
    (C : LAt base img T n i (keyRoundL a b offA offB load)) (ha : a ∉ keyMissRegs ∧ a ≠ 31#5) (hb : b ∉ keyMissRegs ∧ b ≠ 31#5) (hwf : EnvWf env)
    (help : ∀ s : ArmState, CodeBuf.LoadedArm64 s base img → HelperAt false base (T load) s (lazyLoadHelperWords ver)) : ∀ (r' k c : Nat) {HL : HostLayout} {s : ArmState}, k + (r' + 1) = 4 → c ≤ k →
      (∀ j, j < 2 * k → keyWord m (A + offA) (B + offB) j ≠ none) → (c = 0 ↔ ∀ q, q < k → keyWord m (A + offA) (B + offB) (2 * q) = keyWord m (A + offA) (B + offB) (2 * q + 1)) →
      KeyHost ver env HL m F a b A B s → AtWord base img i s → r (.GPR 17#5) s = tally k c →
      OGo H g s (LoopEnds ver env HL F m (A + offA) (B + offB) base img i (measureKeyRoundWords offA offB) s) := by
  intro r'
  induction r' with
  | zero => ?_
  | succ r' ih => ?_
  all_goals
    intro k c HL s hk hc ok same h at' h17
    refine OGo.trans (key_round H g C ha hb hwf help h at' (by omega) hc h17) fun t ht => ?_
    cases ht with
    | first h1 sp h16 h17 at' =>
      exact (Go.refl (.miss (2 * k) c (by omega) ok h1 (by omega) sp (by rw [show 2 * k / 2 = k by omega]; exact h17) (fun _ => h16) (by rw [ite_eq_left (by omega)]; exact at'))).lift
    | second x h1 h2 sp h17 at' =>
      refine (Go.refl (.miss (2 * k + 1) c (by omega) (fun q hq => ?_) h2 (by omega) sp (by rw [show (2 * k + 1) / 2 = k by omega]; exact h17) (fun h => by omega) (by rw [ite_eq_right (by omega)]; exact at'))).lift
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
      · exact ok q hq
      · rw [h1]; simp
    | next x y h1 h2 sp host1 h17 at' => ?_
    have ok' : ∀ j, j < 2 * (k + 1) → keyWord m (A + offA) (B + offB) j ≠ none := fun j hj => by
      rcases (by omega : j < 2 * k ∨ j = 2 * k ∨ j = 2 * k + 1) with h | rfl | rfl
      · exact ok j h
      · rw [h1]; simp
      · rw [h2]; simp
    have same' : (c + if x = y then 0 else 1) = 0 ↔ ∀ q, q < k + 1 → keyWord m (A + offA) (B + offB) (2 * q) = keyWord m (A + offA) (B + offB) (2 * q + 1) := by
      constructor
      · intro h q hq
        by_cases e : x = y
        · rw [ite_eq_left e] at h
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
          · exact same.mp h q hq
          · rw [h1, h2, e]
        · rw [ite_eq_right e] at h; omega
      · intro h
        have e : x = y := by have := h k (by omega); rw [h1, h2] at this; exact Option.some.inj this
        rw [ite_eq_left e, same.mpr fun q hq => h q (by omega)]
    have hc' : (c + if x = y then 0 else 1) ≤ k + 1 := by split <;> omega
  · obtain rfl : k = 3 := by omega
    exact (Go.refl (.all _ (fun j hj => ok' j (by omega)) hc' same' sp host1 h17 (by rw [ite_eq_left rfl] at at'; exact at'))).lift
  · rw [ite_eq_right (by omega)] at at'
    obtain ⟨HL1, flat1, host1'⟩ := host1
    refine (ih (k + 1) _ (by omega) hc' ok' same' (h.nextOracle ha.1 hb.1 sp host1') at' h17).mono fun u hu => ?_
    cases hu with
    | all c ok hc same sp' host2 h17 at' =>
      obtain ⟨HL2, flat2, host2'⟩ := host2
      exact .all c ok hc same (sp.trans sp' (by decide)) ⟨HL2, flat2.trans flat1, host2'⟩ h17 at'
    | miss j c hj ok bad hc sp' h17 h16 at' =>
      exact .miss j c hj ok bad hc (sp.trans sp' (by decide)) h17 h16 at'

#trjitt_verify_axioms key_round
#trjitt_verify_axioms key_loop

end Trjitt.Backend.Arm64Cold
