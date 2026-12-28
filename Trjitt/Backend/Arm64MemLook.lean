-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64MemSym
import Trjitt.Backend.Arm64MemTable

/-!
# Looking a slice up

`look_run`: the routine at `lRead` or `lWrite` returns to `x30` with 0 in `xTmp1` or with the host address of the slice
(`WinPtr`). It looks into the region tables at `x29` first and searches the further input regions behind them.
-/

namespace Trjitt.Backend.Arm64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64Cold Trjitt.Backend.BitVecBridges Trjitt.Backend.X64EmitOps
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.IndexedWinGuard
open Trjitt.Backend.X64HostOracle (HostLayout)
open Trjitt.Backend.X64OpSimMem (WinPtr)

set_option autoImplicit false

variable {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {base : Site} {z : Sy} {t : ArmState}

/-- Memory after lookups, as memories: nothing changed but the 32 bytes below `sp` and the guess table. -/
def Calm (ctx sp : BitVec 64) (M M' : Memory) : Prop := ∀ a : BitVec 64, ¬ Below sp a → ¬ Hint ctx a → M' a = M a

theorem Calm.refl (ctx sp : BitVec 64) (M : Memory) : Calm ctx sp M M := fun _ _ _ => rfl
theorem Calm.trans {ctx sp : BitVec 64} {M M' M'' : Memory} (h : Calm ctx sp M M') (h' : Calm ctx sp M' M'') : Calm ctx sp M M'' :=
  fun a h1 h2 => (h' a h1 h2).trans (h a h1 h2)

/-- What a lookup needs: the guest in host memory, the tables at `x29`, a ready trampoline, and room below `sp`. -/
structure Ready (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem) (F : Nat) (z : Sy) (t : ArmState)
    (policy : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  mapped    : GuestMapped ver env L m t policy
  tables    : RegionTables ver L m F t
  hostReady : HostReady env t
  wf        : EnvWf env
  ctx       : z.G 0#5 = env.ctx
  fp        : z.G 29#5 = BitVec.ofNat 64 F
  align     : Aligned (z.G 31#5) 4
  room      : env.stack.base.toNat + 32 ≤ (z.G 31#5).toNat ∧ (z.G 31#5).toNat ≤ F ∧ F + 160 ≤ env.stack.base.toNat + env.stack.len

theorem Ready.keep {policy : HostLayout → GuestMem → Prop} {F : Nat} (h : Ready ver env L m F z t policy) {z' : Sy} {t' : ArmState} (hm : t'.mem = t.mem) (h0 : z'.G 0#5 = z.G 0#5) (h29 : z'.G 29#5 = z.G 29#5) (h31 : z'.G 31#5 = z.G 31#5) :
    Ready ver env L m F z' t' policy :=
  ⟨h.mapped.frame (fun _ _ _ _ _ => congrFun hm _) (fun _ _ => congrFun hm _), h.tables.congr (fun _ _ _ => congrFun hm _),
    h.hostReady.congr h.wf (fun _ _ => congrFun hm _), h.wf, h0.trans h.ctx, h29.trans h.fp,
    by rw [h31]; exact h.align, by rw [h31]; exact h.room⟩

theorem Ready.calm {F : Nat} (h : Ready ver env L m F z t) {z' : Sy} {t' : ArmState} (hm : Calm env.ctx (z.G 31#5) t.mem t'.mem) (h0 : z'.G 0#5 = z.G 0#5) (h29 : z'.G 29#5 = z.G 29#5)
    (h31 : z'.G 31#5 = z.G 31#5) : Ready ver env L m F z' t' := by
  have hr := h.room
  have hcs := h.wf.ctx_stack
  have hsc := h.wf.stack_canon
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  dsimp only at hcs
  exact ⟨mapped_quieted h.mapped h.wf ⟨hr.1, by omega⟩ hm, h.tables.congr (fun x h1 h2 => hm x (by unfold Below; omega) (by unfold Hint; omega)),
    h.hostReady.congr h.wf (fun x hx => hm x (by have := h.wf.ready_apart hx; unfold Below; omega) (by have := h.wf.ready_apart hx; unfold Hint; omega)),
    h.wf, h0.trans h.ctx, h29.trans h.fp,
    by rw [h31]; exact h.align, by rw [h31]; exact hr⟩

/-- The scratch registers a lookup writes. -/
abbrev lclob : List (BitVec 5) := [13#5, 14#5, 15#5, 17#5]

/-- The first word of the routine for slices to write, or to read; and the one behind its search. -/
def lk (wr : Bool) : Nat := if wr then 340 else 240
def lkEnd (wr : Bool) : Nat := if wr then 450 else 338
def tbl (wr : Bool) : BitVec 7 := if wr then 10#7 else 0#7

/-- What it leaves in `xTmp1`. -/
def Found (L : HostLayout) (m : GuestMem) (va n : Nat) (wr : Bool) (x : BitVec 64) : Prop := x = 0#64 ∨ WinPtr L m va n wr x

/-- `RET` to a word of the routine. -/
theorem At.back {k : Nat} (o : At base k z t) (h : Sub k [encodeRet 30#5]) {j : Nat} (hj : z.G 30#5 = base.at j) : Go t (At base j z) :=
  o.jump (f := fun _ => base.J + j) (P := fun s => (r .PC s = base.at k ∧ fetch_inst (base.at k) s = some (encodeRet 30#5)) ∧ r (.GPR 30#5) s = base.at j)
    (stepSpec_ret defaultZoneMap (base.at k) 30#5 |>.conseq (fun _ h => h.1) (fun s t _ h _ e => e.trans h.2)) rfl
    ⟨⟨o.at'.2, fetch_mem o.at'.1 (h.one _ _)⟩, (o.gpr _).trans hj⟩ rfl

/-! ## The search -/

/-- From the word behind the tables on. -/
theorem search_run {F n j : Nat} (wr : Bool) (o : At base (lk wr + 11) z t) (R : Ready ver env L m F z t) {va : UInt64} (hv : z.G 13#5 = va.toBitVec)
    (hn : (z.G 4#5).toNat = n) (hj : z.G 30#5 = base.at j) :
    Go t (fun u => ∃ z', At base j z' u ∧ Same lclob z.G z'.G ∧ Calm env.ctx (z.G 31#5) z.M z'.M ∧ Found L m va.toNat n wr (z'.G 13#5)) := by
  refine Go.trans (o.code [movR 14#5 4#5] (by cases wr <;> decide +kernel) ⟨trivial, trivial⟩) fun s o1 => ?_
  have o1 : At base (lk wr + 12) (exec [movR 14#5 4#5] z) s := o1
  have hm : s.mem = t.mem := o1.mem.trans o.mem.symm
  have g : ∀ rn, rn ≠ 14#5 → r (.GPR rn) s = z.G rn := fun rn h => (o1.gpr rn).trans (up_ne _ _ h)
  have g14 : r (.GPR 14#5) s = z.G 4#5 := (o1.gpr _).trans (up_self z.G 14#5 (z.G 4#5))
  have R1 : Ready ver env L m F (exec [movR 14#5 4#5] z) s := R.keep hm rfl rfl rfl
  have hw : HasWords base.B (base.J + (lk wr + 12)) s (fastWords wr) := fun i hi => by rw [Nat.add_assoc]; exact fetch_mem o1.at'.1 ((show Sub (lk wr + 12) (fastWords wr) by cases wr <;> decide +kernel).at _ _ hi)
  have C : FastCall ver env L m wr base.B (base.J + (lk wr + 12)) s := ⟨hw, align_of o1 R1.align, R1.mapped, R1.wf, (g _ (by decide)).trans R.ctx,
    by rw [g _ (by decide)]; have := R.room; omega⟩
  have x13 : r (.GPR xTmp1) s = va.toBitVec := (g _ (by decide)).trans hv
  -- what both ways out keep
  have keep : ∀ {a : BitVec 64} {u : ArmState}, Popped s a u → Same lclob z.G (here u).G ∧ Calm env.ctx (z.G 31#5) z.M (here u).M ∧ (here u).G 30#5 = z.G 30#5 := by
    intro a u P
    have k : ∀ rn, rn ∉ lclob → r (.GPR rn) u = z.G rn := fun rn h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at h
      exact (P.gpr rn h.1 h.2.2.1).trans (g rn h.2.1)
    refine ⟨k, fun x h1 h2 => ?_, k _ (by decide)⟩
    have := P.mem x (by rw [g _ (by decide)]; exact h1) (by rw [g _ (by decide), R.ctx]; exact h2)
    exact this.trans ((congrFun hm x).trans (congrFun o.mem x))
  rcases fastPath C o1.at'.2 o1.err with ⟨k, u, hk, pc, P⟩ | ⟨k, u, i, hk, pc, hi, hin, hf, P⟩
  · obtain ⟨k1, k2, k3⟩ := keep P
    refine Go.trans ⟨k, u, hk, rfl⟩ fun u hu => ?_
    subst hu
    have ou : At base (lkEnd wr) (here u) u := On.start P.err ⟨loadedArm64_of_program_eq o1.at'.1 P.program, pc.trans (by show wordAddr _ _ = wordAddr _ _; congr 1; cases wr <;> rfl)⟩
    refine Go.trans (ou.code [movz 13#5 0#16 0#2] (by cases wr <;> decide +kernel) ⟨trivial, trivial⟩) fun v ov => ?_
    refine Go.mono (At.back ov (by cases wr <;> decide +kernel) (j := j) (k3.trans hj)) fun w ow => ⟨_, ow, k1.up (rd := 13#5) (by decide) _, k2, .inl ?_⟩
    exact movz_zero _ _ _
  · obtain ⟨k1, k2, -⟩ := keep P
    refine ⟨k, u, hk, here u, On.start P.err ⟨loadedArm64_of_program_eq o1.at'.1 P.program, pc.trans ((g _ (by decide)).trans hj)⟩, k1, k2, .inr ?_⟩
    show WinPtr L m va.toNat n wr (r (.GPR 13#5) u)
    rw [show r (.GPR 13#5) u = _ from P.addr, x13]
    rw [x13, show r (.GPR xTmp2) s = _ from g14] at hin
    rw [← hn]
    exact winPtr_holding hi ⟨hin, hf⟩

/-! ## The whole routine -/

/-- **A lookup.** -/
theorem look_run {F n j : Nat} (wr : Bool) (o : At base (lk wr) z t) (R : Ready ver env L m F z t) {va : UInt64} (hv : z.G 13#5 = va.toBitVec)
    (hn : (z.G 4#5).toNat = n) (h0 : 0 < n) (hlt : n < 4096) (hj : z.G 30#5 = base.at j) (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false) :
    Go t (fun u => ∃ z', At base j z' u ∧ Same lclob z.G z'.G ∧ Calm env.ctx (z.G 31#5) z.M z'.M ∧ Found L m va.toNat n wr (z'.G 13#5)) := by
  have hva := va.toNat_lt
  have e13 : (z.G 13#5).toNat = va.toNat := by rw [hv]; rfl
  -- the search, from a state that still has the address
  have go : ∀ {z1 : Sy} {t1 : ArmState}, At base (lk wr + 11) z1 t1 → Same lclob z.G z1.G → z1.G 13#5 = z.G 13#5 → z1.M = z.M →
      Go t1 (fun u => ∃ z', At base j z' u ∧ Same lclob z.G z'.G ∧ Calm env.ctx (z.G 31#5) z.M z'.M ∧ Found L m va.toNat n wr (z'.G 13#5)) := by
    intro z1 t1 o1 sm h13 hM
    have hm : t1.mem = t.mem := o1.mem.trans (hM.trans o.mem.symm)
    refine Go.mono (search_run wr o1 (R.keep hm (sm _ (by decide)) (sm _ (by decide)) (sm _ (by decide))) (h13.trans hv) (by rw [sm _ (by decide)]; exact hn) ((sm _ (by decide)).trans hj))
      fun u ⟨z', o', s', c', f'⟩ => ⟨z', o', sm.trans s', ?_, f'⟩
    rw [sm _ (by decide), hM] at c'; exact c'
  refine Go.trans (o.code [ubfx 15#5 13#5 32 32, cmpI 15#5 4#12] (by cases wr <;> decide +kernel) ⟨trivial, trivial, trivial⟩) fun t1 o1 => ?_
  have f1 : (exec [ubfx 15#5 13#5 32 32, cmpI 15#5 4#12] z).F Cond.hi = some (decide (4 < va.toNat / 2 ^ 32)) := by
    refine (hi_of _ _).trans ?_
    show some (decide ((zeroExtend 64 4#12).toNat < (up z.G 15#5 (evalUbfx64 (.ofBitVec (z.G 13#5)) 32 32).toBitVec 15#5).toNat)) = _
    rw [up_self, high32, imm_toNat, e13, show (BitVec.ofNat 64 (va.toNat / 2 ^ 32)).toNat = va.toNat / 2 ^ 32 by rw [BitVec.toNat_ofNat]; omega]; rfl
  refine Go.trans (At.bc o1 (j := lk wr + 11) (by cases wr <;> decide +kernel) f1 (by cases wr <;> decide)) fun t2 o2 => ?_
  by_cases ht : 4 < va.toNat / 2 ^ 32
  · simp only [ht, decide_true, ↓reduceIte] at o2
    exact go o2 ((Same.refl _ _).up (rd := 15#5) (by decide) _) rfl rfl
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
  by_cases hl : (z3.G 14#5).toNat < va.toNat % 2 ^ 32 + n
  · simp only [hl, decide_true, ↓reduceIte] at o4
    exact go o4 sm3 q13 qM
  simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte] at o4
  refine Go.trans (o4.code [addR 13#5 15#5 13#5] (by cases wr <;> decide +kernel) ⟨trivial, trivial⟩) fun t5 o5 => ?_
  refine Go.mono (At.back o5 (by cases wr <;> decide +kernel) (j := j) ((sm3 _ (by decide)).trans hj)) fun u ou => ⟨_, ou, sm3.up (rd := 13#5) (by decide) _, by rw [show (exec [addR 13#5 15#5 13#5] z3).M = z.M from qM]; exact Calm.refl _ _ _, .inr ?_⟩
  show WinPtr L m va.toNat n wr (up z3.G 13#5 (z3.G 15#5 + z3.G 13#5) 13#5)
  rw [up_self, q13, hv, show va.toBitVec = BitVec.ofNat 64 va.toNat by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hva]; rfl]
  exact entry_win (arenaFor_ptr default L) (by omega) h0 (fun h => q15.trans (T1 h)) (lim := z3.G 14#5) (Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat q14)) T2) (by omega)

theorem winPtr_of_armLoadOut {va : UInt64} {n : Nat} {x : BitVec 64}
    (h : ArmLoadOut L m va n x) (hne : x ≠ 0#64) :
    WinPtr L m va.toNat n false x := by
  rcases h with ⟨rid, ⟨h1, h2⟩, rfl⟩ | ⟨i, hi, h1, h2, rfl⟩ | ⟨rfl, -⟩
  · exact .flat rid h1 h2 (fun hw => by cases hw) rfl
  · refine .ext i hi h1 h2 (fun hw => by cases hw) ?_
    show _ + (_ - _) = (L.ext i).hostPtr + BitVec.ofNat 64 (va.toNat - (L.ext i).vmAddr.toNat)
    congr 1
    apply BitVec.eq_of_toNat_eq
    have := va.toBitVec.isLt
    have e : va.toBitVec.toNat = va.toNat := rfl
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, e]
    omega
  · exact absurd rfl hne

#trjitt_verify_axioms search_run
#trjitt_verify_axioms look_run
#trjitt_verify_axioms winPtr_of_armLoadOut

end Trjitt.Backend.Arm64MemRoutine
