import Trjitt.Backend.X64SymFixed

/-!
# The code of the macros whose price depends on a comparison

`Pays prof vm emit d v ct ca t`: what `emit` appends leaves `v` in the host register of `d` and puts on the meter what the outcome `t` costs
less than the dearer one. Sources are in `r0..r10`, and the destination may be any of them.
-/

namespace Trjitt.Backend.X64SymRun

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64Rel Trjitt.Backend.X64OpSim Trjitt.Backend.X64OpSimMacro Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64OpSimLatch

/-- What the outcome `t` leaves of the dearer price. -/
def change (ct ca : UInt8) (t : Bool) : Nat := max (decodeMacroCu ct) (decodeMacroCu ca) - (if t then decodeMacroCu ct else decodeMacroCu ca)

def Pays (prof : Profile) (vm : VmState) (emit : CodeBuf → CodeBuf) (d : Fin 10) (v : UInt64) (ct ca : UInt8) (t : Bool) : Prop :=
  ∀ (b : CodeBuf) (G0 : Gprs), Holds vm G0 → ∃ G Φ, Sym prof (vm.getReg 10) G0 b (emit b) G Φ ∧ G.get (hostReg d) = v.toBitVec ∧
    (∀ q, q ≠ hostReg d → q ≠ x64Cu → ¬ Scratch q → G.get q = G0.get q) ∧ G.get x64Cu = G0.get x64Cu + BitVec.ofNat 64 (change ct ca t)

/-- The refund at the end of such a macro. -/
theorem pays_end {prof : Profile} {v10 : UInt64} {G0 G : Gprs} {b b' b2 : CodeBuf} {Φ : Rflags → Prop} {d : Fin 10} {v : UInt64} {ct ca : UInt8} {t : Bool} {cc : X64Cond}
    (S : Sym prof v10 G0 b b' G Φ) (hΦ : Stable Φ) (ht : ∀ f, Φ f → f.cond cc.code = t) (e : b2 = emitX64MacroCuRefund b' rax cc ct ca)
    (hv : G.get (hostReg d) = v.toBitVec) (hk : ∀ q, q ≠ hostReg d → ¬ Scratch q → G.get q = G0.get q) :
    ∃ G Φ, Sym prof v10 G0 b b2 G Φ ∧ G.get (hostReg d) = v.toBitVec ∧ (∀ q, q ≠ hostReg d → q ≠ x64Cu → ¬ Scratch q → G.get q = G0.get q) ∧
      G.get x64Cu = G0.get x64Cu + BitVec.ofNat 64 (change ct ca t) := by
  obtain ⟨G', S', k1, k2⟩ := S.refund hΦ hot_rax (by decide) ht ct ca
  refine ⟨G', Φ, e ▸ S', (k1 _ (hostReg_ne_rax d) (X64Proofs.hostReg_ne_x64Cu d)).trans hv, fun q h1 h2 h3 => (k1 q (fun h => h3 (.inl h)) h2).trans (hk q h1 h3), ?_⟩
  rw [k2, hk _ (Ne.symm (X64Proofs.hostReg_ne_x64Cu d)) cu_scratch]; rfl

theorem dst_ne {d : Fin 10} {r : Sbpf.Reg} (h : (d.val.toUInt8 == r) = false) (hr : r.toNat < 10) : hostReg d ≠ hostReg ⟨r.toNat, hr⟩ := fun e => by
  have := (by decide : ∀ i j : Fin 10, hostReg i = hostReg j → i = j) _ _ e
  rw [this, reg_fin hr] at h; simp at h

theorem dst_eq {d : Fin 10} {r : Sbpf.Reg} (h : (d.val.toUInt8 == r) = true) : r = d.val.toUInt8 := (beq_iff_eq.mp h).symm

theorem fin_lt11 : ∀ d : Fin 10, (d.val.toUInt8 : Sbpf.Reg).toNat < 11 := by decide

theorem fin_reg (d : Fin 10) (h : (d.val.toUInt8 : Sbpf.Reg).toNat < 10) : hostReg ⟨(d.val.toUInt8 : Sbpf.Reg).toNat, h⟩ = hostReg d := by
  revert h; revert d; decide

theorem cmp_gt {x y : UInt64} {f : Rflags} (h : Cmp x y f) : f.cond X64Cond.a.code = decide (x > y) := h .gt (by decide)
theorem cmp_lt {x y : UInt64} {f : Rflags} (h : Cmp x y f) : f.cond X64Cond.b.code = decide (x < y) := h .lt (by decide)
theorem carry_ae {t : Bool} {f : Rflags} (h : Carry t f) : f.cond X64Cond.ae.code = !t := congrArg (!·) h
theorem carry_b {t : Bool} {f : Rflags} (h : Carry t f) : f.cond X64Cond.b.code = t := h

section
variable (prof : Profile) (vm : VmState) (ct ca : UInt8) (d : Fin 10) {l r : Sbpf.Reg} (hl : l.toNat < 11) (hr : r.toNat < 11) (r3 : UInt8) (a0 a1 : UInt32)
include hl hr

/-- A minimum or maximum: `r0..r10` compared, and one of them moved. `lo` is the condition under which the right operand replaces the left one,
    `hi` its mirror image. -/
theorem pays_pick {lo hi cc : X64Cond} {t : Bool} {v : UInt64}
    (h1 : ∀ {f : Rflags}, Cmp (vm.getReg l) (vm.getReg r) f → f.cond cc.code = t)
    (hlo : ∃ u, (∀ {f : Rflags}, Cmp (vm.getReg l) (vm.getReg r) f → f.cond lo.code = u) ∧ (if u then vm.getReg r else vm.getReg l) = v)
    (hhi : ∃ u, (∀ {f : Rflags}, Cmp (vm.getReg l) (vm.getReg r) f → f.cond hi.code = u) ∧ (if u then vm.getReg l else vm.getReg r) = v) :
    Pays prof vm (fun b => emitX64MacroCuRefund
      (if d.val.toUInt8 == l then
        emitCmovcc64rr (emitAlu64rr (resolveGuestSrc b r rax).1 .cmp (hostReg d) (resolveGuestSrc b r rax).2) lo (hostReg d) (resolveGuestSrc b r rax).2
      else if d.val.toUInt8 == r then
        emitCmovcc64rr (emitAlu64rr (resolveGuestSrc b l rax).1 .cmp (resolveGuestSrc b l rax).2 (hostReg d)) hi (hostReg d) (resolveGuestSrc b l rax).2
      else
        emitCmovcc64rr (emitAlu64rr (resolveGuestSrc (emitLoadGuestReg b (hostReg d) l) r rax).1 .cmp (hostReg d)
          (resolveGuestSrc (emitLoadGuestReg b (hostReg d) l) r rax).2) lo (hostReg d) (resolveGuestSrc (emitLoadGuestReg b (hostReg d) l) r rax).2)
      rax cc ct ca) d v ct ca t := fun b G0 H => by
  dsimp only
  obtain ⟨u, hu, eu⟩ := hlo
  obtain ⟨w, hw, ew⟩ := hhi
  have bv : ∀ (c : Bool) (x y : UInt64), (if c then x.toBitVec else y.toBitVec) = (if c then x else y).toBitVec := fun c x y => by cases c <;> rfl
  cases e1 : d.val.toUInt8 == l with
  | true =>
    obtain rfl := dst_eq e1
    simp only [↓reduceIte]
    obtain ⟨G1, S1, k1, k2, -⟩ := Sym.src (prof := prof) (b := b) .start true_stable (fun h => H.at h) hr hot_rax
    have hD : G1.get (hostReg d) = (vm.getReg d.val.toUInt8).toBitVec := (k2 _ (hostReg_ne_rax d)).trans (H d)
    obtain ⟨G2, S2, k3⟩ := (S1.cmp hD k1).cmov (S := (resolveGuestSrc b r rax).2) (cmp_stable _ _) (hot_host d) (fun f hf => hu hf)
    refine pays_end S2 (cmp_stable _ _) (fun f hf => h1 hf) rfl ?_ fun q hq hn => ?_
    · rw [k3, ite_eq_left rfl, k1, hD, bv, eu]
    · rw [k3, ite_eq_right (Ne.symm hq), k2 q (fun h => hn (.inl h))]
  | false =>
    cases e2 : d.val.toUInt8 == r with
    | true =>
      obtain rfl := dst_eq e2
      simp only [↓reduceIte, Bool.false_eq_true]
      obtain ⟨G1, S1, k1, k2, -⟩ := Sym.src (prof := prof) (b := b) .start true_stable (fun h => H.at h) hl hot_rax
      have hD : G1.get (hostReg d) = (vm.getReg d.val.toUInt8).toBitVec := (k2 _ (hostReg_ne_rax d)).trans (H d)
      obtain ⟨G2, S2, k3⟩ := (S1.cmp k1 hD).cmov (S := (resolveGuestSrc b l rax).2) (cmp_stable _ _) (hot_host d) (fun f hf => hw hf)
      refine pays_end S2 (cmp_stable _ _) (fun f hf => h1 hf) rfl ?_ fun q hq hn => ?_
      · rw [k3, ite_eq_left rfl, k1, hD, bv, ew]
      · rw [k3, ite_eq_right (Ne.symm hq), k2 q (fun h => hn (.inl h))]
    | false =>
      simp only [↓reduceIte, Bool.false_eq_true]
      obtain ⟨G1, S1, j1⟩ := start_load (prof := prof) b H hl (hot_host d)
      obtain ⟨G2, S2, k1, k2, -⟩ := S1.src true_stable (r := r) (fun h => by rw [j1, ite_eq_right (dst_ne e2 h), H.at h]) hr hot_rax
      have hD : G2.get (hostReg d) = (vm.getReg l).toBitVec := by rw [k2 _ (hostReg_ne_rax d), j1, ite_eq_left rfl]
      obtain ⟨G3, S3, k3⟩ := (S2.cmp hD k1).cmov (S := (resolveGuestSrc (emitLoadGuestReg b (hostReg d) l) r rax).2) (cmp_stable _ _) (hot_host d) (fun f hf => hu hf)
      refine pays_end S3 (cmp_stable _ _) (fun f hf => h1 hf) rfl ?_ fun q hq hn => ?_
      · rw [k3, ite_eq_left rfl, k1, hD, bv, eu]
      · rw [k3, ite_eq_right (Ne.symm hq), k2 q (fun h => hn (.inl h)), j1, ite_eq_right (Ne.symm hq)]

theorem pays_min : Pays prof vm (fun b => (emitX64MacroStraightLine b .uMin64 ct ca d.val.toUInt8 l r r3 a0 a1).1) d
    (if vm.getReg l < vm.getReg r then vm.getReg l else vm.getReg r) ct ca (decide (vm.getReg l < vm.getReg r)) := by
  have h := pays_pick prof vm ct ca d hl hr (lo := .a) (hi := .b) (cc := .b) (t := decide (vm.getReg l < vm.getReg r))
    (v := if vm.getReg l < vm.getReg r then vm.getReg l else vm.getReg r) cmp_lt
    ⟨_, cmp_gt, by
      simp only [decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt]
      split <;> split <;> first | rfl | omega | exact UInt64.toNat_inj.mp (by omega)⟩ ⟨_, cmp_lt, by simp only [decide_eq_true_eq]⟩
  dsimp only [emitX64MacroStraightLine]
  simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10]
  exact h

theorem pays_max : Pays prof vm (fun b => (emitX64MacroStraightLine b .uMax64 ct ca d.val.toUInt8 l r r3 a0 a1).1) d
    (if vm.getReg l > vm.getReg r then vm.getReg l else vm.getReg r) ct ca (decide (vm.getReg l > vm.getReg r)) := by
  have h := pays_pick prof vm ct ca d hl hr (lo := .b) (hi := .a) (cc := .a) (t := decide (vm.getReg l > vm.getReg r))
    (v := if vm.getReg l > vm.getReg r then vm.getReg l else vm.getReg r) cmp_gt
    ⟨_, cmp_lt, by
      simp only [decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt]
      split <;> split <;> first | rfl | omega | exact UInt64.toNat_inj.mp (by omega)⟩ ⟨_, cmp_gt, by simp only [decide_eq_true_eq]⟩
  dsimp only [emitX64MacroStraightLine]
  simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10]
  exact h

theorem pays_satSub : Pays prof vm (fun b => (emitX64MacroStraightLine b .satSub64 ct ca d.val.toUInt8 l r r3 a0 a1).1) d
    (evalSatSub64 (vm.getReg l) (vm.getReg r)) ct ca (decide (vm.getReg l ≥ vm.getReg r)) := fun b G0 H => by
  have ev : evalSatSub64 (vm.getReg l) (vm.getReg r) = if decide (vm.getReg l < vm.getReg r) then 0 else vm.getReg l - vm.getReg r := by
    unfold evalSatSub64
    simp only [decide_eq_true_eq, ge_iff_le, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    split <;> split <;> first | rfl | omega
  have et : decide (vm.getReg l ≥ vm.getReg r) = !decide (vm.getReg l < vm.getReg r) := by
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, ge_iff_le, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; omega
  rw [ev, et]
  have bv : ∀ (c : Bool) (x y : UInt64), (if c then x.toBitVec else y.toBitVec) = (if c then x else y).toBitVec := fun c x y => by cases c <;> rfl
  dsimp only [emitX64MacroStraightLine]
  simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10]
  by_cases h10 : r.toNat < 10
  · simp only [h10, ↓reduceIte, hostRegOf_lt h10]
    cases e1 : d.val.toUInt8 == r with
    | true =>
      obtain rfl := dst_eq e1
      simp only [↓reduceIte, fin_reg]
      cases e2 : l == (d.val.toUInt8 : Sbpf.Reg) with
      | true =>
        -- the difference of a register with itself
        obtain rfl := beq_iff_eq.mp e2
        simp only [↓reduceIte]
        have e0 : decide (vm.getReg d.val.toUInt8 < vm.getReg d.val.toUInt8) = false := by simp [UInt64.lt_iff_toNat_lt]
        rw [e0]
        simp only [Bool.false_eq_true, ↓reduceIte, UInt64.sub_self, Bool.not_false]
        have S1 := Sym.zero (prof := prof) (v10 := vm.getReg 10) (G0 := G0) (b := b) .start (hot_host d)
        have k1 : ∀ q, q ≠ hostReg d → (G0.set (hostReg d) 0#64).get q = G0.get q := fun q hq => gprs_get_set_ne _ (Ne.symm hq) _
        have c1 := cu_lt ct; have c2 := cu_lt ca
        have e : ∀ c, decodeMacroCuX64 c = decodeMacroCu c := fun _ => rfl
        simp only [e]
        by_cases hc : decodeMacroCu ct < decodeMacroCu ca
        · simp only [hc, ↓reduceIte]
          refine ⟨_, _, S1.lea true_stable hot_cu (Int32.ofInt (decodeMacroCu ca - decodeMacroCu ct)), ?_, fun q h1 h2 _ => ?_, ?_⟩
          · rw [gprs_get_set_ne _ (Ne.symm (X64Proofs.hostReg_ne_x64Cu d)), gprs_get_set_self]; rfl
          · rw [gprs_get_set_ne _ (Ne.symm h2), k1 q h1]
          · rw [gprs_get_set_self, k1 _ (Ne.symm (X64Proofs.hostReg_ne_x64Cu d)),
              show (decodeMacroCu ca : Int) - decodeMacroCu ct = ((decodeMacroCu ca - decodeMacroCu ct : Nat) : Int) by omega, int32_ofNat_lt31_sext64 _ (by omega)]
            congr 2; unfold change; simp only [↓reduceIte]; omega
        · simp only [hc, ↓reduceIte]
          refine ⟨_, _, S1, gprs_get_set_self _ _ _, fun q h1 _ _ => k1 q h1, ?_⟩
          rw [k1 _ (Ne.symm (X64Proofs.hostReg_ne_x64Cu d)), show change ct ca true = 0 by unfold change; simp only [↓reduceIte]; omega]
          exact (BitVec.add_zero _).symm
      | false =>
        simp only [↓reduceIte, Bool.false_eq_true]
        obtain ⟨G1, S1, j1⟩ := start_load (prof := prof) b H hl hot_rax
        have hR : G1.get (hostReg d) = (vm.getReg d.val.toUInt8).toBitVec := by rw [j1, ite_eq_right (Ne.symm (hostReg_ne_rax d)), H d]
        have S2 := S1.sub (S := hostReg d) (x := vm.getReg l) (y := vm.getReg d.val.toUInt8) hot_rax (by rw [j1, ite_eq_left rfl]) hR
        obtain ⟨G3, S3, k3⟩ := (S2.mov32ri (carry_stable _) (hot_host d) 0).cmov (S := rax) (carry_stable _) (hot_host d) (fun f hf => carry_ae hf)
        refine pays_end S3 (carry_stable _) (fun f hf => carry_ae hf) rfl ?_ fun q hq hn => ?_
        · rw [k3, ite_eq_left rfl, gprs_get_set_self, gprs_get_set_ne _ (hostReg_ne_rax d), gprs_get_set_self]
          cases decide (vm.getReg l < vm.getReg d.val.toUInt8) <;> rfl
        · rw [k3, ite_eq_right (Ne.symm hq), gprs_get_set_ne _ (Ne.symm hq), gprs_get_set_ne _ (fun h => hn (.inl h.symm)), j1, ite_eq_right (fun h => hn (.inl h.symm))]
    | false =>
      simp only [↓reduceIte, Bool.false_eq_true]
      have S0 := Sym.zero (prof := prof) (v10 := vm.getReg 10) (G0 := G0) (b := b) .start hot_rax
      have j0 : ∀ q, q ≠ rax → (G0.set rax 0#64).get q = G0.get q := fun q hq => gprs_get_set_ne _ (Ne.symm hq) _
      obtain ⟨G1, S1, j1⟩ := S0.load (r := l) (D := hostReg d) true_stable (fun h => by rw [j0 _ (hostReg_ne_rax _), H.at h]) hl (hot_host d)
      have hR : G1.get (hostReg ⟨r.toNat, h10⟩) = (vm.getReg r).toBitVec := by rw [j1, ite_eq_right (dst_ne e1 h10), j0 _ (hostReg_ne_rax _), H.at h10]
      have S2 := S1.sub (S := hostReg ⟨r.toNat, h10⟩) (x := vm.getReg l) (y := vm.getReg r) (hot_host d) (by rw [j1, ite_eq_left rfl]) hR
      obtain ⟨G3, S3, k3⟩ := S2.cmov (S := rax) (carry_stable _) (hot_host d) (fun f hf => carry_b hf)
      refine pays_end S3 (carry_stable _) (fun f hf => carry_ae hf) rfl ?_ fun q hq hn => ?_
      · rw [k3, ite_eq_left rfl, gprs_get_set_self, gprs_get_set_ne _ (hostReg_ne_rax d), j1, ite_eq_right (hostReg_ne_rax d), gprs_get_set_self]
        cases decide (vm.getReg l < vm.getReg r) <;> rfl
      · rw [k3, ite_eq_right (Ne.symm hq), gprs_get_set_ne _ (Ne.symm hq), j1, ite_eq_right (Ne.symm hq), j0 q (fun h => hn (.inl h))]
  · obtain rfl : r = 10 := UInt8.toNat_inj.mp (by show _ = 10; omega)
    simp only [h10, ↓reduceIte]
    obtain ⟨G1, S1, j1⟩ := start_load (prof := prof) b H hl (hot_host d)
    have S2 := (S1.r10 true_stable hot_rax).sub (D := hostReg d) (S := rax) (x := vm.getReg l) (y := vm.getReg 10) (hot_host d)
      (by rw [gprs_get_set_ne _ (Ne.symm (hostReg_ne_rax d)), j1, ite_eq_left rfl]) (gprs_get_set_self _ _ _)
    obtain ⟨G3, S3, k3⟩ := (S2.mov32ri (carry_stable _) hot_rax 0).cmov (S := rax) (carry_stable _) (hot_host d) (fun f hf => carry_b hf)
    refine pays_end S3 (carry_stable _) (fun f hf => carry_ae hf) rfl ?_ fun q hq hn => ?_
    · rw [k3, ite_eq_left rfl, gprs_get_set_self, gprs_get_set_ne _ (Ne.symm (hostReg_ne_rax d)), gprs_get_set_self]
      cases decide (vm.getReg l < vm.getReg 10) <;> rfl
    · rw [k3, ite_eq_right (Ne.symm hq), gprs_get_set_ne _ (fun h => hn (.inl h.symm)), gprs_get_set_ne _ (Ne.symm hq), gprs_get_set_ne _ (fun h => hn (.inl h.symm)), j1,
        ite_eq_right (Ne.symm hq)]

end

#trjitt_verify_axioms pays_min
#trjitt_verify_axioms pays_max
#trjitt_verify_axioms pays_satSub

end Trjitt.Backend.X64SymRun
