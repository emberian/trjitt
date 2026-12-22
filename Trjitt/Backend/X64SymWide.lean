import Trjitt.Backend.X64SymFork

/-!
# The code of `u128Add` and `u128Sub`

They write two registers and follow the carry; `PaysTwo` is `Pays` for them.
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

/-- `emit` leaves `v` in the host register of `lo` and `w` in that of `hi`, and the change of the outcome `t` on the meter. -/
def PaysTwo (prof : Profile) (vm : VmState) (emit : CodeBuf → CodeBuf) (lo hi : Fin 10) (v w : UInt64) (ct ca : UInt8) (t : Bool) : Prop :=
  ∀ (b : CodeBuf) (G0 : Gprs), Holds vm G0 → ∃ G Φ, Sym prof (vm.getReg 10) G0 b (emit b) G Φ ∧ G.get (hostReg lo) = v.toBitVec ∧ G.get (hostReg hi) = w.toBitVec ∧
    (∀ q, q ≠ hostReg lo → q ≠ hostReg hi → q ≠ x64Cu → ¬ Scratch q → G.get q = G0.get q) ∧ G.get x64Cu = G0.get x64Cu + BitVec.ofNat 64 (change ct ca t)

theorem host_inj {i j : Fin 10} (h : i ≠ j) : hostReg i ≠ hostReg j := fun e => h ((by decide : ∀ i j : Fin 10, hostReg i = hostReg j → i = j) _ _ e)

/-- The addition or subtraction of the low halves (`first`), the refund, and the one of the high halves with the carry (`second`). -/
theorem two_run {prof : Profile} {vm : VmState} {ct ca : UInt8} {lo hi : Fin 10} (hne : lo ≠ hi) {ls hs : Sbpf.Reg} (hls : ls.toNat < 11) (hhs : hs.toNat < 11)
    (first second : CodeBuf → X64Reg → X64Reg → CodeBuf) (low : UInt64) (cf : Bool) (top : BitVec 64 → BitVec 64 → BitVec 64)
    (h1 : ∀ {G0 G : Gprs} {b b' : CodeBuf} {Φ : Rflags → Prop} {S : X64Reg}, Sym prof (vm.getReg 10) G0 b b' G Φ → G.get (hostReg lo) = (vm.getReg lo.val.toUInt8).toBitVec →
      G.get S = (vm.getReg ls).toBitVec → Sym prof (vm.getReg 10) G0 b (first b' (hostReg lo) S) (G.set (hostReg lo) low.toBitVec) (Carry cf))
    (h2 : ∀ {G0 G : Gprs} {b b' : CodeBuf} {S : X64Reg}, Sym prof (vm.getReg 10) G0 b b' G (Carry cf) →
      Sym prof (vm.getReg 10) G0 b (second b' (hostReg hi) S) (G.set (hostReg hi) (top (G.get (hostReg hi)) (G.get S))) (fun _ => True)) (w : UInt64)
    (hw : top (vm.getReg hi.val.toUInt8).toBitVec (vm.getReg hs).toBitVec = w.toBitVec) :
    PaysTwo prof vm (fun b => if (lo.val.toUInt8 == hs || decide (hs.toNat ≥ 10)) = true then
        second (emitX64MacroCuRefund (first (resolveGuestSrc (emitLoadGuestReg b rax hs) ls rcx).1 (hostReg lo) (resolveGuestSrc (emitLoadGuestReg b rax hs) ls rcx).2) rcx .ae ct ca) (hostReg hi) rax
      else second (emitX64MacroCuRefund (first (resolveGuestSrc b ls rax).1 (hostReg lo) (resolveGuestSrc b ls rax).2) rax .ae ct ca) (hostReg hi) (hostRegOf hs))
      lo hi low w ct ca (!cf) := fun b G0 H => by
  have n1 := host_inj hne
  have fin : ∀ {b1 : CodeBuf} {G1 : Gprs} {Φ : Rflags → Prop} {S T A : X64Reg}, Sym prof (vm.getReg 10) G0 b b1 G1 Φ → (T = rax ∨ T = rcx) →
      G1.get (hostReg lo) = (vm.getReg lo.val.toUInt8).toBitVec → G1.get S = (vm.getReg ls).toBitVec → (∀ q, ¬ Scratch q → G1.get q = G0.get q) →
      A ≠ T → A ≠ x64Cu → A ≠ hostReg lo → G1.get A = (vm.getReg hs).toBitVec →
      ∃ G Φ, Sym prof (vm.getReg 10) G0 b (second (emitX64MacroCuRefund (first b1 (hostReg lo) S) T .ae ct ca) (hostReg hi) A) G Φ ∧ G.get (hostReg lo) = low.toBitVec ∧
        G.get (hostReg hi) = w.toBitVec ∧ (∀ q, q ≠ hostReg lo → q ≠ hostReg hi → q ≠ x64Cu → ¬ Scratch q → G.get q = G0.get q) ∧
        G.get x64Cu = G0.get x64Cu + BitVec.ofNat 64 (change ct ca (!cf)) := fun {b1 G1 Φ S T A} S1 hT e1 e2 k a1 a2 a3 e3 => by
    have hT' : Hot T ∧ T ≠ x64Cu ∧ Scratch T ∧ ∀ i, hostReg i ≠ T := by
      rcases hT with rfl | rfl
      · exact ⟨hot_rax, by decide, .inl rfl, hostReg_ne_rax⟩
      · exact ⟨hot_rcx, by decide, .inr (.inl rfl), hostReg_ne_rcx⟩
    obtain ⟨t1, t2, t3, t4⟩ := hT'
    have S2 := h1 S1 e1 e2
    obtain ⟨G3, S3, k3, c3⟩ := S2.refund (carry_stable _) t1 t2 (cc := .ae) (fun f hf => carry_ae hf) ct ca
    have cu : ∀ i, hostReg i ≠ x64Cu := X64Proofs.hostReg_ne_x64Cu
    refine ⟨_, _, h2 S3, ?_, ?_, fun q q1 q2 q3 q4 => ?_, ?_⟩
    · rw [gprs_get_set_ne _ (Ne.symm n1), k3 _ (t4 _) (cu _), gprs_get_set_self]
    · rw [gprs_get_set_self, k3 _ (t4 _) (cu _), gprs_get_set_ne _ n1, k _ (host_scratch hi), H hi, k3 _ a1 a2, gprs_get_set_ne _ (Ne.symm a3), e3, hw]
    · rw [gprs_get_set_ne _ (Ne.symm q2), k3 q (fun h => q4 (h ▸ t3)) q3, gprs_get_set_ne _ (Ne.symm q1), k q q4]
    · rw [gprs_get_set_ne _ (cu _), c3, gprs_get_set_ne _ (cu _), k _ cu_scratch]; rfl
  dsimp only
  split
  · obtain ⟨G1, S1, j1⟩ := start_load (prof := prof) b H hhs hot_rax
    have kh : ∀ i, G1.get (hostReg i) = G0.get (hostReg i) := fun i => by rw [j1, ite_eq_right (Ne.symm (hostReg_ne_rax i))]
    obtain ⟨G2, S2, k1, k2, -⟩ := S1.src true_stable (r := ls) (fun h => by rw [kh, H.at h]) hls hot_rcx
    exact fin S2 (.inr rfl) (by rw [k2 _ (hostReg_ne_rcx lo), kh, H lo]) k1 (fun q hn => by rw [k2 q (fun h => hn (.inr (.inl h))), j1, ite_eq_right (fun h => hn (.inl h.symm))])
      (by decide) (by decide) (Ne.symm (hostReg_ne_rax lo)) (by rw [k2 _ (by decide), j1, ite_eq_left rfl])
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hc
    have h10 : hs.toNat < 10 := by omega
    obtain ⟨G1, S1, k1, k2, -⟩ := Sym.src (prof := prof) (b := b) .start true_stable (fun h => H.at h) hls hot_rax
    rw [hostRegOf_lt h10]
    exact fin S1 (.inl rfl) (by rw [k2 _ (hostReg_ne_rax lo), H lo]) k1 (fun q hn => k2 q (fun h => hn (.inl h))) (hostReg_ne_rax _) (X64Proofs.hostReg_ne_x64Cu _)
      (Ne.symm (dst_ne hc.1 h10)) (by rw [k2 _ (hostReg_ne_rax _), H.at h10])

section
variable (prof : Profile) (vm : VmState) (ct ca : UInt8) {lo hi : Fin 10} (hne : lo ≠ hi) {ls hs : Sbpf.Reg} (hls : ls.toNat < 11) (hhs : hs.toNat < 11) (a0 a1 : UInt32)
include hne hls hhs

omit hne hls hhs in
theorem carry_add (x y : UInt64) : (!decide (2 ^ 64 ≤ x.toNat + y.toNat)) = decide (x + y ≥ y) := by
  have h1 := x.toNat_lt; have h2 := y.toNat_lt
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_add]
  omega

omit hne hls hhs in
theorem borrow_sub (x y : UInt64) : (!decide (x < y)) = decide (x ≥ y) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  omega

theorem pays_add : PaysTwo prof vm (fun b => (emitX64MacroStraightLine b .u128Add ct ca lo.val.toUInt8 hi.val.toUInt8 ls hs a0 a1).1) lo hi
    (vm.getReg lo.val.toUInt8 + vm.getReg ls)
    (vm.getReg hi.val.toUInt8 + vm.getReg hs + (if vm.getReg lo.val.toUInt8 + vm.getReg ls ≥ vm.getReg ls then 0 else 1)) ct ca
    (decide (vm.getReg lo.val.toUInt8 + vm.getReg ls ≥ vm.getReg ls)) := by
  have ec := carry_add (vm.getReg lo.val.toUInt8) (vm.getReg ls)
  have h := two_run (prof := prof) (vm := vm) (ct := ct) (ca := ca) hne hls hhs (fun b D S => emitAlu64rr b .add D S) (fun b D S => emitAdc64rr b D S)
    (vm.getReg lo.val.toUInt8 + vm.getReg ls) (decide (2 ^ 64 ≤ (vm.getReg lo.val.toUInt8).toNat + (vm.getReg ls).toNat))
    (fun x y => x + y + if decide (2 ^ 64 ≤ (vm.getReg lo.val.toUInt8).toNat + (vm.getReg ls).toNat) then 1#64 else 0#64)
    (fun S e1 e2 => S.add (hot_host lo) e1 e2) (fun S => S.adc (hot_host hi))
    (vm.getReg hi.val.toUInt8 + vm.getReg hs + (if vm.getReg lo.val.toUInt8 + vm.getReg ls ≥ vm.getReg ls then 0 else 1)) (by
      rw [UInt64.toBitVec_add, UInt64.toBitVec_add, ← ite_decide (vm.getReg lo.val.toUInt8 + vm.getReg ls ≥ vm.getReg ls), ← ec]
      cases decide (2 ^ 64 ≤ (vm.getReg lo.val.toUInt8).toNat + (vm.getReg ls).toNat) <;> rfl)
  rw [ec] at h
  intro b G0 H
  obtain ⟨G, Φ, S, r⟩ := h b G0 H
  refine ⟨G, Φ, ?_, r⟩
  dsimp only [emitX64MacroStraightLine] at S ⊢
  simp only [fin10_not_ge10, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hostRegOf_fin10]
  by_cases hc : (lo.val.toUInt8 == hs || decide (hs.toNat ≥ 10)) = true
  · rw [ite_eq_left hc] at S ⊢; exact S
  · rw [ite_eq_right hc] at S ⊢; exact S

theorem pays_sub : PaysTwo prof vm (fun b => (emitX64MacroStraightLine b .u128Sub ct ca lo.val.toUInt8 hi.val.toUInt8 ls hs a0 a1).1) lo hi
    (vm.getReg lo.val.toUInt8 - vm.getReg ls)
    (vm.getReg hi.val.toUInt8 - vm.getReg hs - (if decide (vm.getReg lo.val.toUInt8 ≥ vm.getReg ls) then 0 else 1)) ct ca
    (decide (vm.getReg lo.val.toUInt8 ≥ vm.getReg ls)) := by
  have ec := borrow_sub (vm.getReg lo.val.toUInt8) (vm.getReg ls)
  have h := two_run (prof := prof) (vm := vm) (ct := ct) (ca := ca) hne hls hhs (fun b D S => emitAlu64rr b .sub D S) (fun b D S => emitSbb64rr b D S)
    (vm.getReg lo.val.toUInt8 - vm.getReg ls) (decide (vm.getReg lo.val.toUInt8 < vm.getReg ls))
    (fun x y => x - y - if decide (vm.getReg lo.val.toUInt8 < vm.getReg ls) then 1#64 else 0#64)
    (fun S e1 e2 => S.sub (hot_host lo) e1 e2) (fun S => S.sbb (hot_host hi))
    (vm.getReg hi.val.toUInt8 - vm.getReg hs - (if decide (vm.getReg lo.val.toUInt8 ≥ vm.getReg ls) then 0 else 1)) (by
      rw [UInt64.toBitVec_sub, UInt64.toBitVec_sub, ← ec]
      cases decide (vm.getReg lo.val.toUInt8 < vm.getReg ls) <;> rfl)
  rw [ec] at h
  intro b G0 H
  obtain ⟨G, Φ, S, r⟩ := h b G0 H
  refine ⟨G, Φ, ?_, r⟩
  dsimp only [emitX64MacroStraightLine] at S ⊢
  simp only [fin10_not_ge10, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hostRegOf_fin10]
  by_cases hc : (lo.val.toUInt8 == hs || decide (hs.toNat ≥ 10)) = true
  · rw [ite_eq_left hc] at S ⊢; exact S
  · rw [ite_eq_right hc] at S ⊢; exact S

end

#trjitt_verify_axioms pays_add
#trjitt_verify_axioms pays_sub

end Trjitt.Backend.X64SymRun
