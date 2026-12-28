-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64MemSym
import Trjitt.Backend.Arm64MemBytes

/-!
# Rounds of 16, 8, 4, 2 and 1 bytes

`rounds_run`: code laid out as `rounds` counts `xTmp2` down to zero and keeps whatever its bodies keep. The bodies of the two
copies and of the fill are instances: `up_run`, `down_run`, `fill_run`.
-/

namespace Trjitt.Backend.Arm64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64Cold
open Trjitt.Backend.Arm64HostOracle (add_toNat)

/-! ## Rounds -/

/-- What the bodies keep, with `r` bytes to go. It does not read the counter. -/
structure Keeps (Inv : Nat → Regs → Memory → Prop) (l16 : List I) (one : MemWidth → List I) : Prop where
  count : ∀ {r G M} (v : BitVec 64), Inv r G M → Inv r (up G xTmp2 v) M
  pair  : ∀ {r z}, Inv (r + 16) z.G z.M → pre l16 z ∧ Inv r (exec l16 z).G (exec l16 z).M ∧ (exec l16 z).G xTmp2 = z.G xTmp2
  one   : ∀ (w : MemWidth) {r z}, Inv (r + w.bytes.toNat) z.G z.M →
            pre (one w) z ∧ Inv r (exec (one w) z).G (exec (one w) z).M ∧ (exec (one w) z).G xTmp2 = z.G xTmp2

variable {Inv : Nat → Regs → Memory → Prop} {base : Site} {k q r : Nat} {z : Sy} {t : ArmState} {l : List I}

/-- One round that is taken: the body and the count. -/
theorem body_run {n : BitVec 12} (hc : ∀ {r G M} (v : BitVec 64), Inv r G M → Inv r (up G xTmp2 v) M)
    (hb : ∀ {r z}, Inv (r + n.toNat) z.G z.M → pre l z ∧ Inv r (exec l z).G (exec l z).M ∧ (exec l z).G xTmp2 = z.G xTmp2)
    (o : At base k z t) (hs : Sub k (l.map I.op ++ [(subI xTmp2 xTmp2 n).op])) (hr : z.G xTmp2 = BitVec.ofNat 64 (r + n.toNat)) (I0 : Inv (r + n.toNat) z.G z.M) :
    Go t (fun u => ∃ z', At base (k + l.length + 1) z' u ∧ z'.G xTmp2 = BitVec.ofNat 64 r ∧ Inv r z'.G z'.M) := by
  obtain ⟨s1, s2⟩ := Sub.app hs
  rw [List.length_map] at s2
  obtain ⟨p, i, e⟩ := hb I0
  refine Go.trans (o.code l s1 p) fun u1 o1 => Go.mono (o1.code [subI xTmp2 xTmp2 n] s2 ⟨trivial, trivial⟩) fun u2 o2 =>
    ⟨_, o2, ?_, (hc ((exec l z).G xTmp2 - zeroExtend 64 n) i : Inv r (up (exec l z).G xTmp2 _) (exec l z).M)⟩
  show up (exec l z).G xTmp2 ((exec l z).G xTmp2 - zeroExtend 64 n) xTmp2 = _
  rw [up_self, e, hr]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, imm_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := n.isLt
  omega

/-- The words of one round. -/
def stageWords (k q : Nat) (n : BitVec 12) (l : List I) (last : List (BitVec 32)) : List (BitVec 32) :=
  [(cmpI xTmp2 n).op, encodeBcond Cond.cc (dist 19 (k + 1) (k + q + 3 + last.length))] ++ ((l.map I.op ++ [(subI xTmp2 xTmp2 n).op]) ++ last)

theorem stage_run {n : BitVec 12} (hc : ∀ {r G M} (v : BitVec 64), Inv r G M → Inv r (up G xTmp2 v) M)
    (hb : ∀ {r z}, Inv (r + n.toNat) z.G z.M → pre l z ∧ Inv r (exec l z).G (exec l z).M ∧ (exec l z).G xTmp2 = z.G xTmp2) (hq : l.length = q)
    {last : List (BitVec 32)} (o : At base k z t) (hs : Sub k (stageWords k q n l last)) (hk : k + q + 3 + last.length ≤ 430)
    (hr : z.G xTmp2 = BitVec.ofNat 64 r) (hr' : r < 4096) (I0 : Inv r z.G z.M) :
    Go t (fun u => ∃ z' , Inv (if r < n.toNat then r else r - n.toNat) z'.G z'.M ∧ z'.G xTmp2 = BitVec.ofNat 64 (if r < n.toNat then r else r - n.toNat) ∧
      At base (if r < n.toNat then k + q + 3 + last.length else k + q + 3) z' u) := by
  subst hq
  obtain ⟨s1, s2⟩ := Sub.app hs
  obtain ⟨s2, -⟩ := Sub.app s2
  refine Go.trans (o.code [cmpI xTmp2 n] s1.head ⟨trivial, trivial⟩) fun u1 o1 => ?_
  have cc : (exec [cmpI xTmp2 n] z).F Cond.cc = some (decide (r < n.toNat)) := by
    refine (cc_of _ _).trans ?_
    rw [hr, nat64 hr', imm_toNat]
  refine Go.trans (At.bc o1 (j := k + l.length + 3 + last.length) s1.tail cc ⟨by simp; omega, by omega⟩) fun u2 o2 => ?_
  by_cases h : r < n.toNat
  · simp only [h, decide_true, ↓reduceIte] at o2 ⊢
    exact Go.refl ⟨exec [cmpI xTmp2 n] z, I0, hr, o2⟩
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte] at o2 ⊢
    refine Go.mono (body_run (r := r - n.toNat) hc hb o2 s2 ?_ ?_) fun u3 ⟨z', o3, e, i⟩ => ⟨z', i, e, o3.cast ?_ rfl⟩
    · exact hr.trans (by congr 1; omega)
    · rw [show r - n.toNat + n.toNat = r by omega]; exact I0
    · show k + 1 + 1 + l.length + 1 = _; omega

/-- A loop of rounds of `w` bytes. -/
theorem loop_run {l16 : List I} {w : BitVec 12} (hw : 0 < w.toNat) (hc : ∀ {r G M} (v : BitVec 64), Inv r G M → Inv r (up G xTmp2 v) M)
    (hb : ∀ {r z}, Inv (r + w.toNat) z.G z.M → pre l16 z ∧ Inv r (exec l16 z).G (exec l16 z).M ∧ (exec l16 z).G xTmp2 = z.G xTmp2) (hq : l16.length = q) (hk : k + q + 4 ≤ 430)
    (hs : Sub k (stageWords k q w l16 [encodeB (dist 26 (k + q + 3) k)])) : ∀ (r : Nat) {z : Sy} {t : ArmState}, At base k z t →
    z.G xTmp2 = BitVec.ofNat 64 r → r < 4096 → Inv r z.G z.M →
    Go t (fun u => ∃ z' r', At base (k + q + 4) z' u ∧ r' < w.toNat ∧ z'.G xTmp2 = BitVec.ofNat 64 r' ∧ Inv r' z'.G z'.M) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro z t o hr hr' I0
    have sb : Sub (k + q + 3) [encodeB (dist 26 (k + q + 3) k)] := by
      obtain ⟨-, s⟩ := Sub.app hs
      obtain ⟨-, s⟩ := Sub.app s
      have e : k + [(cmpI xTmp2 w).op, encodeBcond Cond.cc (dist 19 (k + 1) (k + q + 3 + 1))].length + (l16.map I.op ++ [(subI xTmp2 xTmp2 w).op]).length = k + q + 3 := by
        simp [hq]; omega
      rwa [show ([encodeB (dist 26 (k + q + 3) k)] : List (BitVec 32)).length = 1 from rfl, e] at s
    refine Go.trans (stage_run (Inv := Inv) (n := w) hc hb hq o hs hk hr hr' I0) fun u ⟨z', i, e, o'⟩ => ?_
    by_cases h : r < w.toNat
    · simp only [h, ↓reduceIte] at i e o'
      exact Go.refl ⟨z', r, o', h, e, i⟩
    · simp only [h, ↓reduceIte] at i e o'
      exact Go.trans (o'.b sb ⟨by omega, by omega⟩) fun u2 o2 => ih (r - w.toNat) (by omega) o2 e (by omega) i

/-- Where the pieces of `rounds` are. -/
structure Laid (k q16 q : Nat) (l16 : List I) (one : MemWidth → List I) : Prop where
  len16 : l16.length = q16
  len   : ∀ w, (one w).length = q
  fits  : k + q16 + 4 + 4 * (q + 3) ≤ 430
  pair  : Sub k (stageWords k q16 16#12 l16 [encodeB (dist 26 (k + q16 + 3) k)])
  b8    : Sub (k + q16 + 4) (stageWords (k + q16 + 4) q 8#12 (one .b8) [])
  b4    : Sub (k + q16 + 4 + (q + 3)) (stageWords (k + q16 + 4 + (q + 3)) q 4#12 (one .b4) [])
  b2    : Sub (k + q16 + 4 + 2 * (q + 3)) (stageWords (k + q16 + 4 + 2 * (q + 3)) q 2#12 (one .b2) [])
  b1    : Sub (k + q16 + 4 + 3 * (q + 3)) (stageWords (k + q16 + 4 + 3 * (q + 3)) q 1#12 (one .b1) [])

/-- **All rounds.** -/
theorem rounds_run {q16 : Nat} {l16 : List I} {one : MemWidth → List I} (K : Keeps Inv l16 one) (L : Laid k q16 q l16 one) (o : At base k z t)
    (hr : z.G xTmp2 = BitVec.ofNat 64 r) (hr' : r < 4096) (I0 : Inv r z.G z.M) :
    Go t (fun u => ∃ z', At base (k + q16 + 4 + 4 * (q + 3)) z' u ∧ Inv 0 z'.G z'.M) := by
  have fits := L.fits
  have one : ∀ {k' r' : Nat} (w : MemWidth) (n : BitVec 12) {z : Sy} {t : ArmState}, n.toNat = w.bytes.toNat → k' + q + 3 ≤ 430 → Sub k' (stageWords k' q n (one w) []) →
      At base k' z t → z.G xTmp2 = BitVec.ofNat 64 r' → r' < 2 * n.toNat → r' < 4096 → Inv r' z.G z.M →
      Go t (fun u => ∃ z' r'', At base (k' + (q + 3)) z' u ∧ r'' < n.toNat ∧ z'.G xTmp2 = BitVec.ofNat 64 r'' ∧ Inv r'' z'.G z'.M) := by
    intro k' r' w n z t hn hk hs o hr h2 h3 i0
    refine Go.mono (stage_run (Inv := Inv) (n := n) K.count (fun h => K.one w (by rw [hn] at h; exact h)) (L.len w) o hs hk hr h3 i0) fun u ⟨z', i, e, o'⟩ =>
      ⟨z', if r' < n.toNat then r' else r' - n.toNat, o'.cast ?_ rfl, ?_, e, i⟩
    · simp only [List.length_nil]; split <;> omega
    · split <;> omega
  refine Go.trans (loop_run (Inv := Inv) (w := 16#12) (by decide) K.count K.pair L.len16 (by omega) L.pair r o hr hr' I0) fun u1 ⟨z1, r1, o1, h1, e1, i1⟩ => ?_
  refine Go.trans (one .b8 8#12 rfl (by omega) L.b8 o1 e1 h1 (by omega) i1) fun u2 ⟨z2, r2, o2, h2, e2, i2⟩ => ?_
  have h2 : r2 < 8 := h2
  refine Go.trans (one .b4 4#12 rfl (by omega) L.b4 o2 e2 h2 (by omega) i2) fun u3 ⟨z3, r3, o3, h3, e3, i3⟩ => ?_
  have h3 : r3 < 4 := h3
  refine Go.trans (one .b2 2#12 rfl (by omega) L.b2 (o3.cast (by omega) rfl) e3 h3 (by omega) i3) fun u4 ⟨z4, r4, o4, h4, e4, i4⟩ => ?_
  have h4 : r4 < 2 := h4
  refine Go.mono (one .b1 1#12 rfl (by omega) L.b1 (o4.cast (by omega) rfl) e4 h4 (by omega) i4) fun u5 ⟨z5, r5, o5, h5, e5, i5⟩ => ?_
  have h5 : r5 < 1 := h5
  obtain rfl : r5 = 0 := by omega
  exact ⟨z5, o5.cast (by omega) rfl, i5⟩

/-! ## The long loop in front -/

theorem exec_append (l l' : List I) (z : Sy) : exec (l ++ l') z = exec l' (exec l z) := by
  induction l generalizing z with
  | nil => rfl
  | cons x l ih => exact ih _

theorem pre_append (l l' : List I) (z : Sy) : pre (l ++ l') z ↔ pre l z ∧ pre l' (exec l z) := by
  induction l generalizing z with
  | nil => simp [pre, exec]
  | cons x l ih => simp only [List.cons_append, pre, exec, ih, _root_.and_assoc]

/-- Two bodies one after the other. -/
theorem body_append {a b : Nat} {l l' : List I} (h : ∀ {r z}, Inv (r + a) z.G z.M → pre l z ∧ Inv r (exec l z).G (exec l z).M ∧ (exec l z).G xTmp2 = z.G xTmp2)
    (h' : ∀ {r z}, Inv (r + b) z.G z.M → pre l' z ∧ Inv r (exec l' z).G (exec l' z).M ∧ (exec l' z).G xTmp2 = z.G xTmp2) {r : Nat} {z : Sy} (I0 : Inv (r + (a + b)) z.G z.M) :
    pre (l ++ l') z ∧ Inv r (exec (l ++ l') z).G (exec (l ++ l') z).M ∧ (exec (l ++ l') z).G xTmp2 = z.G xTmp2 := by
  obtain ⟨p1, i1, e1⟩ := h (r := r + b) (by rw [show r + b + a = r + (a + b) by omega]; exact I0)
  obtain ⟨p2, i2, e2⟩ := h' i1
  rw [exec_append, pre_append]
  exact ⟨⟨p1, p2⟩, i2, e2.trans e1⟩

def four (l : List I) : List I := l ++ (l ++ (l ++ l))

/-- **All rounds, the long ones first.** -/
theorem long_run {q16 q64 : Nat} {l16 : List I} {one : MemWidth → List I} (K : Keeps Inv l16 one) (h64 : (four l16).length = q64) (hk : k + q64 + 4 ≤ 430)
    (hs : Sub k (stageWords k q64 64#12 (four l16) [encodeB (dist 26 (k + q64 + 3) k)])) (L : Laid (k + q64 + 4) q16 q l16 one) (o : At base k z t)
    (hr : z.G xTmp2 = BitVec.ofNat 64 r) (hr' : r < 4096) (I0 : Inv r z.G z.M) :
    Go t (fun u => ∃ z', At base (k + q64 + 4 + q16 + 4 + 4 * (q + 3)) z' u ∧ Inv 0 z'.G z'.M) := by
  refine Go.trans (loop_run (Inv := Inv) (w := 64#12) (l16 := four l16) (by decide) K.count
    (fun h => body_append (a := 16) (b := 48) K.pair (fun h => body_append (a := 16) (b := 32) K.pair (fun h => body_append (a := 16) (b := 16) K.pair K.pair h) h) h)
    h64 hk hs r o hr hr' I0) fun u ⟨z1, r1, o1, h1, e1, i1⟩ => ?_
  have h1 : r1 < 64 := h1
  exact rounds_run K L o1 e1 (by omega) i1

#trjitt_verify_axioms rounds_run
#trjitt_verify_axioms long_run

end Trjitt.Backend.Arm64MemRoutine
