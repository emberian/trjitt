-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64MemRounds

/-!
# The two copies and the fill

`up_run`, `down_run`, `fill_run`: from the first word of the rounds to the word behind them, memory gets the bytes the source
held when the run began (or the byte of the fill), and only the scratch registers change.
-/

namespace Trjitt.Backend.Arm64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64Cold
open Trjitt.Backend.Arm64HostOracle (add_toNat)

/-- The scratch registers. -/
abbrev clob : List (BitVec 5) := [13#5, 14#5, 15#5, 16#5, 17#5]

/-- The width as an immediate. -/
def wide : MemWidth → BitVec 12 | .b1 => 1#12 | .b2 => 2#12 | .b4 => 4#12 | .b8 => 8#12

theorem wide_toNat (w : MemWidth) : (wide w).toNat = w.bytes.toNat := by cases w <;> rfl
theorem width_le (w : MemWidth) : 0 < w.bytes.toNat ∧ w.bytes.toNat ≤ 8 := by cases w <;> decide

theorem step_up (a : BitVec 64) (p : Nat) (i : BitVec 12) : a + BitVec.ofNat 64 p + BitVec.zeroExtend 64 i = a + BitVec.ofNat 64 (p + i.toNat) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, imm_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem step_down (a : BitVec 64) (p : Nat) (i : BitVec 12) : a + BitVec.ofNat 64 (p + i.toNat) - BitVec.zeroExtend 64 i = a + BitVec.ofNat 64 p := by
  rw [← step_up, BitVec.add_sub_cancel]

theorem no_offset (a : BitVec 64) (x : Nat) : a + BitVec.zeroExtend 64 0#12 <<< x = a := by simp
theorem no_offset7 (a : BitVec 64) : a + BitVec.signExtend 64 0#7 <<< 3 = a := by simp

/-- A loaded value stored again. -/
theorem stored_loaded (w : MemWidth) (x : BitVec (w.bytes.toNat * 8)) : BitVec.setWidth (w.bytes.toNat * 8) (BitVec.setWidth 64 x) = x := by
  have := (width_le w).2
  apply BitVec.eq_of_toNat_eq
  have h := x.isLt
  have h2 : 2 ^ (w.bytes.toNat * 8) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h h2), Nat.mod_eq_of_lt h]

theorem stored_pair (x : BitVec (16 * 8)) : two (extractLsb' 0 64 x) (extractLsb' 64 64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold two
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  by_cases h : j < 64
  · simp [h]
  · simp only [h, decide_false, cond_false, show j - 64 < 64 by omega, decide_true, Bool.true_and]
    rw [show 64 + (j - 64) = j by omega]
    simp

variable {base : Site} {k n r : Nat} {z : Sy} {t : ArmState} {G0 : Regs} {M0 M : Memory} {D S : BitVec 64}

/-- The bytes at `S` when the run began. -/
abbrev bytesAt (M0 : Memory) (S : BitVec 64) : Nat → BitVec 8 := fun i => M0 (S + BitVec.ofNat 64 i)

/-- What a load at `S + p` brings while the run has not come there. -/
theorem fresh {V : Nat → BitVec 8} {lo hi p w : Nat} (h : Done M0 M D V lo hi) (hw : w ≤ 16) (hf : S.toNat + p + w ≤ 2 ^ 64)
    (hs : S.toNat + p + w ≤ D.toNat + lo ∨ D.toNat + hi ≤ S.toNat + p) :
    ∀ i, i < w → (Memory.read_bytes w (S + BitVec.ofNat 64 p) M).extractLsByte i = bytesAt M0 S (p + i) := fun i hi => by
  rw [byte_read (by omega) hi, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.source (by omega) (by omega)

/-! ## Up -/

def up16 : List I := [ldp 15#5 13#5 17#5 0#7, stp 15#5 16#5 17#5 0#7, addI 13#5 13#5 16#12, addI 16#5 16#5 16#12]
def upOne (w : MemWidth) : List I := [ldr 15#5 13#5 w 0#12, strw w 15#5 16#5, addI 13#5 13#5 (wide w), addI 16#5 16#5 (wide w)]

structure Up (G0 : Regs) (M0 : Memory) (D S : BitVec 64) (n r : Nat) (G : Regs) (M : Memory) : Prop where
  le   : r ≤ n
  src  : G 13#5 = S + BitVec.ofNat 64 (n - r)
  dst  : G 16#5 = D + BitVec.ofNat 64 (n - r)
  mem  : Done M0 M D (bytesAt M0 S) 0 (n - r)
  same : Same clob G0 G

theorem up_keeps (hS : S.toNat + n ≤ 2 ^ 64) (hD : D.toNat + n ≤ 2 ^ 64) (hs : D.toNat ≤ S.toNat ∨ S.toNat + n ≤ D.toNat) : Keeps (Up G0 M0 D S n) up16 upOne where
  count v h := ⟨h.le, (up_ne _ _ (by decide)).trans h.src, (up_ne _ _ (by decide)).trans h.dst, h.mem, h.same.up (by decide) v⟩
  pair {r z} h := by
    have hle := h.le
    have e : n - r = n - (r + 16) + 16 := by omega
    refine ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, ⟨by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show z.G 13#5 + zeroExtend 64 16#12 = _
      rw [h.src, step_up, e]; rfl
    · show z.G 16#5 + zeroExtend 64 16#12 = _
      rw [h.dst, step_up, e]; rfl
    · show Done M0 (Memory.write_bytes 16 (z.G 16#5 + signExtend 64 0#7 <<< 3) (two (extractLsb' 0 64 (Memory.read_bytes 16 (z.G 13#5 + signExtend 64 0#7 <<< 3) z.M))
        (extractLsb' 64 64 (Memory.read_bytes 16 (z.G 13#5 + signExtend 64 0#7 <<< 3) z.M))) z.M) D _ 0 (n - r)
      rw [stored_pair, no_offset7, no_offset7, h.src, h.dst, e]
      exact h.mem.above (by omega) (by omega) (by omega) (fresh h.mem (by omega) (by omega) (by omega))
    · exact ((((h.same.up (rd := 15#5) (by decide) _).up (rd := 17#5) (by decide) _).up (rd := 13#5) (by decide) _).up (rd := 16#5) (by decide) _)
    · rfl
  one w {r z} h := by
    have hle := h.le
    obtain ⟨w1, w2⟩ := width_le w
    have e : n - r = n - (r + w.bytes.toNat) + (wide w).toNat := by rw [wide_toNat]; omega
    refine ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, ⟨by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show z.G 13#5 + zeroExtend 64 (wide w) = _
      rw [h.src, step_up, e]
    · show z.G 16#5 + zeroExtend 64 (wide w) = _
      rw [h.dst, step_up, e]
    · show Done M0 (Memory.write_bytes w.bytes.toNat (z.G 16#5) (setWidth (w.bytes.toNat * 8) (setWidth 64 (Memory.read_bytes w.bytes.toNat (z.G 13#5 + zeroExtend 64 0#12 <<< lg w) z.M))) z.M) D _ 0 (n - r)
      rw [stored_loaded, no_offset, h.src, h.dst, e, wide_toNat]
      exact h.mem.above (by omega) (by omega) w1 (fresh h.mem (by omega) (by omega) (by omega))
    · exact (((h.same.up (rd := 15#5) (by decide) _).up (rd := 13#5) (by decide) _).up (rd := 16#5) (by decide) _)
    · rfl

/-! ## Down -/

def down16 : List I := [subI 13#5 13#5 16#12, subI 16#5 16#5 16#12, ldp 15#5 13#5 17#5 0#7, stp 15#5 16#5 17#5 0#7]
def downOne (w : MemWidth) : List I := [subI 13#5 13#5 (wide w), subI 16#5 16#5 (wide w), ldr 15#5 13#5 w 0#12, strw w 15#5 16#5]

structure Down (G0 : Regs) (M0 : Memory) (D S : BitVec 64) (n r : Nat) (G : Regs) (M : Memory) : Prop where
  le   : r ≤ n
  src  : G 13#5 = S + BitVec.ofNat 64 r
  dst  : G 16#5 = D + BitVec.ofNat 64 r
  mem  : Done M0 M D (bytesAt M0 S) r n
  same : Same clob G0 G

theorem down_keeps (hS : S.toNat + n ≤ 2 ^ 64) (hD : D.toNat + n ≤ 2 ^ 64) (hs : S.toNat ≤ D.toNat) : Keeps (Down G0 M0 D S n) down16 downOne where
  count v h := ⟨h.le, (up_ne _ _ (by decide)).trans h.src, (up_ne _ _ (by decide)).trans h.dst, h.mem, h.same.up (by decide) v⟩
  pair {r z} h := by
    have hle := h.le
    have e1 : z.G 13#5 - zeroExtend 64 16#12 = S + BitVec.ofNat 64 r := by rw [h.src]; exact step_down S r 16#12
    have e2 : z.G 16#5 - zeroExtend 64 16#12 = D + BitVec.ofNat 64 r := by rw [h.dst]; exact step_down D r 16#12
    refine ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, ⟨by omega, e1, e2, ?_, ?_⟩, ?_⟩
    · show Done M0 (Memory.write_bytes 16 (z.G 16#5 - zeroExtend 64 16#12 + signExtend 64 0#7 <<< 3)
        (two (extractLsb' 0 64 (Memory.read_bytes 16 (z.G 13#5 - zeroExtend 64 16#12 + signExtend 64 0#7 <<< 3) z.M))
        (extractLsb' 64 64 (Memory.read_bytes 16 (z.G 13#5 - zeroExtend 64 16#12 + signExtend 64 0#7 <<< 3) z.M))) z.M) D _ r n
      rw [stored_pair, no_offset7, no_offset7, e1, e2]
      exact h.mem.below hle hD (by omega) (fresh h.mem (by omega) (by omega) (by omega))
    · exact ((((h.same.up (rd := 13#5) (by decide) _).up (rd := 16#5) (by decide) _).up (rd := 15#5) (by decide) _).up (rd := 17#5) (by decide) _)
    · rfl
  one w {r z} h := by
    have hle := h.le
    obtain ⟨w1, w2⟩ := width_le w
    have e1 : z.G 13#5 - zeroExtend 64 (wide w) = S + BitVec.ofNat 64 r := by rw [h.src, ← wide_toNat]; exact step_down S r (wide w)
    have e2 : z.G 16#5 - zeroExtend 64 (wide w) = D + BitVec.ofNat 64 r := by rw [h.dst, ← wide_toNat]; exact step_down D r (wide w)
    refine ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, ⟨by omega, e1, e2, ?_, ?_⟩, ?_⟩
    · show Done M0 (Memory.write_bytes w.bytes.toNat (z.G 16#5 - zeroExtend 64 (wide w))
        (setWidth (w.bytes.toNat * 8) (setWidth 64 (Memory.read_bytes w.bytes.toNat (z.G 13#5 - zeroExtend 64 (wide w) + zeroExtend 64 0#12 <<< lg w) z.M))) z.M) D _ r n
      rw [stored_loaded, no_offset, e1, e2]
      exact h.mem.below hle hD w1 (fresh h.mem (by omega) (by omega) (by omega))
    · exact (((h.same.up (rd := 13#5) (by decide) _).up (rd := 16#5) (by decide) _).up (rd := 15#5) (by decide) _)
    · rfl

/-! ## Fill -/

def fill16 : List I := [stp 15#5 13#5 15#5 0#7, addI 13#5 13#5 16#12]
def fillOne (w : MemWidth) : List I := [strw w 15#5 13#5, addI 13#5 13#5 (wide w)]

structure Fill (G0 : Regs) (M0 : Memory) (D : BitVec 64) (b : BitVec 8) (n r : Nat) (G : Regs) (M : Memory) : Prop where
  le   : r ≤ n
  dst  : G 13#5 = D + BitVec.ofNat 64 (n - r)
  val  : ∀ i, i < 8 → (G 15#5).extractLsByte i = b
  mem  : Done M0 M D (fun _ => b) 0 (n - r)
  same : Same clob G0 G

theorem fill_keeps {b : BitVec 8} (hD : D.toNat + n ≤ 2 ^ 64) : Keeps (Fill G0 M0 D b n) fill16 fillOne where
  count v h := ⟨h.le, (up_ne _ _ (by decide)).trans h.dst, fun i hi => (congrArg (BitVec.extractLsByte · i) (up_ne _ _ (by decide))).trans (h.val i hi), h.mem, h.same.up (by decide) v⟩
  pair {r z} h := by
    have hle := h.le
    have e : n - r = n - (r + 16) + 16 := by omega
    refine ⟨⟨trivial, trivial, trivial⟩, ⟨by omega, ?_, h.val, ?_, ?_⟩, ?_⟩
    · show z.G 13#5 + zeroExtend 64 16#12 = _
      rw [h.dst, step_up, e]; rfl
    · show Done M0 (Memory.write_bytes 16 (z.G 13#5 + signExtend 64 0#7 <<< 3) (two (z.G 15#5) (z.G 15#5)) z.M) D _ 0 (n - r)
      rw [no_offset7, h.dst, e]
      refine h.mem.above (by omega) (by omega) (by omega) fun i hi => ?_
      by_cases h8 : i < 8
      · rw [← h.val i h8]
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        unfold two
        rw [BitVec.getLsbD_extractLsByte, BitVec.getLsbD_extractLsByte, BitVec.getLsbD_cast, BitVec.getLsbD_append]
        simp [show i * 8 + j < 64 by omega]
      · rw [← h.val (i - 8) (by omega)]
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        unfold two
        rw [BitVec.getLsbD_extractLsByte, BitVec.getLsbD_extractLsByte, BitVec.getLsbD_cast, BitVec.getLsbD_append]
        simp only [show ¬ i * 8 + j < 64 by omega, decide_false, cond_false]
        rw [show i * 8 + j - 64 = (i - 8) * 8 + j by omega]
        simp
    · exact h.same.up (rd := 13#5) (by decide) _
    · rfl
  one w {r z} h := by
    have hle := h.le
    obtain ⟨w1, w2⟩ := width_le w
    have e : n - r = n - (r + w.bytes.toNat) + (wide w).toNat := by rw [wide_toNat]; omega
    refine ⟨⟨trivial, trivial, trivial⟩, ⟨by omega, ?_, h.val, ?_, ?_⟩, ?_⟩
    · show z.G 13#5 + zeroExtend 64 (wide w) = _
      rw [h.dst, step_up, e]
    · show Done M0 (Memory.write_bytes w.bytes.toNat (z.G 13#5) (setWidth (w.bytes.toNat * 8) (z.G 15#5)) z.M) D _ 0 (n - r)
      rw [h.dst, e, wide_toNat]
      refine h.mem.above (by omega) (by omega) w1 fun i hi => ?_
      rw [← h.val i (by omega)]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [BitVec.getLsbD_extractLsByte, BitVec.getLsbD_extractLsByte, BitVec.getLsbD_setWidth]
      simp [show i * 8 + j < w.bytes.toNat * 8 by omega]
    · exact h.same.up (rd := 13#5) (by decide) _
    · rfl

/-! ## The runs -/

/-- **The copy from the front.** -/
theorem up_run (o : At base 42 z t) (h13 : z.G 13#5 = S) (h16 : z.G 16#5 = D) (h14 : z.G 14#5 = BitVec.ofNat 64 n) (hn : n < 4096)
    (hS : S.toNat + n ≤ 2 ^ 64) (hD : D.toNat + n ≤ 2 ^ 64) (hs : D.toNat ≤ S.toNat ∨ S.toNat + n ≤ D.toNat) :
    Go t (fun u => ∃ z', At base 98 z' u ∧ Done z.M z'.M D (bytesAt z.M S) 0 n ∧ Same clob z.G z'.G) := by
  refine Go.mono (long_run (up_keeps (G0 := z.G) (M0 := z.M) hS hD hs) (k := 42) (q64 := 16) (q16 := 4) (q := 4) rfl (by decide) (by decide +kernel)
    ⟨rfl, fun _ => rfl, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ o h14 hn
    ⟨Nat.le_refl _, by rw [h13, Nat.sub_self, BitVec.add_zero], by rw [h16, Nat.sub_self, BitVec.add_zero], by rw [Nat.sub_self]; exact Done.none _ _ _ _, Same.refl _ _⟩)
    fun u ⟨z', o', i⟩ => ⟨z', o', i.mem, i.same⟩

/-- **The copy from the end.** -/
theorem down_run (o : At base 101 z t) (h13 : z.G 13#5 = S + BitVec.ofNat 64 n) (h16 : z.G 16#5 = D + BitVec.ofNat 64 n) (h14 : z.G 14#5 = BitVec.ofNat 64 n) (hn : n < 4096)
    (hS : S.toNat + n ≤ 2 ^ 64) (hD : D.toNat + n ≤ 2 ^ 64) (hs : S.toNat ≤ D.toNat) :
    Go t (fun u => ∃ z', At base 137 z' u ∧ Done z.M z'.M D (bytesAt z.M S) 0 n ∧ Same clob z.G z'.G) := by
  refine Go.mono (rounds_run (down_keeps (G0 := z.G) (M0 := z.M) hS hD hs) (k := 101) (q16 := 4) (q := 4)
    ⟨rfl, fun _ => rfl, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ o h14 hn
    ⟨Nat.le_refl _, h13, h16, Done.none _ _ _ _, Same.refl _ _⟩)
    fun u ⟨z', o', i⟩ => ⟨z', o', i.mem, i.same⟩

/-- **The fill.** -/
theorem fill_run {b : BitVec 8} (o : At base 190 z t) (h13 : z.G 13#5 = D) (h15 : ∀ i, i < 8 → (z.G 15#5).extractLsByte i = b) (h14 : z.G 14#5 = BitVec.ofNat 64 n) (hn : n < 4096)
    (hD : D.toNat + n ≤ 2 ^ 64) : Go t (fun u => ∃ z', At base 228 z' u ∧ Done z.M z'.M D (fun _ => b) 0 n ∧ Same clob z.G z'.G) := by
  refine Go.mono (long_run (fill_keeps (G0 := z.G) (M0 := z.M) hD) (k := 190) (q64 := 8) (q16 := 2) (q := 2) rfl (by decide) (by decide +kernel)
    ⟨rfl, fun _ => rfl, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ o h14 hn
    ⟨Nat.le_refl _, by rw [h13, Nat.sub_self, BitVec.add_zero], h15, by rw [Nat.sub_self]; exact Done.none _ _ _ _, Same.refl _ _⟩)
    fun u ⟨z', o', i⟩ => ⟨z', o', i.mem, i.same⟩

#trjitt_verify_axioms up_run
#trjitt_verify_axioms down_run
#trjitt_verify_axioms fill_run

end Trjitt.Backend.Arm64MemRoutine
