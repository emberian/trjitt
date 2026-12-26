-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.StackAliasFold
import Trjitt.FastByteSlab
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.OpMeta
import Trjitt.Ir.PassBase
import Trjitt.Ir.OperandWf
import Trjitt.Ir.FrameOps
import Trjitt.Ir.TailsWf

/-!
# Block-local affine memory operands

One barrier scan followed by one forward rewrite. An active register denotes the
current value of a distinct architectural root plus a signed displacement. Writes
invalidate both the destination and its reverse dependencies. Direct calls retain
only facts whose two endpoints are saved. The scan and lockstep argument follow
StackAliasFold, including indirect entries, malformed slots and two-slot loads.
-/

set_option autoImplicit false

namespace Trjitt.Ir.BaseOffsetFold

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Ir.StackAliasFold (uint64_add_sextInt64 int32_toInt_ofInt stackAlias_addr_eq)

/-- A flat scalar record. Only active bits are meaningful in the reverse index. -/
structure AliasEnv where
  mask : UInt16 := 0
  d0 : Int32 := 0
  d1 : Int32 := 0
  d2 : Int32 := 0
  d3 : Int32 := 0
  d4 : Int32 := 0
  d5 : Int32 := 0
  d6 : Int32 := 0
  d7 : Int32 := 0
  d8 : Int32 := 0
  d9 : Int32 := 0
  b0 : Reg := 0
  b1 : Reg := 0
  b2 : Reg := 0
  b3 : Reg := 0
  b4 : Reg := 0
  b5 : Reg := 0
  b6 : Reg := 0
  b7 : Reg := 0
  b8 : Reg := 0
  b9 : Reg := 0
  u0 : UInt16 := 0
  u1 : UInt16 := 0
  u2 : UInt16 := 0
  u3 : UInt16 := 0
  u4 : UInt16 := 0
  u5 : UInt16 := 0
  u6 : UInt16 := 0
  u7 : UInt16 := 0
  u8 : UInt16 := 0
  u9 : UInt16 := 0
  u10 : UInt16 := 0

namespace AliasEnv

def empty : AliasEnv := {}

-- Keep the input record available for Lean's reset/reuse optimization.
-- A closed empty record would be shared and force a fresh allocation on write.
@[noinline] private def resetWith (e : AliasEnv) (keep : UInt16) : AliasEnv :=
  { mask := e.mask &&& keep }

@[inline] def reset (e : AliasEnv) : AliasEnv := e.resetWith 0

theorem reset_eq (e : AliasEnv) : e.reset = empty := by
  unfold reset resetWith empty
  have h : e.mask &&& 0 = 0 := by apply UInt16.eq_of_toBitVec_eq; simp
  rw [h]

@[inline] private def bit (r : Reg) : UInt16 := 1 <<< r.toUInt16

@[inline] private def has (m : UInt16) (r : Reg) : Bool := m.toBitVec.getLsbD r.toNat

@[inline] def live (e : AliasEnv) (r : Reg) : Bool :=
  r.toNat < 10 && has e.mask r

@[noinline] def off (e : AliasEnv) : Reg → Int32
  | 0 => e.d0 | 1 => e.d1 | 2 => e.d2 | 3 => e.d3 | 4 => e.d4
  | 5 => e.d5 | 6 => e.d6 | 7 => e.d7 | 8 => e.d8 | 9 => e.d9
  | _ => 0

@[noinline] def root (e : AliasEnv) : Reg → Reg
  | 0 => e.b0 | 1 => e.b1 | 2 => e.b2 | 3 => e.b3 | 4 => e.b4
  | 5 => e.b5 | 6 => e.b6 | 7 => e.b7 | 8 => e.b8 | 9 => e.b9
  | _ => 0

@[noinline] def users (e : AliasEnv) : Reg → UInt16
  | 0 => e.u0 | 1 => e.u1 | 2 => e.u2 | 3 => e.u3 | 4 => e.u4
  | 5 => e.u5 | 6 => e.u6 | 7 => e.u7 | 8 => e.u8 | 9 => e.u9
  | 10 => e.u10
  | _ => 0

@[noinline] private def write (e : AliasEnv) (r b : Reg) (v : Int32) : AliasEnv :=
  match r with
  | 0 => { e with b0 := b, d0 := v }
  | 1 => { e with b1 := b, d1 := v }
  | 2 => { e with b2 := b, d2 := v }
  | 3 => { e with b3 := b, d3 := v }
  | 4 => { e with b4 := b, d4 := v }
  | 5 => { e with b5 := b, d5 := v }
  | 6 => { e with b6 := b, d6 := v }
  | 7 => { e with b7 := b, d7 := v }
  | 8 => { e with b8 := b, d8 := v }
  | 9 => { e with b9 := b, d9 := v }
  | _ => e

@[inline] private def replaceBit (m i : UInt16) (on : Bool) : UInt16 :=
  (m &&& ~~~i) ||| (if on then i else 0)

/-- Rebinding replaces one column in the reverse index. -/
@[noinline] private def record (e : AliasEnv) (r b : Reg) : AliasEnv :=
  let i := bit r
  { e with
    u0 := replaceBit e.u0 i (b == 0)
    u1 := replaceBit e.u1 i (b == 1)
    u2 := replaceBit e.u2 i (b == 2)
    u3 := replaceBit e.u3 i (b == 3)
    u4 := replaceBit e.u4 i (b == 4)
    u5 := replaceBit e.u5 i (b == 5)
    u6 := replaceBit e.u6 i (b == 6)
    u7 := replaceBit e.u7 i (b == 7)
    u8 := replaceBit e.u8 i (b == 8)
    u9 := replaceBit e.u9 i (b == 9)
    u10 := replaceBit e.u10 i (b == 10)
    mask := e.mask ||| i }

@[noinline] def kill (e : AliasEnv) (d : Reg) : AliasEnv :=
  if e.mask == 0 then e
  else { e with mask := e.mask &&& ~~~(bit d ||| e.users d) }

@[noinline] def set (e : AliasEnv) (d b : Reg) (v : Int32) : AliasEnv :=
  let k := e.kill d
  if d.toNat < 10 && b.toNat < 11 && b != d then ((k.write d b v).record d b)
  else k

@[noinline] def killCallerSaved (e : AliasEnv) : AliasEnv :=
  { e with mask := e.mask &&& 0x03C0 &&&
    ~~~(e.u0 ||| e.u1 ||| e.u2 ||| e.u3 ||| e.u4 ||| e.u5) }

@[inline] def move (e : AliasEnv) (d s : Reg) : AliasEnv :=
  if e.live s && e.root s != d then e.set d (e.root s) (e.off s)
  else e.set d s 0

@[inline] def shift (e : AliasEnv) (d : Reg) (delta : Int) : AliasEnv :=
  if e.live d then
    let v := (e.off d).toInt + delta
    if -65536 ≤ v && v ≤ 65536 then e.set d (e.root d) (Int32.ofInt v)
    else e.kill d
  else e.kill d

private theorem has_and (x y : UInt16) (r : Reg) :
    has (x &&& y) r = (has x r && has y r) := by simp [has]

private theorem has_or (x y : UInt16) (r : Reg) :
    has (x ||| y) r = (has x r || has y r) := by simp [has]

private theorem has_zero (r : Reg) : has 0 r = false := by simp [has]

private theorem has_not (x : UInt16) {r : Reg} (hr : r.toNat < 10) :
    has (~~~x) r = !has x r := by
  have h : r.toNat < 16 := by omega
  simp [has, h]

private theorem has_bit {r d : Reg} (hr : r.toNat < 10) (hd : d.toNat < 10) :
    has (bit d) r = (d == r) := by
  have h : ∀ i j : Fin 10, has (bit i.val.toUInt8) j.val.toUInt8 =
    (i.val.toUInt8 == j.val.toUInt8) := by decide
  simpa using h ⟨d.toNat, hd⟩ ⟨r.toNat, hr⟩

private theorem reg_cases {r : Reg} (h : r.toNat < 11) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
    r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by
  have H : ∀ i : Fin 11, let x := i.val.toUInt8
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨
    x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 := by decide
  simpa using H ⟨r.toNat,h⟩

private theorem observe (e : AliasEnv) (d b : Reg) (v : Int32)
    {r : Reg} (hr : r.toNat < 10) (hd : d.toNat < 10) :
    let a := (e.write d b v).record d b
    a.mask = e.mask ||| bit d ∧
    a.root r = (if d = r then b else e.root r) ∧
    a.off r = (if d = r then v else e.off r) := by
  rcases reg_cases (r := d) (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases reg_cases (r := r) (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [write, record, root, off] at *

private theorem index (e : AliasEnv) (d b : Reg) (v : Int32)
    {r x : Reg} (hr : r.toNat < 10) (hd : d.toNat < 10) (hx : x.toNat < 11) :
    has (((e.write d b v).record d b).users x) r =
      (if d = r then b == x else has (e.users x) r) := by
  have hw : (e.write d b v).users x = e.users x := by
    unfold write; split <;> rfl
  have hu : ((e.write d b v).record d b).users x =
      replaceBit ((e.write d b v).users x) (bit d) (b == x) := by
    rcases reg_cases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [hu, hw, replaceBit, has_or, has_and, has_not _ hr, has_bit hr hd]
  by_cases he : d = r
  · subst d; by_cases hb : b = x <;> simp [has_bit hr hr, has_zero, hb, beq_false_of_ne]
  · have hf := beq_false_of_ne he
    by_cases hb : b = x <;> simp [he, hb, has_zero, has_bit hr hd, hf]

@[inline] private def liveFast (e : AliasEnv) (r : Reg) : Bool :=
  r.toNat < 10 && (e.mask &&& bit r) != 0

@[csimp] private theorem live_eq : live = liveFast := by
  funext e r
  unfold live liveFast
  by_cases hr : r.toNat < 10
  · simp only [hr, decide_true, Bool.true_and]
    cases h : has e.mask r with
    | true =>
      have hne : e.mask &&& bit r ≠ 0 := by
        intro he
        have ht := congrArg (fun x => has x r) he
        simp [has_and, has_bit hr hr, h, has_zero] at ht
      simp [hne]
    | false =>
      have hz : e.mask &&& bit r = 0 := by
        apply UInt16.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        by_cases he : i = r.toNat
        · subst i; change has (e.mask &&& bit r) r = has 0 r
          rw [has_and, h, has_zero]; rfl
        · have hne : (bit r).toBitVec.getLsbD i = false := by
            have hb : ∀ d : Fin 10, ∀ j : Fin 16, j.val ≠ d.val →
                (bit d.val.toUInt8).toBitVec.getLsbD j.val = false := by decide
            simpa using hb ⟨r.toNat, hr⟩ ⟨i, hi⟩ he
          simp [hne]
      simp [hz]
  · simp [hr]

#trjitt_verify_axioms live_eq

/-- Each fact names a current root. The reverse index is trusted only for live facts. -/
def Holds (e : AliasEnv) (vm : VmState) : Prop :=
  ∀ r, e.live r = true →
    (e.root r).toNat < 11 ∧ has (e.users (e.root r)) r = true ∧
    vm.getReg r = vm.getReg (e.root r) + sextInt64 (e.off r).toInt

theorem holds_empty (vm : VmState) : empty.Holds vm := by
  intro r h; simp [live, empty, has_zero] at h

theorem holds_of_regs_eq {e : AliasEnv} {vm1 vm2 : VmState}
    (hregs : vm2.regs = vm1.regs) (he : e.Holds vm1) : e.Holds vm2 := by
  intro r hr
  unfold VmState.getReg; rw [hregs]; exact he r hr

theorem holds_kill {e : AliasEnv} {vm : VmState} (d : Reg) (val : UInt64)
    (he : e.Holds vm) : (e.kill d).Holds (vm.setReg d val) := by
  unfold kill; split
  · rename_i hz
    intro r h; simp [live, beq_iff_eq.mp hz, has_zero] at h
  intro r h
  simp only [live, Bool.and_eq_true, decide_eq_true_eq, has_and] at h
  obtain ⟨hr, ha, hn⟩ := h
  rw [has_not _ hr, has_or] at hn
  obtain ⟨hb, hu, hv⟩ := he r (by simp [live, hr, ha])
  have hrd : r ≠ d := by
    intro h; subst d; simp [has_bit hr hr] at hn
  have hbd : e.root r ≠ d := by
    intro h; subst d; simp [hu] at hn
  change (e.root r).toNat < 11 ∧ has (e.users (e.root r)) r = true ∧
    (vm.setReg d val).getReg r = (vm.setReg d val).getReg (e.root r) + sextInt64 (e.off r).toInt
  rw [vmState_getReg_setReg_ne vm d r val hrd, vmState_getReg_setReg_ne vm d _ val hbd]
  exact ⟨hb, hu, hv⟩

theorem holds_set {e : AliasEnv} {vm : VmState} (d b : Reg) (off : Int32) (val : UInt64)
    (hwf : RegsWf vm) (hval : val = vm.getReg b + sextInt64 off.toInt)
    (he : e.Holds vm) : (e.set d b off).Holds (vm.setReg d val) := by
  have hk := holds_kill d val he
  unfold set; dsimp only; split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
    obtain ⟨⟨hd, hb⟩, hn⟩ := hc
    intro r hr
    have hr' : r.toNat < 10 := of_decide_eq_true (Bool.and_eq_true_iff.mp hr).1
    obtain ⟨hm, hroot, hoff⟩ := observe (e.kill d) d b off hr' hd
    rw [hroot, hoff]
    by_cases h : d = r
    · subst r
      rw [ite_eq_left rfl, ite_eq_left rfl, index _ _ _ _ hd hd hb, ite_eq_left rfl,
          vmState_getReg_setReg_ne vm d b val hn,
          vmState_getReg_setReg_self vm d val (Nat.lt_of_lt_of_le hd (Nat.le_trans (by decide) hwf))]
      exact ⟨hb, by simp, hval⟩
    · have hl : (e.kill d).live r = true := by
        simpa [live, hm, has_or, has_bit hr' hd, h] using hr
      obtain ⟨hx, hu, hv⟩ := hk r hl
      rw [ite_eq_right h, ite_eq_right h, index _ _ _ _ hr' hd hx, ite_eq_right h]
      exact ⟨hx, hu, hv⟩
  · exact hk

theorem holds_move {e : AliasEnv} {vm : VmState} (d s : Reg)
    (hwf : RegsWf vm) (he : e.Holds vm) :
    (e.move d s).Holds (vm.setReg d (vm.getReg s)) := by
  unfold move; split
  · rename_i h
    exact holds_set _ _ _ _ hwf (he s (Bool.and_eq_true_iff.mp h).1).2.2 he
  · exact holds_set _ _ _ _ hwf (by change _ = _ + (0 : UInt64); simp) he

theorem holds_shift {e : AliasEnv} {vm : VmState} (d : Reg) (delta : Int)
    (hwf : RegsWf vm) (he : e.Holds vm) :
    (e.shift d delta).Holds (vm.setReg d (vm.getReg d + sextInt64 delta)) := by
  unfold shift; split
  · rename_i h
    dsimp only; split
    · rename_i hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      apply holds_set _ _ _ _ hwf _ he
      rw [(he d h).2.2, uint64_add_sextInt64, int32_toInt_ofInt (by omega) (by omega)]
    · exact holds_kill _ _ he
  · exact holds_kill _ _ he

/-- A return may restore any register file with these five saved values. -/
def HoldsSaved (e : AliasEnv) (fr : CallFrame) : Prop :=
  ∀ vm : VmState, vm.getReg 6 = fr.savedR6 → vm.getReg 7 = fr.savedR7 →
    vm.getReg 8 = fr.savedR8 → vm.getReg 9 = fr.savedR9 → vm.getReg 10 = fr.savedR10 →
    e.Holds vm

theorem holdsSaved_empty (fr : CallFrame) : empty.HoldsSaved fr :=
  fun vm _ _ _ _ _ => holds_empty vm

private theorem high_cases {r : Reg} (lo : 6 ≤ r.toNat) (hi : r.toNat < 11) :
    r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by
  rcases reg_cases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all

theorem holdsSaved_killCallerSaved {e : AliasEnv} {vm : VmState} (he : e.Holds vm) (retPc : Nat) :
    e.killCallerSaved.HoldsSaved
      ⟨vm.getReg 6, vm.getReg 7, vm.getReg 8, vm.getReg 9, vm.getReg 10, retPc⟩ := by
  intro w h6 h7 h8 h9 h10 r h
  have eq : ∀ x : Reg, 6 ≤ x.toNat → x.toNat < 11 → w.getReg x = vm.getReg x := by
    intro x lo hi
    rcases high_cases lo hi with rfl|rfl|rfl|rfl|rfl <;> assumption
  simp only [killCallerSaved, live, Bool.and_eq_true, decide_eq_true_eq, has_and] at h
  obtain ⟨hr, ⟨hm, hs⟩, hn⟩ := h
  have hhi : r.toNat < 11 := by omega
  have hlo : 6 ≤ r.toNat := by
    rcases reg_cases hhi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | decide | exact absurd hs (by decide)
  obtain ⟨hb, hu, hv⟩ := he r (by simp [live, hr, hm])
  have hbl : 6 ≤ (e.root r).toNat := by
    simp only [has_not _ hr, has_or, Bool.not_eq_true', Bool.or_eq_false_iff] at hn
    rcases reg_cases hb with h|h|h|h|h|h|h|h|h|h|h <;>
      rw [h] at hu ⊢ <;> first | decide | simp [users, hn] at hu
  change (e.root r).toNat < 11 ∧ has (e.users (e.root r)) r = true ∧
    w.getReg r = w.getReg (e.root r) + sextInt64 (e.off r).toInt
  rw [eq _ hlo hhi, eq _ hbl hb]
  exact ⟨hb, hu, hv⟩

theorem holds_of_holdsSaved {e : AliasEnv} {vm : VmState} {fr : CallFrame}
    (hwf : RegsWf vm) (hs : e.HoldsSaved fr) (pc : Nat) (frs : Array CallFrame) :
    e.Holds { ((((vm.setReg 6 fr.savedR6).setReg 7 fr.savedR7).setReg 8 fr.savedR8).setReg 9 fr.savedR9).setReg 10 fr.savedR10
              with frames := frs, pc := pc } := by
  generalize hvm6 : vm.setReg 6 fr.savedR6 = vm6
  generalize hvm7 : vm6.setReg 7 fr.savedR7 = vm7
  generalize hvm8 : vm7.setReg 8 fr.savedR8 = vm8
  generalize hvm9 : vm8.setReg 9 fr.savedR9 = vm9
  generalize hvm10 : vm9.setReg 10 fr.savedR10 = vm10
  have hw6 : RegsWf vm6 := hvm6 ▸ setReg_preserves_regsWf vm 6 fr.savedR6 hwf
  have hw7 : RegsWf vm7 := hvm7 ▸ setReg_preserves_regsWf vm6 7 fr.savedR7 hw6
  have hw8 : RegsWf vm8 := hvm8 ▸ setReg_preserves_regsWf vm7 8 fr.savedR8 hw7
  have hw9 : RegsWf vm9 := hvm9 ▸ setReg_preserves_regsWf vm8 9 fr.savedR9 hw8
  apply hs
  · change vm10.getReg 6 = _
    rw [← hvm10, vmState_getReg_setReg_ne vm9 10 6 _ (by decide),
        ← hvm9, vmState_getReg_setReg_ne vm8 9 6 _ (by decide),
        ← hvm8, vmState_getReg_setReg_ne vm7 8 6 _ (by decide),
        ← hvm7, vmState_getReg_setReg_ne vm6 7 6 _ (by decide),
        ← hvm6, vmState_getReg_setReg_self vm 6 _ (Nat.lt_of_lt_of_le (by decide) hwf)]
  · change vm10.getReg 7 = _
    rw [← hvm10, vmState_getReg_setReg_ne vm9 10 7 _ (by decide),
        ← hvm9, vmState_getReg_setReg_ne vm8 9 7 _ (by decide),
        ← hvm8, vmState_getReg_setReg_ne vm7 8 7 _ (by decide),
        ← hvm7, vmState_getReg_setReg_self vm6 7 _ (Nat.lt_of_lt_of_le (by decide) hw6)]
  · change vm10.getReg 8 = _
    rw [← hvm10, vmState_getReg_setReg_ne vm9 10 8 _ (by decide),
        ← hvm9, vmState_getReg_setReg_ne vm8 9 8 _ (by decide),
        ← hvm8, vmState_getReg_setReg_self vm7 8 _ (Nat.lt_of_lt_of_le (by decide) hw7)]
  · change vm10.getReg 9 = _
    rw [← hvm10, vmState_getReg_setReg_ne vm9 10 9 _ (by decide),
        ← hvm9, vmState_getReg_setReg_self vm8 9 _ (Nat.lt_of_lt_of_le (by decide) hw8)]
  · change vm10.getReg 10 = _
    rw [← hvm10, vmState_getReg_setReg_self vm9 10 _ (Nat.lt_of_lt_of_le (by decide) hw9)]

end AliasEnv

/-- Apply the cutoff to the final displacement. A temporary excursion
    can fold again when the address comes back in range. Stack operands
    retain the whole signed 16-bit encoding. -/
@[inline] private def foldBaseOff (env : AliasEnv) (base : Reg) (off : Int16) : Option Int16 :=
  if env.live base then
    let b := env.root base
    let v := (env.off base).toInt + off.toInt
    if b.toNat < 11 && b != base && -32768 ≤ v && v ≤ 32767 &&
       (b == 10 || (-4096 ≤ v && v ≤ 4096)) then some (Int16.ofInt v) else none
  else none

private theorem foldBaseOff_spec {env : AliasEnv} {base : Reg} {off off' : Int16}
    (h : foldBaseOff env base off = some off') :
    env.live base = true ∧ (env.root base).toNat < 11 ∧
    -32768 ≤ (env.off base).toInt + off.toInt ∧ (env.off base).toInt + off.toInt ≤ 32767 ∧
    off' = Int16.ofInt ((env.off base).toInt + off.toInt) := by
  unfold foldBaseOff at h
  split at h
  · rename_i hl
    dsimp only at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hl, hc.1.1.1.1, hc.1.1.2, hc.1.2, (Option.some.inj h).symm⟩
    · cases h
  · cases h

/-- Fallthrough kind 0 drops the output, kind 1 advances one slot, and
    kind 2 carries the result across a two-slot load. -/
@[inline] def stepAliasOp (ver : Version) (allowCallSave : Bool) (env : AliasEnv) (op : IrOpView) :
    Option IrOpView × UInt8 × AliasEnv :=
  match op with
  | .alu64Reg .mov dst src => (none, 1, env.move dst src)
  | .alu64Imm .add dst imm => (none, 1, env.shift dst imm.toInt)
  | .alu64Imm .sub dst imm =>
    (none, 1, if ver.swapSubImm then env.kill dst else env.shift dst (-imm.toInt))
  | .ldx w dst base off =>
    let rew? := (foldBaseOff env base off).map fun off' => .ldx w dst (env.root base) off'
    (rew?, 1, env.kill dst)
  | .stx w base src off =>
    let rew? := (foldBaseOff env base off).map fun off' => .stx w (env.root base) src off'
    (rew?, 1, env)
  | .stImm w base off imm =>
    let rew? := (foldBaseOff env base off).map fun off' => .stImm w (env.root base) off' imm
    (rew?, 1, env)
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _ =>
    (none, 1, env.kill dst)
  | .lddw dst _ =>
    (none, 2, env.kill dst)
  | .frameBump _ =>
    (none, 1, env.reset)
  | .fastFrameStoreReg _ _ _ | .fastFrameStoreImm _ _ _
  | .fastWinStoreReg _ _ _ _ _ _ | .fastWinStoreImm _ _ _ _ _ _
  | .checkedWindow _ _ _ _ _ | .nop _ =>
    (none, 1, env)
  | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _ =>
    (none, 1, env)
  | .callImm _ =>
    if allowCallSave then (none, 1, env.killCallerSaved)
    else (none, 0, env)
  | .callSyscall _ | .callReg _ | .ja _ | .exit | .empty
  | .fusedCmpBranch _ _ _ _ _ _ _ _ _ | .macroOp _ _ _ _ _ _ _ _ _ _ =>
    (none, 0, env)

@[inline] private def nextAliasPair (kind : UInt8) (outEnv e1 : AliasEnv) : AliasEnv × AliasEnv :=
  (if kind == 1 then outEnv else e1,
   if kind == 2 then outEnv else AliasEnv.empty)

@[noinline] private def mark (bs : BitSet) (q : Nat) : BitSet := bs.set q

@[inline] private def emptyTail (op : IrOpView) : Bool :=
  match op with | .empty => true | _ => false

private theorem emptyTail_eq (op : IrOpView) : emptyTail op = (op == .empty) := by
  cases op <;> rfl

/-- Mark direct targets, including call targets. Only a direct call with
    no indirect entry can preserve saved facts at its return address. -/
private def scanBarriersLoop (p : PackedIrProg) :
    Nat → Nat → BitSet → Bool → Bool → BitSet × Bool × Bool
  | 0, _, bs, hcr, hmac => (bs, hcr, hmac)
  | rem + 1, q, bs, hcr, hmac =>
    match p.getSlot q with
    | .ja off =>
      scanBarriersLoop p rem (q + 1) (mark bs (jumpTargetPc q off)) hcr hmac
    | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
      scanBarriersLoop p rem (q + 1) (mark bs (jumpTargetPc q off)) hcr hmac
    | .callImm tgt =>
      scanBarriersLoop p rem (q + 1) (mark bs tgt.toNat) hcr hmac
    | .callSyscall _ =>
      scanBarriersLoop p rem (q + 1) (mark bs (q + 1)) hcr hmac
    | .callReg _ =>
      scanBarriersLoop p rem (q + 1) (mark bs (q + 1)) true hmac
    | .lddw _ _ =>
      let bs' := if emptyTail (p.getSlot (q + 1)) then bs else mark bs (q + 2)
      scanBarriersLoop p rem (q + 1) bs' hcr hmac
    | .fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
      scanBarriersLoop p rem (q + 1) (mark (mark bs (jumpTargetPc (q + 1) brOff)) (q + 2)) hcr hmac
    | .macroOp _ _ _ _ _ _ _ _ _ _ =>
      scanBarriersLoop p rem (q + 1) bs hcr true
    | _ =>
      scanBarriersLoop p rem (q + 1) bs hcr hmac

private def buildBarriers (p : PackedIrProg) : BitSet × Bool × Bool :=
  scanBarriersLoop p p.numSlots 0 (((BitSet.empty p.numSlots).set 0).set p.entryPc) false false

@[inline] private def isEntryBarrier (p : PackedIrProg) (barr : BitSet) (hasCallReg : Bool) (pc : Nat) : Bool :=
  barr.test pc || (hasCallReg && (p.isLeader pc || (decide (0 < pc) && rawTextIsCallOpcode p (pc - 1))))

private def foldBaseOffsetLoop (p : PackedIrProg) (barr : BitSet) (hasCallReg : Bool) :
    Nat → Nat → AliasEnv → AliasEnv → PackedIrProg → PackedIrProg
  | 0, _, _, _, acc => acc
  | rem + 1, pc, e0, e1, acc =>
    let cur := if isEntryBarrier p barr hasCallReg pc then AliasEnv.empty else e0
    let (rew?, kind, outEnv) := stepAliasOp p.version (!hasCallReg) cur (p.getSlot pc)
    let acc' := match rew? with
      | some op' => acc.setSlot pc op'
      | none     => acc
    let (nextE0, nextE1) := nextAliasPair kind outEnv e1
    foldBaseOffsetLoop p barr hasCallReg rem (pc + 1) nextE0 nextE1 acc'

/-- Keep just the output slab in the recursive accumulator, with the input
    program borrowed throughout. The two environments move between adjacent
    slots, so a two-slot load need not allocate a saved copy. -/
@[inline] private def storeFold (s : ByteArray) (pc : Nat) (op : IrOpView) : ByteArray :=
  let base := 16 * pc
  if base + 16 ≤ s.size then
    let (lo, hi) := op.encodeSlot
    let s1 := writeU64LE s base lo
    writeU64LE s1 (base + 8) hi
  else s

@[inline] private def rewrite (e : AliasEnv) (op : IrOpView) (pc : Nat) (s : ByteArray) : ByteArray :=
  match op with
  | .ldx w dst base off =>
    match foldBaseOff e base off with
    | some v => storeFold s pc (.ldx w dst (e.root base) v)
    | none => s
  | .stx w base src off =>
    match foldBaseOff e base off with
    | some v => storeFold s pc (.stx w (e.root base) src v)
    | none => s
  | .stImm w base off imm =>
    match foldBaseOff e base off with
    | some v => storeFold s pc (.stImm w (e.root base) v imm)
    | none => s
  | _ => s

@[noinline] private def rewriteAt (p : PackedIrProg) (e : AliasEnv) (pc : Nat) (s : ByteArray) : ByteArray :=
  rewrite e (p.getSlot pc) pc s

/-- Only a two-slot instruction can populate the deferred environment.
    Keep the empty scratch record untouched on ordinary fallthroughs. -/
private def fastLoop (p : PackedIrProg) (barr : BitSet) (hcr : Bool) :
    Nat → Nat → AliasEnv → AliasEnv → Bool → ByteArray → ByteArray
  | 0, _, _, _, _, acc => acc
  | rem + 1, pc, e0, e1, pending, acc =>
    let cur := if isEntryBarrier p barr hcr pc then e0.reset else e0
    let acc' := if cur.mask == 0 then acc else rewriteAt p cur pc acc
    let (_, k, out) := stepAliasOp p.version (!hcr) cur (p.getSlot pc)
    if k == 1 then fastLoop p barr hcr rem (pc + 1) out (if pending then e1.reset else e1) false acc'
    else if k == 2 then fastLoop p barr hcr rem (pc + 1) e1 out true acc'
    else fastLoop p barr hcr rem (pc + 1) e1 out.reset false acc'

private def applyRew (acc : PackedIrProg) (pc : Nat) (o : Option IrOpView) : PackedIrProg :=
  match o with
  | some op => acc.setSlot pc op
  | none => acc

private theorem storeFold_eq (acc : PackedIrProg) (pc : Nat) (op : IrOpView) :
    acc.setSlot pc op = { acc with slots := storeFold acc.slots pc op } := by
  unfold PackedIrProg.setSlot storeFold
  dsimp only
  split <;> rfl

private theorem rewrite_eq (v : Version) (allow : Bool) (e : AliasEnv) (op : IrOpView)
    (pc : Nat) (acc : PackedIrProg) :
    applyRew acc pc (stepAliasOp v allow e op).1 =
    { acc with slots := if e.mask == 0 then acc.slots else rewrite e op pc acc.slots } := by
  have hm : ∀ r o x, foldBaseOff e r o = some x → (e.mask == 0) = false := by
    intro r o x hx
    have hl := (foldBaseOff_spec hx).1
    cases hz : e.mask == 0 with
    | false => rfl
    | true => simp [AliasEnv.live, beq_iff_eq.mp hz, AliasEnv.has_zero] at hl
  cases op with
  | ldx w dst base off | stx w base dst off | stImm w base off _ =>
    simp only [stepAliasOp, rewrite]
    cases h : foldBaseOff e base off with
    | none => simp [applyRew]
    | some x => simp [applyRew, hm _ _ _ h, storeFold_eq]
  | alu64Reg a _ _ | alu64Imm a _ _ =>
    cases a <;> simp [stepAliasOp, rewrite, applyRew]
  | callImm _ => cases allow <;> simp [stepAliasOp, rewrite, applyRew]
  | _ => simp [stepAliasOp, rewrite, applyRew]

private def fastFold (p : PackedIrProg) (barr : BitSet) (hcr : Bool) (fuel pc : Nat)
    (e0 e1 : AliasEnv) (acc : PackedIrProg) : PackedIrProg :=
  { acc with slots := fastLoop p barr hcr fuel pc e0 e1 true acc.slots }

@[csimp] private theorem foldBaseOffsetLoop_eq : foldBaseOffsetLoop = fastFold := by
  funext p barr hcr fuel pc e0 e1 acc
  suffices aux : ∀ flag : Bool, (flag = false → e1 = AliasEnv.empty) →
      foldBaseOffsetLoop p barr hcr fuel pc e0 e1 acc =
      { acc with slots := fastLoop p barr hcr fuel pc e0 e1 flag acc.slots } from
    aux true (by simp)
  intro flag hf
  induction fuel generalizing pc e0 e1 acc flag with
  | zero => rfl
  | succ n ih =>
    let cur := if isEntryBarrier p barr hcr pc then AliasEnv.empty else e0
    let t := stepAliasOp p.version (!hcr) cur (p.getSlot pc)
    change foldBaseOffsetLoop p barr hcr n (pc + 1)
      (nextAliasPair t.2.1 t.2.2 e1).1 (nextAliasPair t.2.1 t.2.2 e1).2
      (applyRew acc pc t.1) = _
    have hs : (if flag then AliasEnv.empty else e1) = AliasEnv.empty := by
      cases flag
      · exact hf rfl
      · rfl
    rw [ih _ _ _ _ (t.2.1 == 2) (by intro h; simp [nextAliasPair, h])]
    conv => rhs; rw [fastLoop]
    have hr := rewrite_eq p.version (!hcr) cur (p.getSlot pc) pc acc
    change applyRew acc pc t.1 = _ at hr
    rw [hr]
    simp only [rewriteAt, AliasEnv.reset_eq, nextAliasPair, hs]
    have shiftPair (k : UInt8) (out : AliasEnv) (s : ByteArray) :
        fastLoop p barr hcr n (pc + 1) (if k == 1 then out else e1)
          (if k == 2 then out else AliasEnv.empty) (k == 2) s =
        (if k == 1 then fastLoop p barr hcr n (pc + 1) out AliasEnv.empty false s
         else if k == 2 then fastLoop p barr hcr n (pc + 1) e1 out true s
         else fastLoop p barr hcr n (pc + 1) e1 AliasEnv.empty false s) := by
      by_cases h : k = 1
      · simp [h]
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]
        cases hk : k == 2 <;> rfl
    exact congrArg (fun s => { acc with slots := s }) (shiftPair t.2.1 t.2.2
      (if cur.mask == 0 then acc.slots else rewrite cur (p.getSlot pc) pc acc.slots))

#trjitt_verify_axioms foldBaseOffsetLoop_eq

def runBaseOffsetFold (p : PackedIrProg) : PackedIrProg :=
  if p.slots.size == 16 * p.numSlots then
    let (barr, hasCallReg, hasMacro) := buildBarriers p
    if hasMacro then p
    else foldBaseOffsetLoop p barr hasCallReg p.numSlots 0 AliasEnv.empty AliasEnv.empty p
  else p

/-! ## 4. Per-Slot Relation, Header, `OperandWf`, `FrameOpOk`, & `Fresh` Preservation -/

/-- Exact 1-slot relation of `BaseOffsetFold`: every rewritten slot is an `ldx`/`stx`/`stImm`
    rebased onto a valid root with a folded signed 16-bit displacement. -/
inductive BaseOffsetSlotRel : IrOpView → IrOpView → Prop
  | refl (op : IrOpView) : BaseOffsetSlotRel op op
  | ldx (w : MemWidth) (dst base : Reg) (off off' : Int16) (b : Reg) : b.toNat < 11 →
      BaseOffsetSlotRel (.ldx w dst b off') (.ldx w dst base off)
  | stx (w : MemWidth) (base src : Reg) (off off' : Int16) (b : Reg) : b.toNat < 11 →
      BaseOffsetSlotRel (.stx w b src off') (.stx w base src off)
  | stImm (w : MemWidth) (base : Reg) (off off' : Int16) (imm : Int32) (b : Reg) : b.toNat < 11 →
      BaseOffsetSlotRel (.stImm w b off' imm) (.stImm w base off imm)

private def aliasStateAt (p : PackedIrProg) (barr : BitSet) (hasCallReg : Bool) :
    Nat → AliasEnv × AliasEnv
  | 0 => (AliasEnv.empty, AliasEnv.empty)
  | pc + 1 =>
    let (e0, e1) := aliasStateAt p barr hasCallReg pc
    let cur := if isEntryBarrier p barr hasCallReg pc then AliasEnv.empty else e0
    let (_, kind, outEnv) := stepAliasOp p.version (!hasCallReg) cur (p.getSlot pc)
    nextAliasPair kind outEnv e1

private def aliasCurEnv (p : PackedIrProg) (barr : BitSet) (hasCallReg : Bool) (pc : Nat) : AliasEnv :=
  if isEntryBarrier p barr hasCallReg pc then AliasEnv.empty
  else (aliasStateAt p barr hasCallReg pc).1

private theorem stepAliasOp_rewrite_spec (ver : Version) (acs : Bool) (env : AliasEnv)
    (op op' : IrOpView) (h : (stepAliasOp ver acs env op).1 = some op') :
    op'.WellFormed ∧
    ((∃ w dst base off off', op = .ldx w dst base off ∧ foldBaseOff env base off = some off' ∧ op' = .ldx w dst (env.root base) off') ∨
     (∃ w base src off off', op = .stx w base src off ∧ foldBaseOff env base off = some off' ∧ op' = .stx w (env.root base) src off') ∨
     (∃ w base off imm off', op = .stImm w base off imm ∧ foldBaseOff env base off = some off' ∧ op' = .stImm w (env.root base) off' imm)) := by
  unfold stepAliasOp at h
  cases op with
  | ldx w dst base off =>
    dsimp only at h
    cases hf : foldBaseOff env base off with
    | none => rw [hf] at h; cases h
    | some off' =>
      rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact ⟨trivial, .inl ⟨w, dst, base, off, off', rfl, hf, rfl⟩⟩
  | stx w base src off =>
    dsimp only at h
    cases hf : foldBaseOff env base off with
    | none => rw [hf] at h; cases h
    | some off' =>
      rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact ⟨trivial, .inr (.inl ⟨w, base, src, off, off', rfl, hf, rfl⟩)⟩
  | stImm w base off imm =>
    dsimp only at h
    cases hf : foldBaseOff env base off with
    | none => rw [hf] at h; cases h
    | some off' =>
      rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact ⟨trivial, .inr (.inr ⟨w, base, off, imm, off', rfl, hf, rfl⟩)⟩
  | alu64Reg aop _ _ =>
    cases aop <;> dsimp only at h <;> (repeat' split at h) <;> cases h
  | alu64Imm aop _ _ =>
    cases aop <;> dsimp only at h <;> (repeat' split at h) <;> cases h
  | callImm _ =>
    dsimp only at h; split at h <;> cases h
  | _ => cases h

private theorem foldBaseOffsetLoop_hdr (p : PackedIrProg) (barr : BitSet) (hcr : Bool) :
    ∀ rem pc e0 e1 acc, ProgHeaderEq acc p →
      ProgHeaderEq (foldBaseOffsetLoop p barr hcr rem pc e0 e1 acc) p
  | 0, _, _, _, _, hhdr => hhdr
  | rem + 1, pc, e0, e1, acc, hhdr => by
    unfold foldBaseOffsetLoop
    apply foldBaseOffsetLoop_hdr p barr hcr rem (pc + 1)
    dsimp only; split
    · exact hhdr.setSlot pc _
    · exact hhdr

theorem runBaseOffsetFold_hdr (p : PackedIrProg) : ProgHeaderEq (runBaseOffsetFold p) p := by
  unfold runBaseOffsetFold
  split
  · dsimp only; split
    · exact ProgHeaderEq.refl p
    · exact foldBaseOffsetLoop_hdr p _ _ p.numSlots 0 _ _ p (ProgHeaderEq.refl p)
  · exact ProgHeaderEq.refl p

private theorem foldBaseOffsetLoop_getSlot (p : PackedIrProg) (barr : BitSet) (hcr : Bool)
    (hsz : p.slots.size = 16 * p.numSlots) :
    ∀ rem pc e0 e1 acc q,
      pc + rem ≤ p.numSlots →
      acc.slots.size = p.slots.size →
      (e0, e1) = aliasStateAt p barr hcr pc →
      (foldBaseOffsetLoop p barr hcr rem pc e0 e1 acc).getSlot q =
        if pc ≤ q ∧ q < pc + rem then
          ((stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr q) (p.getSlot q)).1).getD (acc.getSlot q)
        else acc.getSlot q
  | 0, pc, _, _, acc, q, _, _, _ => by
    unfold foldBaseOffsetLoop
    rw [ite_eq_right (by omega)]
  | rem + 1, pc, e0, e1, acc, q, hbound, haccSz, hst => by
    unfold foldBaseOffsetLoop
    have he0 : e0 = (aliasStateAt p barr hcr pc).1 := congrArg Prod.fst hst
    have hcur : (if isEntryBarrier p barr hcr pc then AliasEnv.empty else e0) =
        aliasCurEnv p barr hcr pc := by
      unfold aliasCurEnv; rw [he0]
    let s := stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr pc) (p.getSlot pc)
    let acc' := match s.1 with | some op' => acc.setSlot pc op' | none => acc
    have haccSz' : acc'.slots.size = p.slots.size := by
      dsimp only [acc']; split <;> simp [haccSz]
    have hst' : nextAliasPair s.2.1 s.2.2 e1 = aliasStateAt p barr hcr (pc + 1) := by
      unfold aliasStateAt; rw [← hst]; dsimp only [s]; simp only [← hcur]
    have hloopEq :
        (foldBaseOffsetLoop p barr hcr rem (pc + 1) (nextAliasPair s.2.1 s.2.2 e1).1 (nextAliasPair s.2.1 s.2.2 e1).2 acc').getSlot q =
          if pc + 1 ≤ q ∧ q < pc + 1 + rem then
            ((stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr q) (p.getSlot q)).1).getD (acc'.getSlot q)
          else acc'.getSlot q :=
      foldBaseOffsetLoop_getSlot p barr hcr hsz rem (pc + 1) _ _ acc' q (by omega) haccSz' hst'
    dsimp only; rw [hcur]
    change (foldBaseOffsetLoop p barr hcr rem (pc + 1) (nextAliasPair s.2.1 s.2.2 e1).1 (nextAliasPair s.2.1 s.2.2 e1).2 acc').getSlot q = _
    rw [hloopEq]
    by_cases hqpc : q = pc
    · subst hqpc
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      dsimp only [acc', s]
      cases hs : (stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr q) (p.getSlot q)).1 with
      | none => rfl
      | some op' =>
        dsimp only
        have hwf := (stepAliasOp_rewrite_spec _ _ _ _ _ hs).1
        exact PackedIrProg.getSlot_setSlot_self acc q op' (by omega) hwf
    · have haccEq : acc'.getSlot q = acc.getSlot q := by
        dsimp only [acc']; split
        · exact PackedIrProg.getSlot_setSlot_ne acc pc q _ (Ne.symm hqpc)
        · rfl
      rw [haccEq]
      by_cases hr : pc + 1 ≤ q ∧ q < pc + 1 + rem
      · rw [ite_eq_left hr, ite_eq_left (by omega)]
      · rw [ite_eq_right hr, ite_eq_right (by omega)]

theorem runBaseOffsetFold_slotRel (p : PackedIrProg) (q : Nat) :
    BaseOffsetSlotRel ((runBaseOffsetFold p).getSlot q) (p.getSlot q) := by
  unfold runBaseOffsetFold
  split
  · rename_i hszB
    have hsz : p.slots.size = 16 * p.numSlots := beq_iff_eq.mp hszB
    cases hbar : buildBarriers p with
    | mk barr rest =>
      rcases rest with ⟨hcr, hmac⟩
      cases hmac with
      | true => exact .refl _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [foldBaseOffsetLoop_getSlot p barr hcr hsz p.numSlots 0 _ _ p q (by omega) rfl rfl]
        split
        · cases hs : (stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr q) (p.getSlot q)).1 with
          | none => exact .refl _
          | some op' =>
            dsimp only [Option.getD]
            rcases (stepAliasOp_rewrite_spec _ _ _ _ _ hs).2 with
              ⟨w, dst, base, off, off', hop, hf, rfl⟩ |
              ⟨w, base, src, off, off', hop, hf, rfl⟩ |
              ⟨w, base, off, imm, off', hop, hf, rfl⟩
            · rw [hop]; exact .ldx w dst base off off' _ (foldBaseOff_spec hf).2.1
            · rw [hop]; exact .stx w base src off off' _ (foldBaseOff_spec hf).2.1
            · rw [hop]; exact .stImm w base off off' imm _ (foldBaseOff_spec hf).2.1
        · exact .refl _
  · exact .refl _

/-! ## 5. Barrier Scanner Invariant & Operational Semantics Soundness -/

private theorem scanBarriersLoop_mono (p : PackedIrProg) :
    ∀ rem q (bs : BitSet) hcr hmac,
      (∀ i, bs.test i = true → (scanBarriersLoop p rem q bs hcr hmac).1.test i = true) ∧
      (hcr = true → (scanBarriersLoop p rem q bs hcr hmac).2.1 = true) ∧
      (hmac = true → (scanBarriersLoop p rem q bs hcr hmac).2.2 = true)
  | 0, _, _, _, _ => ⟨fun _ h => h, fun h => h, fun h => h⟩
  | rem + 1, q, bs, hcr, hmac => by
    unfold scanBarriersLoop; simp only [mark, emptyTail_eq]
    cases p.getSlot q with
    | ja off =>
      have ih := scanBarriersLoop_mono p rem (q + 1) (bs.set (jumpTargetPc q off)) hcr hmac
      exact ⟨fun i hi => ih.1 i (BitSet.test_set_mono _ _ _ hi), ih.2.1, ih.2.2⟩
    | jcc64Imm _ _ off _ | jcc64Reg _ _ _ off | jcc32Imm _ _ off _ | jcc32Reg _ _ _ off =>
      have ih := scanBarriersLoop_mono p rem (q + 1) (bs.set (jumpTargetPc q off)) hcr hmac
      exact ⟨fun i hi => ih.1 i (BitSet.test_set_mono _ _ _ hi), ih.2.1, ih.2.2⟩
    | callImm tgt =>
      have ih := scanBarriersLoop_mono p rem (q + 1) (bs.set tgt.toNat) hcr hmac
      exact ⟨fun i hi => ih.1 i (BitSet.test_set_mono _ _ _ hi), ih.2.1, ih.2.2⟩
    | callSyscall _ =>
      have ih := scanBarriersLoop_mono p rem (q + 1) (bs.set (q + 1)) hcr hmac
      exact ⟨fun i hi => ih.1 i (BitSet.test_set_mono _ _ _ hi), ih.2.1, ih.2.2⟩
    | callReg _ =>
      have ih := scanBarriersLoop_mono p rem (q + 1) (bs.set (q + 1)) true hmac
      exact ⟨fun i hi => ih.1 i (BitSet.test_set_mono _ _ _ hi), fun _ => ih.2.1 rfl, ih.2.2⟩
    | lddw _ _ =>
      have ih := scanBarriersLoop_mono p rem (q + 1) (if p.getSlot (q + 1) == .empty then bs else bs.set (q + 2)) hcr hmac
      refine ⟨fun i hi => ih.1 i ?_, ih.2.1, ih.2.2⟩
      split
      · exact hi
      · exact BitSet.test_set_mono _ _ _ hi
    | fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
      have ih := scanBarriersLoop_mono p rem (q + 1) ((bs.set (jumpTargetPc (q + 1) brOff)).set (q + 2)) hcr hmac
      exact ⟨fun i hi => ih.1 i (BitSet.test_set_mono _ _ _ (BitSet.test_set_mono _ _ _ hi)), ih.2.1, ih.2.2⟩
    | macroOp _ _ _ _ _ _ _ _ _ _ =>
      have ih := scanBarriersLoop_mono p rem (q + 1) bs hcr true
      exact ⟨ih.1, ih.2.1, fun _ => ih.2.2 rfl⟩
    | _ =>
      exact scanBarriersLoop_mono p rem (q + 1) bs hcr hmac

private theorem scanBarriersLoop_at (p : PackedIrProg) :
    ∀ rem q (bs : BitSet) hcr hmac pc,
      bs.bytes.size = (p.numSlots + 7) / 8 →
      q ≤ pc → pc < q + rem →
      let res := scanBarriersLoop p rem q bs hcr hmac
      (∀ off, p.getSlot pc = .ja off → jumpTargetPc pc off < p.numSlots → res.1.test (jumpTargetPc pc off) = true) ∧
      (∀ c d off i, p.getSlot pc = .jcc64Imm c d off i → jumpTargetPc pc off < p.numSlots → res.1.test (jumpTargetPc pc off) = true) ∧
      (∀ c d s off, p.getSlot pc = .jcc64Reg c d s off → jumpTargetPc pc off < p.numSlots → res.1.test (jumpTargetPc pc off) = true) ∧
      (∀ c d off i, p.getSlot pc = .jcc32Imm c d off i → jumpTargetPc pc off < p.numSlots → res.1.test (jumpTargetPc pc off) = true) ∧
      (∀ c d s off, p.getSlot pc = .jcc32Reg c d s off → jumpTargetPc pc off < p.numSlots → res.1.test (jumpTargetPc pc off) = true) ∧
      (∀ tgt, p.getSlot pc = .callImm tgt → tgt.toNat < p.numSlots → res.1.test tgt.toNat = true) ∧
      (∀ h, p.getSlot pc = .callSyscall h → pc + 1 < p.numSlots → res.1.test (pc + 1) = true) ∧
      (∀ r, p.getSlot pc = .callReg r → res.2.1 = true ∧ (pc + 1 < p.numSlots → res.1.test (pc + 1) = true)) ∧
      (∀ d i, p.getSlot pc = .lddw d i → (p.getSlot (pc + 1) == .empty) = false → pc + 2 < p.numSlots → res.1.test (pc + 2) = true) ∧
      (∀ b1 b2 op c d s o i1 i2, p.getSlot pc = .fusedCmpBranch b1 b2 op c d s o i1 i2 →
        (jumpTargetPc (pc + 1) o < p.numSlots → res.1.test (jumpTargetPc (pc + 1) o) = true) ∧
        (pc + 2 < p.numSlots → res.1.test (pc + 2) = true)) ∧
      (∀ k sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot pc = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1 → res.2.2 = true)
  | 0, _, _, _, _, _, _, h1, h2 => by omega
  | rem + 1, q, bs, hcr, hmac, pc, hsz, h1, h2 => by
    have hin : ∀ x, x < p.numSlots → x / 8 < bs.bytes.size := fun x hx => by rw [hsz]; omega
    by_cases hqp : pc = q
    · subst hqp
      dsimp only; unfold scanBarriersLoop; simp only [mark, emptyTail_eq]
      have hm := scanBarriersLoop_mono p rem (pc + 1)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro off hop hlt; rw [hop]; exact (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))
      · intro c d off i hop hlt; rw [hop]; exact (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))
      · intro c d s off hop hlt; rw [hop]; exact (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))
      · intro c d off i hop hlt; rw [hop]; exact (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))
      · intro c d s off hop hlt; rw [hop]; exact (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))
      · intro tgt hop hlt; rw [hop]; exact (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))
      · intro h hop hlt; rw [hop]; exact (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))
      · intro r hop; rw [hop]
        exact ⟨(hm _ _ _).2.1 rfl, fun hlt => (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))⟩
      · intro d i hop hne hlt; rw [hop]; dsimp only
        rw [ite_eq_right (by rw [hne]; decide)]
        exact (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))
      · intro b1 b2 op c d s o i1 i2 hop; rw [hop]
        exact ⟨fun hlt => (hm _ _ _).1 _ (BitSet.test_set_mono _ _ _ (BitSet.test_set_self _ _ (hin _ hlt))),
               fun hlt => (hm _ _ _).1 _ (BitSet.test_set_self _ _ (by rw [BitSet.size_set]; exact hin _ hlt))⟩
      · intro k sp ct ca r0 r1 r2 r3 a0 a1 hop; rw [hop]; exact (hm _ _ _).2.2 rfl
    · dsimp only; unfold scanBarriersLoop; simp only [mark, emptyTail_eq]
      cases p.getSlot q with
      | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _
      | callImm _ | callSyscall _ | callReg _ =>
        exact scanBarriersLoop_at p rem (q + 1) _ _ _ pc (by rw [BitSet.size_set]; exact hsz) (by omega) (by omega)
      | lddw _ _ =>
        refine scanBarriersLoop_at p rem (q + 1) _ _ _ pc ?_ (by omega) (by omega)
        split
        · exact hsz
        · rw [BitSet.size_set]; exact hsz
      | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
        exact scanBarriersLoop_at p rem (q + 1) _ _ _ pc (by rw [BitSet.size_set, BitSet.size_set]; exact hsz) (by omega) (by omega)
      | _ =>
        exact scanBarriersLoop_at p rem (q + 1) _ _ _ pc hsz (by omega) (by omega)

private theorem buildBarriers_entry (p : PackedIrProg) (he : p.entryPc < p.numSlots) :
    (buildBarriers p).1.test p.entryPc = true := by
  unfold buildBarriers
  apply (scanBarriersLoop_mono p p.numSlots 0 _ false false).1
  apply BitSet.test_set_self
  rw [BitSet.size_set, BitSet.size_empty]; omega

private theorem aliasCurEnv_of_barrier (p : PackedIrProg) (barr : BitSet) (hcr : Bool) (pc : Nat)
    (h : isEntryBarrier p barr hcr pc = true) :
    aliasCurEnv p barr hcr pc = AliasEnv.empty := by
  unfold aliasCurEnv; simp [h]

private theorem irOpView_eq_empty_of_beq {op : IrOpView} (h : (op == .empty) = true) : op = .empty := by
  cases op <;> first | rfl | cases h

private theorem baseOffsetSlotRel_empty_eq {op' op : IrOpView} (h : BaseOffsetSlotRel op' op) :
    (op' == .empty) = (op == .empty) := by
  cases h <;> rfl

private theorem array_push_get!_lt_sa {α : Type} [Inhabited α] (a : Array α) (v : α) (i : Nat)
    (hi : i < a.size) : (a.push v)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by rw [Array.size_push]; omega), Array.getElem_push_lt hi, getElem!_pos _ i hi]

private theorem array_push_get!_eq_sa {α : Type} [Inhabited α] (a : Array α) (v : α) :
    (a.push v)[a.size]! = v := by
  rw [getElem!_pos _ a.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]

private theorem array_pop_get!_sa {α : Type} [Inhabited α] (a : Array α) (i : Nat) (hi : i < a.size - 1) :
    a.pop[i]! = a[i]! := by
  have hi' : i < a.pop.size := by rw [Array.size_pop]; exact hi
  rw [getElem!_pos a.pop i hi', getElem!_pos a i (by omega), Array.getElem_pop]

private theorem decodeAtWithMode_call_rawOpcode_sa (ver : Version) (rawText : ByteArray)
    (pc : Nat) (perm : Bool) (insn : Insn)
    (hdec : decodeAtWithMode ver rawText pc perm = .ok insn)
    (hcall : (∃ tgt, insn = .callImm tgt) ∨ (∃ r, insn = .callReg r)) :
    8 * pc < rawText.size ∧
      (rawText.get! (8 * pc) = 0x85 ∨ rawText.get! (8 * pc) = 0x8d) := by
  unfold decodeAtWithMode at hdec
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hdec
  cases hr : readRawWord rawText pc with
  | none => rw [hr] at hdec; cases hdec
  | some w =>
    rw [hr] at hdec; unfold readRawWord at hr; dsimp only at hr
    split at hr
    · rename_i hle
      injection hr with hw
      have hoff : 8 * pc < rawText.size := by omega
      have hopc : rawText.get! (8 * pc) = w.opc := by
        have hcomm : pc * 8 = 8 * pc := Nat.mul_comm pc 8
        rw [← hw]; dsimp only; rw [hcomm]
      refine ⟨hoff, ?_⟩
      rw [hopc]; dsimp only at hdec
      split at hdec
      all_goals first
        | (left; assumption)
        | (right; assumption)
        | (rcases hcall with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (repeat (first | split at hdec | cases hdec)))
    · cases hr

private theorem stepOpView_ofInsn_cold_step_sa (p : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (insn : Insn) {st st' : PackedIrState} (hwf : RegsWf st.vm) :
    (stepOpView p sys (IrOpView.ofInsn insn) st true = .cont st' →
      st'.coldMidBlock = !p.isLeader st'.vm.pc ∧
      (st'.vm.frames = st.vm.frames ∨
       (0 < st.vm.frames.size ∧ st'.vm.frames = st.vm.frames.pop) ∨
       (((∃ tgt, insn = .callImm tgt) ∨ (∃ r, insn = .callReg r)) ∧
        ∃ f, f.returnPc = st.vm.pc + 1 ∧ st'.vm.frames = st.vm.frames.push f))) ∧
    (∀ e sv, stepOpView p sys (IrOpView.ofInsn insn) st true = .contSpan e st' sv → False) := by
  cases insn with
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | endian _ _ | lddw _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | ldx _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | stx _ _ _ _ | stImm _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp, Or.inl rfl⟩
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.clearWins], Or.inl rfl⟩
  | callImm tgt =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inr ⟨Or.inl ⟨tgt, rfl⟩, _, rfl, rfl⟩)⟩
  | callSyscall hash =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
    | halt _ _ => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | cont vm' =>
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      have hfr := (hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hwf hs).2.2
      exact ⟨by simp [PackedIrState.clearWins], Or.inl hfr⟩
  | callReg r =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inr ⟨Or.inr ⟨r, rfl⟩, _, rfl, rfl⟩)⟩
  | exit =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · rename_i hpos
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inl ⟨hpos, rfl⟩)⟩
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩

private theorem stepAliasOp_transfer_sound (p : PackedIrProg) (sys : SyscallHandler)
    (barr : BitSet) (hcr : Bool) (hresEq : buildBarriers p = (barr, hcr, false))
    (pc : Nat) (hpcLt : pc < p.numSlots) (st : PackedIrState) (hpc : st.vm.pc = pc)
    (hwf : RegsWf st.vm) (hcur : (aliasCurEnv p barr hcr pc).Holds st.vm)
    (hni : ∀ t, p.getSlot pc ≠ .callImm t) (hns : ∀ h, p.getSlot pc ≠ .callSyscall h)
    (hnr : ∀ r, p.getSlot pc ≠ .callReg r) (hnx : p.getSlot pc ≠ .exit) :
    (∀ st', stepOpView p sys (p.getSlot pc) { st with coldMidBlock := false } false = .cont st' →
      st'.vm.pc < p.numSlots → (aliasCurEnv p barr hcr st'.vm.pc).Holds st'.vm) ∧
    (∀ e st' sv, stepOpView p sys (p.getSlot pc) { st with coldMidBlock := false } false = .contSpan e st' sv →
      st'.vm.pc < p.numSlots → (aliasCurEnv p barr hcr st'.vm.pc).Holds st'.vm) := by
  have hAt := scanBarriersLoop_at p p.numSlots 0
    (((BitSet.empty p.numSlots).set 0).set p.entryPc) false false pc
    (by simp [BitSet.size_set]) (Nat.zero_le pc) (by omega)
  unfold buildBarriers at hresEq
  rw [hresEq] at hAt; dsimp only at hAt
  let cur := aliasCurEnv p barr hcr pc
  change cur.Holds st.vm at hcur
  have hcur1 : cur.Holds { st.vm with cu := st.vm.cu - 1 } := AliasEnv.holds_of_regs_eq rfl hcur
  have hnext1 : ∀ (outE : AliasEnv) (vm' : VmState),
      (stepAliasOp p.version (!hcr) cur (p.getSlot pc)).2 = (1, outE) →
      outE.Holds vm' →
      (aliasCurEnv p barr hcr (pc + 1)).Holds vm' := by
    intro outE vm' hpair houtH
    unfold aliasCurEnv aliasStateAt
    by_cases hb : isEntryBarrier p barr hcr (pc + 1) = true
    · simp [hb, AliasEnv.holds_empty]
    · have hbF : isEntryBarrier p barr hcr (pc + 1) = false := Bool.eq_false_iff.mpr hb
      simp only [hbF, Bool.false_eq_true, ↓reduceIte]
      change (let (e0, e1) := aliasStateAt p barr hcr pc
              let cur0 := if isEntryBarrier p barr hcr pc then AliasEnv.empty else e0
              let s := stepAliasOp p.version (!hcr) cur0 (p.getSlot pc)
              (nextAliasPair s.2.1 s.2.2 e1).1).Holds vm'
      have hcur0 : (if isEntryBarrier p barr hcr pc then AliasEnv.empty else (aliasStateAt p barr hcr pc).1) = cur := rfl
      dsimp only; rw [hcur0, hpair]; exact houtH
  have hbarrTrue : ∀ (q : Nat) (vm' : VmState), barr.test q = true → (aliasCurEnv p barr hcr q).Holds vm' := by
    intro q vm' hb
    rw [aliasCurEnv_of_barrier p barr hcr q (by unfold isEntryBarrier; simp [hb])]
    exact AliasEnv.holds_empty vm'
  have hkillStep : ∀ (dst : Reg) (val : UInt64),
      (stepAliasOp p.version (!hcr) cur (p.getSlot pc)).2 = (1, cur.kill dst) →
      (aliasCurEnv p barr hcr (pc + 1)).Holds
        ((({ st with vm := { st.vm with cu := st.vm.cu - 1 }, coldMidBlock := false }).setReg dst val (pc + 1)).vm) := by
    intro dst val hpair
    exact hnext1 (cur.kill dst) _ hpair
      (AliasEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst val) rfl
        (AliasEnv.holds_kill dst val hcur1))
  cases hop : p.getSlot pc with
  | empty => exact ⟨fun _ h => by simp [stepOpView] at h, fun _ _ _ h => by simp [stepOpView] at h⟩
  | callImm t => exact absurd hop (hni t)
  | callSyscall h => exact absurd hop (hns h)
  | callReg r => exact absurd hop (hnr r)
  | exit => exact absurd hop hnx
  | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 => exact absurd (hAt.2.2.2.2.2.2.2.2.2.2 k sp ct ca r0 r1 r2 r3 a0 a1 hop) (by decide)
  | fusedCmpBranch b1 b2 op c d s o i1 i2 =>
    refine ⟨fun _ h => ?_, fun e st' sv h hlt' => ?_⟩
    · simp only [stepOpView] at h; split at h; · cases h
      split at h; · cases h
      cases h
    · simp only [stepOpView, IrOpView.slotSpan, hpc] at h
      split at h; · cases h
      split at h; · cases h
      injection h with _ hst' _; subst hst'
      have hfb := hAt.2.2.2.2.2.2.2.2.2.1 b1 b2 op c d s o i1 i2 hop
      dsimp only [PackedIrState.clearWins] at hlt' ⊢
      rw [hpc] at hlt' ⊢
      revert hlt'; split <;> split <;> intro hlt'
      · exact hbarrTrue _ _ (hfb.1 hlt')
      · exact hbarrTrue _ _ (hfb.2 hlt')
      · exact hbarrTrue _ _ (hfb.1 hlt')
      · exact hbarrTrue _ _ (hfb.2 hlt')
  | ja off =>
    refine ⟨fun st' h hlt' => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, PackedIrState.clearWins, hpc] at h; injection h with h; subst h
    exact hbarrTrue _ _ (hAt.1 off hop hlt')
  | jcc64Imm c d off i =>
    refine ⟨fun st' h hlt' => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, hpc] at h; injection h with h; subst h
    dsimp only at hlt' ⊢; revert hlt'; split <;> intro hlt'
    · exact hbarrTrue _ _ (hAt.2.1 c d off i hop hlt')
    · exact hnext1 cur _ (by simp [stepAliasOp, hop]) hcur1
  | jcc64Reg c d s off =>
    refine ⟨fun st' h hlt' => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, hpc] at h; injection h with h; subst h
    dsimp only at hlt' ⊢; revert hlt'; split <;> intro hlt'
    · exact hbarrTrue _ _ (hAt.2.2.1 c d s off hop hlt')
    · exact hnext1 cur _ (by simp [stepAliasOp, hop]) hcur1
  | jcc32Imm c d off i =>
    refine ⟨fun st' h hlt' => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, hpc] at h; injection h with h; subst h
    dsimp only at hlt' ⊢; revert hlt'; split <;> intro hlt'
    · exact hbarrTrue _ _ (hAt.2.2.2.1 c d off i hop hlt')
    · exact hnext1 cur _ (by simp [stepAliasOp, hop]) hcur1
  | jcc32Reg c d s off =>
    refine ⟨fun st' h hlt' => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, hpc] at h; injection h with h; subst h
    dsimp only at hlt' ⊢; revert hlt'; split <;> intro hlt'
    · exact hbarrTrue _ _ (hAt.2.2.2.2.1 c d s off hop hlt')
    · exact hnext1 cur _ (by simp [stepAliasOp, hop]) hcur1
  | alu64Reg aop dst src =>
    refine ⟨fun st' h _ => ?_, fun _ _ _ h => by simp only [stepOpView] at h; split at h <;> cases h⟩
    simp only [stepOpView, IrOpView.slotSpan, hpc] at h
    split at h; · cases h
    rename_i val hev
    injection h with h; subst h
    cases aop with
    | mov =>
      have hvalEq : val = ({ st.vm with cu := st.vm.cu - 1 }).getReg src := by
        simp only [evalAlu64, Option.some.injEq] at hev; exact hev.symm
      subst hvalEq
      exact hnext1 (cur.move dst src) _ (by simp [stepAliasOp, hop])
        (AliasEnv.holds_of_regs_eq (vm1 := ({ st.vm with cu := st.vm.cu - 1 }).setReg dst (st.vm.getReg src)) rfl
          (AliasEnv.holds_move dst src hwf hcur1))
    | _ => exact hkillStep dst val (by simp [stepAliasOp, hop])
  | alu64Imm aop dst imm =>
    refine ⟨fun st' h _ => ?_, fun _ _ _ h => by simp only [stepOpView] at h; split at h <;> cases h⟩
    simp only [stepOpView, IrOpView.slotSpan, hpc] at h
    split at h; · cases h
    rename_i val hev
    injection h with h; subst h
    cases aop with
    | add =>
      have hvalEq : val = ({ st.vm with cu := st.vm.cu - 1 }).getReg dst + sext32To64 imm := by
        simp only [evalAlu64, Option.some.injEq] at hev; exact hev.symm
      subst hvalEq
      exact hnext1 (cur.shift dst imm.toInt) _ (by simp [stepAliasOp, hop])
        (AliasEnv.holds_of_regs_eq (vm1 := ({ st.vm with cu := st.vm.cu - 1 }).setReg dst
          (st.vm.getReg dst + sextInt64 imm.toInt)) rfl (AliasEnv.holds_shift dst imm.toInt hwf hcur1))
    | sub =>
      cases hsw : p.version.swapSubImm with
      | false =>
        have hvalEq : val = st.vm.getReg dst + sextInt64 (-imm.toInt) := by
          simp only [evalAlu64, hsw, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hev
          rw [← hev]
          apply UInt64.eq_of_toBitVec_eq
          change (st.vm.getReg dst).toBitVec - BitVec.ofInt 64 imm.toInt =
            (st.vm.getReg dst).toBitVec + BitVec.ofInt 64 (-imm.toInt)
          rw [BitVec.sub_eq_add_neg, BitVec.ofInt_neg]
        subst hvalEq
        exact hnext1 (cur.shift dst (-imm.toInt)) _ (by simp [stepAliasOp, hop, hsw])
          (AliasEnv.holds_of_regs_eq (vm1 := ({ st.vm with cu := st.vm.cu - 1 }).setReg dst
            (st.vm.getReg dst + sextInt64 (-imm.toInt))) rfl
            (AliasEnv.holds_shift dst (-imm.toInt) hwf hcur1))
      | true => exact hkillStep dst val (by simp [stepAliasOp, hop, hsw])
    | _ => exact hkillStep dst val (by simp [stepAliasOp, hop])
  | alu32Imm _ dst _ | alu32Reg _ dst _ | ldx _ dst _ _ | fastFrameLoad _ dst _ | fastWinLoad _ _ dst _ _ _ =>
    refine ⟨fun st' h _ => ?_, fun _ _ _ h => by simp only [stepOpView] at h; split at h <;> cases h⟩
    simp only [stepOpView, IrOpView.slotSpan, hpc] at h
    split at h; · cases h
    injection h with h; subst h
    exact hkillStep dst _ (by simp [stepAliasOp, hop])
  | endian _ dst =>
    refine ⟨fun st' h _ => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, IrOpView.slotSpan, hpc] at h
    injection h with h; subst h
    exact hkillStep dst _ (by simp [stepAliasOp, hop])
  | frameBump _ =>
    refine ⟨fun st' h _ => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, IrOpView.slotSpan, hpc] at h
    injection h with h; subst h
    exact hnext1 AliasEnv.empty _ (by simp [stepAliasOp, hop, AliasEnv.reset_eq]) (AliasEnv.holds_empty _)
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    refine ⟨fun st' h _ => ?_, fun _ _ _ h => by simp only [stepOpView] at h; split at h <;> cases h⟩
    simp only [stepOpView, IrOpView.slotSpan, hpc] at h
    split at h; · cases h
    injection h with h; subst h
    exact hnext1 cur _ (by simp [stepAliasOp, hop]) hcur1
  | checkedWindow _ _ _ _ _ =>
    refine ⟨fun st' h _ => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, IrOpView.slotSpan, hpc] at h
    injection h with h; subst h
    unfold PackedIrState.setWin; split
    · exact hnext1 cur _ (by simp [stepAliasOp, hop]) hcur1
    · split
      · exact hnext1 cur _ (by simp [stepAliasOp, hop]) hcur1
      · exact hnext1 cur _ (by simp [stepAliasOp, hop]) hcur1
  | nop _ =>
    refine ⟨fun st' h _ => ?_, fun e st' sv h _ => ?_⟩
    · simp only [stepOpView, stepMacroFixed, stepMacroCond, IrOpView.slotSpan] at h
      rw [hpc] at h
      split at h; · split at h <;> cases h
      split at h; rotate_left; · cases h
      injection h with h; subst h
      exact hnext1 cur _ (by simp [stepAliasOp, hop]) (AliasEnv.holds_of_regs_eq (vm1 := st.vm) rfl hcur)
    · simp only [stepOpView, stepMacroFixed, stepMacroCond, IrOpView.slotSpan] at h
      rw [hpc] at h
      split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h
      exact hnext1 cur _ (by simp [stepAliasOp, hop]) (AliasEnv.holds_of_regs_eq (vm1 := st.vm) rfl hcur)
  | lddw dst imm64 =>
    refine ⟨fun st' h hlt' => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, IrOpView.slotSpan, hpc] at h
    injection h with h; subst h
    change (aliasCurEnv p barr hcr (pc + 2)).Holds _
    by_cases hb2 : isEntryBarrier p barr hcr (pc + 2) = true
    · rw [aliasCurEnv_of_barrier p barr hcr (pc + 2) hb2]; exact AliasEnv.holds_empty _
    · by_cases hemp1 : (p.getSlot (pc + 1) == .empty) = true
      · have hop1 : p.getSlot (pc + 1) = .empty := irOpView_eq_empty_of_beq hemp1
        have hb2F : isEntryBarrier p barr hcr (pc + 2) = false := Bool.eq_false_iff.mpr hb2
        unfold aliasCurEnv
        simp only [hb2F, Bool.false_eq_true, ↓reduceIte]
        unfold aliasStateAt
        simp only [hop1, stepAliasOp, nextAliasPair]
        have h0ne1 : ((0 : UInt8) == 1) = false := rfl
        have h2eq2 : ((2 : UInt8) == 2) = true := rfl
        rw [h0ne1]; simp only [Bool.false_eq_true, ↓reduceIte]
        unfold aliasStateAt
        have hcur0 : (if isEntryBarrier p barr hcr pc then AliasEnv.empty else (aliasStateAt p barr hcr pc).1) = cur := rfl
        rw [hop]; dsimp only [stepAliasOp, nextAliasPair]; rw [hcur0, h2eq2]; simp only [↓reduceIte]
        exact AliasEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst imm64) rfl
          (AliasEnv.holds_kill dst imm64 hcur1)
      · have hemp1F : (p.getSlot (pc + 1) == .empty) = false := Bool.eq_false_iff.mpr hemp1
        exact hbarrTrue (pc + 2) _ (hAt.2.2.2.2.2.2.2.2.1 dst imm64 hop hemp1F hlt')

private theorem stepAliasOp_kind_eq_two (ver : Version) (acs : Bool) (env : AliasEnv) (op : IrOpView)
    (h : (stepAliasOp ver acs env op).2.1 = 2) : ∃ d imm, op = .lddw d imm := by
  cases op with
  | lddw d imm => exact ⟨d, imm, rfl⟩
  | alu64Reg aop _ _ => cases aop <;> unfold stepAliasOp at h <;> dsimp only at h <;> (repeat' split at h) <;> cases h
  | alu64Imm aop _ _ => cases aop <;> unfold stepAliasOp at h <;> dsimp only at h <;> (repeat' split at h) <;> cases h
  | callImm _ => unfold stepAliasOp at h; dsimp only at h; split at h <;> cases h
  | _ => unfold stepAliasOp at h; cases h

set_option maxHeartbeats 400000 in
/-- **Operational Semantics Soundness (`runBaseOffsetFold_sound`):**
    Lockstep `OutcomeObsEq` (bit-exact `VmState`, registers, memory, PC, CU, and frames)
    across all sBPF versions `v0..v3`, all `SyscallPcWf` handlers, all `fuel`, and all `EntryState`. -/
theorem runBaseOffsetFold_sound (p : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (fuel : Nat) (vm : VmState) (hentry : EntryState p vm) :
    OutcomeObsEq (packedSemantics.runFuel (runBaseOffsetFold p) sys fuel vm)
                 (packedSemantics.runFuel p sys fuel vm) := by
  unfold runBaseOffsetFold
  by_cases hszB : (p.slots.size == 16 * p.numSlots) = true
  · rw [ite_eq_left hszB]
    have hsz : p.slots.size = 16 * p.numSlots := beq_iff_eq.mp hszB
    cases hbar : buildBarriers p with
    | mk barr rest =>
      rcases rest with ⟨hcr, hmac⟩
      cases hmac with
      | true => exact OutcomeObsEq.refl _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        generalize hp'Eq : foldBaseOffsetLoop p barr hcr p.numSlots 0 AliasEnv.empty AliasEnv.empty p = p'
        have hhdr : ProgHeaderEq p' p := by
          rw [← hp'Eq]; exact foldBaseOffsetLoop_hdr p barr hcr p.numSlots 0 _ _ p (ProgHeaderEq.refl p)
        have hgetP' : ∀ q < p.numSlots,
            p'.getSlot q = ((stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr q) (p.getSlot q)).1).getD (p.getSlot q) := fun q hq => by
          rw [← hp'Eq, foldBaseOffsetLoop_getSlot p barr hcr hsz p.numSlots 0 _ _ p q (by omega) rfl rfl]
          rw [ite_eq_left (by omega)]
        have hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty) := fun q => by
          by_cases hq : q < p.numSlots
          · rw [hgetP' q hq]
            cases hs : (stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr q) (p.getSlot q)).1 with
            | none => rfl
            | some op' =>
              dsimp only [Option.getD]
              rcases (stepAliasOp_rewrite_spec _ _ _ _ _ hs).2 with
                ⟨_, _, _, _, _, hop, _, rfl⟩ | ⟨_, _, _, _, _, hop, _, rfl⟩ | ⟨_, _, _, _, _, hop, _, rfl⟩ <;>
                rw [hop] <;> rfl
          · unfold PackedIrProg.getSlot PackedIrProg.getSlotRaw
            rw [hhdr.slotsSz_eq, ite_eq_right (by omega), ite_eq_right (by omega)]
        have hAtAll : ∀ q < p.numSlots,
            (∀ tgt, p.getSlot q = .callImm tgt → tgt.toNat < p.numSlots → barr.test tgt.toNat = true) ∧
            (∀ h, p.getSlot q = .callSyscall h → q + 1 < p.numSlots → barr.test (q + 1) = true) ∧
            (∀ r, p.getSlot q = .callReg r → hcr = true ∧ (q + 1 < p.numSlots → barr.test (q + 1) = true)) ∧
            (∀ k sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot q ≠ .macroOp k sp ct ca r0 r1 r2 r3 a0 a1) := fun q hq => by
          have hA := scanBarriersLoop_at p p.numSlots 0
            (((BitSet.empty p.numSlots).set 0).set p.entryPc) false false q
            (by simp [BitSet.size_set]) (Nat.zero_le q) (by omega)
          have hbar' := hbar; unfold buildBarriers at hbar'
          rw [hbar'] at hA; dsimp only at hA
          exact ⟨hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1,
                 fun k sp ct ca r0 r1 r2 r3 a0 a1 hop => absurd (hA.2.2.2.2.2.2.2.2.2.2 k sp ct ca r0 r1 r2 r3 a0 a1 hop) (by decide)⟩
        let R : PackedIrState → PackedIrState → Prop := fun st1 st2 =>
          st1 = st2 ∧
          RegsWf st2.vm ∧
          (st2.coldMidBlock = false → st2.vm.pc < p.numSlots →
            (aliasCurEnv p barr hcr st2.vm.pc).Holds st2.vm) ∧
          (st2.coldMidBlock = true → hcr = true) ∧
          (∀ i, i < st2.vm.frames.size → st2.vm.frames[i]!.returnPc < p.numSlots →
            (aliasCurEnv p barr hcr st2.vm.frames[i]!.returnPc).HoldsSaved st2.vm.frames[i]!)
        apply runFuel_obsEq_of_stepRel R (fun _ _ h => congrArg PackedIrState.vm h.1)
        · intro st st2 ⟨hstEq, hregs, hholds, hcrImp, hframes⟩
          subst hstEq
          unfold stepPackedIr
          rw [hhdr.numSlots_eq, hhdr.isLeader_eq, hemp, hhdr.version_eq, hhdr.rawText_eq]
          split; · exact ⟨rfl, rfl⟩
          split; · exact ⟨rfl, rfl⟩
          rename_i hcu hpcGe
          have hpcLt : st.vm.pc < p.numSlots := by omega
          split
          · rename_i hcoldCond
            have hcoldT : st.coldMidBlock = true := (Bool.and_eq_true _ _ |>.mp hcoldCond).1
            have hcrT : hcr = true := hcrImp hcoldT
            split; · exact ⟨rfl, rfl⟩
            cases hdec : decodeAtWithMode p.version p.rawText st.vm.pc p.version.staticSyscalls with
            | error _ => exact ⟨rfl, rfl⟩
            | ok insn =>
              have hcongr : stepOpView p' sys (IrOpView.ofInsn insn) st true =
                  stepOpView p sys (IrOpView.ofInsn insn) st true :=
                stepOpView_congr_prog p' p sys (IrOpView.ofInsn insn) st true hhdr hemp
                  (fun ⟨_, _, _, _, _, _, _, _, _, _, hmac⟩ => by cases insn <;> cases hmac)
              dsimp only; rw [hcongr]
              cases hres : stepOpView p sys (IrOpView.ofInsn insn) st true with
              | halt c v => exact ⟨rfl, rfl⟩
              | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan e st' sv =>
                exact False.elim ((stepOpView_ofInsn_cold_step_sa p sys hsys insn hregs).2 e sv hres)
              | cont st' =>
                obtain ⟨hcold', hfrCase⟩ := (stepOpView_ofInsn_cold_step_sa p sys hsys insn hregs).1 hres
                have hreg' := (stepOpView_preserves_regsWf p sys hsys (IrOpView.ofInsn insn) true hregs).1 hres
                refine ⟨rfl, hreg', fun hcF _ => ?_, fun _ => hcrT, fun i hi hretLt => ?_⟩
                · have hlead : p.isLeader st'.vm.pc = true := by
                    rw [hcF] at hcold'
                    cases hl : p.isLeader st'.vm.pc
                    · rw [hl] at hcold'; cases hcold'
                    · rfl
                  rw [aliasCurEnv_of_barrier p barr hcr st'.vm.pc (by unfold isEntryBarrier; simp [hcrT, hlead])]
                  exact AliasEnv.holds_empty _
                · rcases hfrCase with hfeq | ⟨_, hfpop⟩ | ⟨hcall, fr, hfret, hfpush⟩
                  · rw [hfeq] at hi hretLt ⊢; exact hframes i hi hretLt
                  · rw [hfpop, Array.size_pop] at hi
                    rw [hfpop, array_pop_get!_sa _ i hi] at hretLt ⊢
                    exact hframes i (by omega) hretLt
                  · rw [hfpush, Array.size_push] at hi
                    by_cases hilt : i < st.vm.frames.size
                    · rw [hfpush, array_push_get!_lt_sa _ _ i hilt] at hretLt ⊢
                      exact hframes i hilt hretLt
                    · have hieq : i = st.vm.frames.size := by omega
                      subst hieq
                      rw [hfpush, array_push_get!_eq_sa, hfret] at hretLt ⊢
                      have hraw := decodeAtWithMode_call_rawOpcode_sa p.version p.rawText st.vm.pc p.version.staticSyscalls insn hdec hcall
                      have hrawB : rawTextIsCallOpcode p st.vm.pc = true := by
                        unfold rawTextIsCallOpcode
                        simp only [hraw.1, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]; exact hraw.2
                      have hbarrRet : isEntryBarrier p barr hcr (st.vm.pc + 1) = true := by
                        unfold isEntryBarrier
                        simp [hcrT, hrawB]
                      rw [aliasCurEnv_of_barrier p barr hcr (st.vm.pc + 1) hbarrRet]
                      exact AliasEnv.holdsSaved_empty _
          · rename_i hnotCold
            let st0 : PackedIrState := { st with coldMidBlock := false }
            have hholds0 : (aliasCurEnv p barr hcr st.vm.pc).Holds st.vm := by
              cases hc : st.coldMidBlock with
              | false => exact hholds hc hpcLt
              | true =>
                have hlead : p.isLeader st.vm.pc = true := by
                  cases hl : p.isLeader st.vm.pc
                  · exfalso; apply hnotCold; simp [hc, hl]
                  · rfl
                rw [aliasCurEnv_of_barrier p barr hcr st.vm.pc (by unfold isEntryBarrier; simp [hcrImp hc, hlead])]
                exact AliasEnv.holds_empty _
            have hstepEq : stepOpView p' sys (p'.getSlot st.vm.pc) st0 false =
                stepOpView p sys (p.getSlot st.vm.pc) st0 false := by
              rw [hgetP' st.vm.pc hpcLt]
              cases hs : (stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr st.vm.pc) (p.getSlot st.vm.pc)).1 with
              | none =>
                exact stepOpView_congr_prog p' p sys (p.getSlot st.vm.pc) st0 false hhdr hemp
                  (fun ⟨k, sp, ct, ca, r0, r1, r2, r3, a0, a1, hm⟩ =>
                    absurd hm ((hAtAll st.vm.pc hpcLt).2.2.2 k sp ct ca r0 r1 r2 r3 a0 a1))
              | some op' =>
                dsimp only [Option.getD]
                rcases (stepAliasOp_rewrite_spec _ _ _ _ _ hs).2 with
                  ⟨w, dst, base, off, off', hop, hfb, rfl⟩ |
                  ⟨w, base, src, off, off', hop, hfb, rfl⟩ |
                  ⟨w, base, off, imm, off', hop, hfb, rfl⟩
                · obtain ⟨hg, _, hlo, hhi, rfl⟩ := foldBaseOff_spec hfb
                  have haddr : ({ st0.vm with cu := st0.vm.cu - 1 }).getReg base + sextInt64 off.toInt =
                      ({ st0.vm with cu := st0.vm.cu - 1 }).getReg ((aliasCurEnv p barr hcr st.vm.pc).root base) + sextInt64 (Int16.ofInt (((aliasCurEnv p barr hcr st.vm.pc).off base).toInt + off.toInt)).toInt := by
                    change st.vm.getReg base + _ = st.vm.getReg ((aliasCurEnv p barr hcr st.vm.pc).root base) + _
                    rw [(hholds0 base hg).2.2, stackAlias_addr_eq _ _ _ hlo hhi]
                  rw [hop]; simp only [stepOpView, hhdr.cfg_eq, hhdr.isLeader_eq, IrOpView.slotSpan, haddr]
                · obtain ⟨hg, _, hlo, hhi, rfl⟩ := foldBaseOff_spec hfb
                  have haddr : ({ st0.vm with cu := st0.vm.cu - 1 }).getReg base + sextInt64 off.toInt =
                      ({ st0.vm with cu := st0.vm.cu - 1 }).getReg ((aliasCurEnv p barr hcr st.vm.pc).root base) + sextInt64 (Int16.ofInt (((aliasCurEnv p barr hcr st.vm.pc).off base).toInt + off.toInt)).toInt := by
                    change st.vm.getReg base + _ = st.vm.getReg ((aliasCurEnv p barr hcr st.vm.pc).root base) + _
                    rw [(hholds0 base hg).2.2, stackAlias_addr_eq _ _ _ hlo hhi]
                  rw [hop]; simp only [stepOpView, hhdr.cfg_eq, hhdr.isLeader_eq, IrOpView.slotSpan, haddr]
                · obtain ⟨hg, _, hlo, hhi, rfl⟩ := foldBaseOff_spec hfb
                  have haddr : ({ st0.vm with cu := st0.vm.cu - 1 }).getReg base + sextInt64 off.toInt =
                      ({ st0.vm with cu := st0.vm.cu - 1 }).getReg ((aliasCurEnv p barr hcr st.vm.pc).root base) + sextInt64 (Int16.ofInt (((aliasCurEnv p barr hcr st.vm.pc).off base).toInt + off.toInt)).toInt := by
                    change st.vm.getReg base + _ = st.vm.getReg ((aliasCurEnv p barr hcr st.vm.pc).root base) + _
                    rw [(hholds0 base hg).2.2, stackAlias_addr_eq _ _ _ hlo hhi]
                  rw [hop]; simp only [stepOpView, hhdr.cfg_eq, hhdr.isLeader_eq, IrOpView.slotSpan, haddr]
            change StepOutcomeRel R (stepOpView p' sys (p'.getSlot st.vm.pc) st0 false)
              (stepOpView p sys (p.getSlot st.vm.pc) st0 false)
            rw [hstepEq]
            have hAtPc := hAtAll st.vm.pc hpcLt
            cases hop : p.getSlot st.vm.pc with
            | callImm tgt =>
              cases hres : stepOpView p sys (.callImm tgt) st0 false with
              | halt _ _ => exact ⟨rfl, rfl⟩
              | haltSpan _ _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan _ _ _ =>
                simp only [stepOpView] at hres; split at hres; · cases hres
                split at hres; · cases hres
                cases hres
              | cont st' =>
                simp only [stepOpView, IrOpView.slotSpan] at hres; dsimp only [st0] at hres
                split at hres; · cases hres
                split at hres; · cases hres
                injection hres with hst'; subst hst'
                refine ⟨rfl, setReg_preserves_regsWf _ _ _ hregs, fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
                · dsimp only [PackedIrState.clearWins] at hlt' ⊢
                  rw [aliasCurEnv_of_barrier p barr hcr tgt.toNat (by unfold isEntryBarrier; simp [hAtPc.1 tgt hop hlt'])]
                  exact AliasEnv.holds_empty _
                · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                  rw [Array.size_push] at hi
                  by_cases hilt : i < st.vm.frames.size
                  · rw [array_push_get!_lt_sa _ _ i hilt] at hretLt ⊢; exact hframes i hilt hretLt
                  · have hieq : i = st.vm.frames.size := by omega
                    subst hieq
                    rw [array_push_get!_eq_sa] at hretLt ⊢
                    dsimp only
                    by_cases hb1 : isEntryBarrier p barr hcr (st.vm.pc + 1) = true
                    · rw [aliasCurEnv_of_barrier p barr hcr (st.vm.pc + 1) hb1]
                      exact AliasEnv.holdsSaved_empty _
                    · have hb1F : isEntryBarrier p barr hcr (st.vm.pc + 1) = false := Bool.eq_false_iff.mpr hb1
                      unfold aliasCurEnv aliasStateAt
                      simp only [hb1F, Bool.false_eq_true, ↓reduceIte]
                      change (let (e0, e1) := aliasStateAt p barr hcr st.vm.pc
                              let cur0 := if isEntryBarrier p barr hcr st.vm.pc then AliasEnv.empty else e0
                              let s := stepAliasOp p.version (!hcr) cur0 (p.getSlot st.vm.pc)
                              (nextAliasPair s.2.1 s.2.2 e1).1).HoldsSaved _
                      have hcur0 : (if isEntryBarrier p barr hcr st.vm.pc then AliasEnv.empty else (aliasStateAt p barr hcr st.vm.pc).1) =
                          aliasCurEnv p barr hcr st.vm.pc := rfl
                      dsimp only; rw [hcur0, hop]
                      cases hcr with
                      | false =>
                        dsimp only [stepAliasOp, nextAliasPair, Bool.not_false, ↓reduceIte]
                        exact AliasEnv.holdsSaved_killCallerSaved hholds0 (st.vm.pc + 1)
                      | true =>
                        -- When `hcr = true`, `stepAliasOp` returns `kind = 0`, so `nextE0 = e1`!
                        -- `e1` is non-empty ONLY if `pc - 1` was `.lddw`, in which case `p.getSlot pc = .callImm ≠ .empty`
                        -- forced `scanBarriersLoop` to set `barr.test (pc + 1) = true`, contradicting `hb1`!
                        dsimp only [stepAliasOp, nextAliasPair, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        cases hpc0 : st.vm.pc with
                        | zero => exact AliasEnv.holdsSaved_empty _
                        | succ prev =>
                          unfold aliasStateAt; dsimp only [nextAliasPair]
                          by_cases hk2 :
                              ((stepAliasOp p.version (!true)
                                (if isEntryBarrier p barr true prev then AliasEnv.empty
                                 else (aliasStateAt p barr true prev).1)
                                (p.getSlot prev)).2.1 == 2) = true
                          · exfalso
                            obtain ⟨d, imm64, hopPrev⟩ := stepAliasOp_kind_eq_two _ _ _ _ (beq_iff_eq.mp hk2)
                            have hAtPrev := scanBarriersLoop_at p p.numSlots 0
                              (((BitSet.empty p.numSlots).set 0).set p.entryPc) false false prev
                              (by simp [BitSet.size_set]) (Nat.zero_le prev) (by omega)
                            have hbar' := hbar; unfold buildBarriers at hbar'
                            rw [hbar'] at hAtPrev; dsimp only at hAtPrev
                            have hneE : (p.getSlot (prev + 1) == .empty) = false := by rw [← hpc0, hop]; rfl
                            have hbPrev : barr.test (prev + 2) = true := hAtPrev.2.2.2.2.2.2.2.2.1 d imm64 hopPrev hneE (by rw [hpc0] at hretLt; omega)
                            have hbT : isEntryBarrier p barr true (st.vm.pc + 1) = true := by
                              unfold isEntryBarrier; rw [hpc0, show prev + 1 + 1 = prev + 2 by omega, hbPrev]; rfl
                            exact hb1 hbT
                          · rw [ite_eq_right hk2]; exact AliasEnv.holdsSaved_empty _
            | callSyscall hash =>
              cases hres : stepOpView p sys (.callSyscall hash) st0 false with
              | halt _ _ => exact ⟨rfl, rfl⟩
              | haltSpan _ _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan _ _ _ => simp only [stepOpView] at hres; split at hres <;> cases hres
              | cont st' =>
                simp only [stepOpView, IrOpView.slotSpan] at hres; dsimp only [st0] at hres
                cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
                | halt _ _ => rw [hs] at hres; cases hres
                | cont vm' =>
                  rw [hs] at hres; injection hres with hst'; subst hst'
                  obtain ⟨hwf', hpc', hfr'⟩ := hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hregs hs
                  refine ⟨rfl, hwf', fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
                  · dsimp only [PackedIrState.clearWins] at hlt' ⊢; rw [hpc'] at hlt' ⊢
                    rw [aliasCurEnv_of_barrier p barr hcr (st.vm.pc + 1) (by unfold isEntryBarrier; simp [hAtPc.2.1 hash hop hlt'])]
                    exact AliasEnv.holds_empty _
                  · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢; rw [hfr'] at hi hretLt ⊢
                    exact hframes i hi hretLt
            | callReg r =>
              cases hres : stepOpView p sys (.callReg r) st0 false with
              | halt _ _ => exact ⟨rfl, rfl⟩
              | haltSpan _ _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan _ _ _ =>
                simp only [stepOpView] at hres; split at hres; · cases hres
                split at hres; · cases hres
                split at hres; · cases hres
                cases hres
              | cont st' =>
                obtain ⟨hcrT, hbarrNext⟩ := hAtPc.2.2.1 r hop
                simp only [stepOpView, IrOpView.slotSpan] at hres; dsimp only [st0] at hres
                split at hres; · cases hres
                split at hres; · cases hres
                split at hres; · cases hres
                injection hres with hst'; subst hst'
                refine ⟨rfl, setReg_preserves_regsWf _ _ _ hregs, fun hcF _ => ?_, fun _ => hcrT, fun i hi hretLt => ?_⟩
                · dsimp only [PackedIrState.clearWins] at hcF ⊢
                  let tgt := (({ st.vm with cu := st.vm.cu - 1 }).getReg r - p.cfg.textVaddr).toNat / 8
                  have hlead : p.isLeader tgt = true := by
                    cases hl : p.isLeader tgt
                    · rw [hl] at hcF; cases hcF
                    · rfl
                  rw [aliasCurEnv_of_barrier p barr hcr tgt (by unfold isEntryBarrier; simp [hcrT, hlead])]
                  exact AliasEnv.holds_empty _
                · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                  rw [Array.size_push] at hi
                  by_cases hilt : i < st.vm.frames.size
                  · rw [array_push_get!_lt_sa _ _ i hilt] at hretLt ⊢; exact hframes i hilt hretLt
                  · have hieq : i = st.vm.frames.size := by omega
                    subst hieq
                    rw [array_push_get!_eq_sa] at hretLt ⊢
                    rw [aliasCurEnv_of_barrier p barr hcr (st.vm.pc + 1) (by unfold isEntryBarrier; simp [hbarrNext hretLt])]
                    exact AliasEnv.holdsSaved_empty _
            | exit =>
              cases hres : stepOpView p sys .exit st0 false with
              | halt _ _ => exact ⟨rfl, rfl⟩
              | haltSpan _ _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan _ _ _ => simp only [stepOpView] at hres; split at hres <;> cases hres
              | cont st' =>
                simp only [stepOpView] at hres; dsimp only [st0] at hres
                split at hres; rotate_left; · cases hres
                rename_i hpos
                injection hres with hst'; subst hst'
                have hwf' : RegsWf
                    ((((({ st.vm with cu := st.vm.cu - 1 }.setReg 6 st.vm.frames.back!.savedR6).setReg 7 st.vm.frames.back!.savedR7).setReg 8 st.vm.frames.back!.savedR8).setReg 9 st.vm.frames.back!.savedR9).setReg 10 st.vm.frames.back!.savedR10) :=
                  setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _
                    (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ hregs))))
                refine ⟨rfl, hwf', fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
                · dsimp only [PackedIrState.clearWins] at hlt' ⊢
                  have hback : st.vm.frames.back! = st.vm.frames[st.vm.frames.size - 1]! := by simp [Array.back!]
                  have hfrS := hframes (st.vm.frames.size - 1) (by omega) (by rw [← hback]; exact hlt')
                  rw [← hback] at hfrS
                  exact AliasEnv.holds_of_holdsSaved hregs hfrS st.vm.frames.back!.returnPc st.vm.frames.pop
                · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                  rw [Array.size_pop] at hi
                  rw [array_pop_get!_sa _ i hi] at hretLt ⊢
                  exact hframes i (by omega) hretLt
            | _ =>
              have hni : ∀ t, p.getSlot st.vm.pc ≠ .callImm t := fun _ h => by rw [hop] at h; cases h
              have hns : ∀ h, p.getSlot st.vm.pc ≠ .callSyscall h := fun _ h => by rw [hop] at h; cases h
              have hnr : ∀ r, p.getSlot st.vm.pc ≠ .callReg r := fun _ h => by rw [hop] at h; cases h
              have hnx : p.getSlot st.vm.pc ≠ .exit := fun h => by rw [hop] at h; cases h
              have htr := stepAliasOp_transfer_sound p sys barr hcr hbar st.vm.pc hpcLt st rfl hregs hholds0 hni hns hnr hnx
              rw [← hop]
              cases hres : stepOpView p sys (p.getSlot st.vm.pc) st0 false with
              | halt _ _ => exact ⟨rfl, rfl⟩
              | haltSpan _ _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | cont st' =>
                have hfc := (stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot st.vm.pc) rfl hni hns hnr hnx).1 hres
                have hreg' := (stepOpView_preserves_regsWf p sys hsys (p.getSlot st.vm.pc) false (st := st0) hregs).1 hres
                exact ⟨rfl, hreg', fun _ hlt' => htr.1 st' hres hlt', fun hc => absurd hfc.1 (by rw [hc]; decide),
                       fun i hi hret => by rw [hfc.2] at hi hret ⊢; exact hframes i hi hret⟩
              | contSpan e st' sv =>
                have hfc := (stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot st.vm.pc) rfl hni hns hnr hnx).2 e sv hres
                have hreg' := (stepOpView_preserves_regsWf p sys hsys (p.getSlot st.vm.pc) false (st := st0) hregs).2 e sv hres
                exact ⟨rfl, ⟨rfl, hreg', fun _ hlt' => htr.2 e st' sv hres hlt', fun hc => absurd hfc.1 (by rw [hc]; decide),
                       fun i hi hret => by rw [hfc.2] at hi hret ⊢; exact hframes i hi hret⟩, fun _ => rfl⟩
        · refine ⟨rfl, hentry.regsWf, fun _ hlt => ?_, fun h => (by cases h), fun i hi => by (rw [hentry.frames] at hi; simp at hi)⟩
          rw [hentry.pc] at hlt ⊢
          have hbe : barr.test p.entryPc = true := by
            have hb := buildBarriers_entry p hlt; rw [hbar] at hb; exact hb
          rw [aliasCurEnv_of_barrier p barr hcr p.entryPc (by unfold isEntryBarrier; simp [hbe])]
          exact AliasEnv.holds_empty vm
  · rw [ite_eq_right hszB]; exact OutcomeObsEq.refl _

/-! ## 6. `VerifiedPackedPass` Packaging & Preservation Corollaries -/

/-- **Verified `O(N)` Affine Base-Offset Folding Pass (`baseOffsetFoldPass`):** -/
def baseOffsetFoldPass : VerifiedPackedPass packedSemantics.runFuel where
  name       := "baseOffsetFold"
  run        := runBaseOffsetFold
  entryPc_eq := fun p => (runBaseOffsetFold_hdr p).entryPc_eq
  wf         := fun p hwf => (runBaseOffsetFold_hdr p).wf hwf
  sound      := runBaseOffsetFold_sound

theorem baseOffsetFoldPass_hdr (p : PackedIrProg) :
    ProgHeaderEq (baseOffsetFoldPass.run p) p :=
  runBaseOffsetFold_hdr p

theorem baseOffsetFoldPass_numSlots_eq (p : PackedIrProg) :
    (baseOffsetFoldPass.run p).numSlots = p.numSlots :=
  (baseOffsetFoldPass_hdr p).numSlots_eq

theorem baseOffsetFoldPass_slotRel (p : PackedIrProg) (q : Nat) :
    BaseOffsetSlotRel ((baseOffsetFoldPass.run p).getSlot q) (p.getSlot q) :=
  runBaseOffsetFold_slotRel p q

theorem baseOffsetFoldPass_operandWf (p : PackedIrProg) (h : OperandWf p) :
    OperandWf (baseOffsetFoldPass.run p) := by
  have hhdr := baseOffsetFoldPass_hdr p
  intro pc hpc
  rw [hhdr.version_eq, hhdr.numSlots_eq]
  have hpc0 : pc < p.numSlots := hhdr.numSlots_eq ▸ hpc
  have hok := h pc hpc0
  have hrel := baseOffsetFoldPass_slotRel p pc
  generalize hop' : (baseOffsetFoldPass.run p).getSlot pc = op' at hrel ⊢
  generalize hop0 : p.getSlot pc = op0 at hrel hok
  cases hrel with
  | refl => exact hok
  | ldx _ _ _ _ _ b hb =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨hok.1, decide_eq_true hb⟩
  | stx _ _ _ _ _ b hb =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨decide_eq_true hb, hok.2⟩
  | stImm _ _ _ _ _ b hb =>
    simp only [IrOpView.operandOk] at hok ⊢; exact decide_eq_true hb

theorem baseOffsetFoldPass_frameOps (p : PackedIrProg) (q : Nat)
    (h : FrameOpOk p.version p.cfg (p.getSlot q)) :
    FrameOpOk p.version p.cfg ((baseOffsetFoldPass.run p).getSlot q) := by
  have hrel := baseOffsetFoldPass_slotRel p q
  generalize (baseOffsetFoldPass.run p).getSlot q = op' at hrel ⊢
  generalize hop0 : p.getSlot q = op0 at hrel h
  cases hrel with
  | refl => exact h
  | ldx _ _ _ _ _ b hb | stx _ _ _ _ _ b hb | stImm _ _ _ _ _ b hb => trivial

theorem baseOffsetFoldPass_fresh (p : PackedIrProg) (h : Fresh p) :
    Fresh (baseOffsetFoldPass.run p) := by
  intro q hq
  have hq0 : q < p.numSlots := (baseOffsetFoldPass_numSlots_eq p) ▸ hq
  have hrel := baseOffsetFoldPass_slotRel p q
  generalize (baseOffsetFoldPass.run p).getSlot q = op' at hrel ⊢
  generalize hop0 : p.getSlot q = op0 at hrel
  cases hrel with
  | refl => rw [← hop0]; exact h q hq0
  | ldx _ _ _ _ _ b hb | stx _ _ _ _ _ b hb | stImm _ _ _ _ _ b hb => exact ⟨rfl, rfl⟩

/-! ## 7. Concrete Kernel-Checked Non-Vacuity Witness -/

private def mkAliasWitnessProg (ver : Version) (ops : List IrOpView) (leadPcs : List Nat := [0]) : PackedIrProg :=
  let n := ops.length
  let base : PackedIrProg := {
    version  := ver
    cfg      := .forVersion ver
    entryPc  := 0
    numSlots := n
    slots    := zeroByteArray (16 * n)
    leaders  := leadPcs.foldl (fun bs pc => bs.set pc) ((BitSet.empty n).set 0)
    rawText  := zeroByteArray (8 * n)
  }
  (ops.zipIdx).foldl (fun acc (op, pc) => acc.setSlot pc op) base

/-- Concrete witness exercising:
    1. `r1 = r10; r1 += -96; r0 = *(u64 *)(r1 + 8)` → `r0 = *(u64 *)(r10 - 88)`
    2. `r2 = r1; *(u32 *)(r2 + 4) = 7` → `*(u32 *)(r10 - 92) = 7`
    3. `r6 = r10; r6 -= 64; callImm 10; *(u64 *)(r6 + 16) = r0` → `r6` survives `.callImm` and folds to `*(u64 *)(r10 - 48) = r0`! -/
private def witnessBaseOffsetProg : PackedIrProg :=
  mkAliasWitnessProg .v0 [
    .alu64Reg .mov 1 10,       -- pc 0: r1 = r10 + 0
    .alu64Imm .add 1 (-96),    -- pc 1: r1 = r10 - 96
    .ldx .b8 0 1 8,            -- pc 2: r0 = *(u64 *)(r1 + 8)   ==> *(u64 *)(r10 - 88)
    .alu64Reg .mov 2 1,        -- pc 3: r2 = r10 - 96
    .stImm .b4 2 4 7,          -- pc 4: *(u32 *)(r2 + 4) = 7    ==> *(u32 *)(r10 - 92) = 7
    .alu64Reg .mov 6 10,       -- pc 5: r6 = r10 + 0
    .alu64Imm .sub 6 64,       -- pc 6: r6 = r10 - 64 (v0: dst - imm)
    .callImm 10,               -- pc 7: clobbers r0..r5, preserves r6..r9
    .stx .b8 6 0 16,           -- pc 8: *(u64 *)(r6 + 16) = r0  ==> *(u64 *)(r10 - 48) = r0
    .exit,                     -- pc 9
    .alu64Imm .add 0 1,        -- pc 10: leaf helper
    .exit                      -- pc 11
  ] [0, 8, 10]

set_option maxRecDepth 8192 in
theorem witness_baseOffsetFold_fires :
    (baseOffsetFoldPass.run witnessBaseOffsetProg).getSlot 2 = .ldx .b8 0 10 (-88) ∧
    (baseOffsetFoldPass.run witnessBaseOffsetProg).getSlot 4 = .stImm .b4 10 (-92) 7 ∧
    (baseOffsetFoldPass.run witnessBaseOffsetProg).getSlot 8 = .stx .b8 10 0 (-48) := by
  decide

/-- The load can write its own root. Both dependents must die after it. -/
private def chainProg := mkAliasWitnessProg .v0 [
  .alu64Reg .mov 7 6, .alu64Imm .add 7 96, .alu64Reg .mov 8 7,
  .stx .b8 8 1 8, .alu64Imm .sub 8 16, .stImm .b4 8 (-8) 13,
  .ldx .b8 6 7 8, .ldx .b8 0 8 0, .ldx .b8 1 7 8, .exit ]

set_option maxRecDepth 8192 in
theorem witness_chain :
    let p := baseOffsetFoldPass.run chainProg
    p.getSlot 3 = .stx .b8 6 1 104 ∧ p.getSlot 5 = .stImm .b4 6 72 13 ∧
    p.getSlot 6 = .ldx .b8 6 6 104 ∧ p.getSlot 7 = .ldx .b8 0 8 0 ∧
    p.getSlot 8 = .ldx .b8 1 7 8 := by decide

/-- The saved destination is insufficient if the source was clobbered. -/
private def callProg := mkAliasWitnessProg .v0 [
  .alu64Reg .mov 7 6, .alu64Reg .mov 8 1, .alu64Reg .mov 2 6,
  .callImm 8, .ldx .b4 0 7 4, .ldx .b4 0 8 4, .ldx .b4 0 2 4,
  .exit, .exit ] [0,4,8]

set_option maxRecDepth 8192 in
theorem witness_call :
    let p := baseOffsetFoldPass.run callProg
    p.getSlot 4 = .ldx .b4 0 6 4 ∧ p.getSlot 5 = .ldx .b4 0 8 4 ∧
    p.getSlot 6 = .ldx .b4 0 2 4 := by decide

set_option maxRecDepth 8192 in
theorem witness_limits :
    let e := AliasEnv.empty.move 3 0
    let a := AliasEnv.empty.move 3 10
    foldBaseOff (e.shift 3 4096) 3 0 = some 4096 ∧
    foldBaseOff (e.shift 3 (-4096)) 3 (-1) = none ∧
    foldBaseOff (e.shift 3 10336) 3 8 = none ∧
    foldBaseOff (a.shift 3 (-32768)) 3 0 = some (-32768) ∧
    foldBaseOff (a.shift 3 32767) 3 1 = none ∧
    ((e.shift 3 65536).shift 3 (-65536)).live 3 = true ∧
    (e.shift 3 65537).live 3 = false ∧
    (e.shift 0 1).live 3 = false ∧
    (stepAliasOp .v2 true e (.alu64Imm .sub 3 1)).2.2.live 3 = false := by decide

#trjitt_verify_axioms witness_chain
#trjitt_verify_axioms witness_call
#trjitt_verify_axioms witness_limits

/-! ## 8. Axiom-Purity Gates (`[propext, Classical.choice, Quot.sound]` Only) -/

#trjitt_verify_axioms runBaseOffsetFold_hdr
#trjitt_verify_axioms runBaseOffsetFold_slotRel
#trjitt_verify_axioms runBaseOffsetFold_sound
#trjitt_verify_axioms baseOffsetFoldPass
#trjitt_verify_axioms baseOffsetFoldPass_hdr
#trjitt_verify_axioms baseOffsetFoldPass_numSlots_eq
#trjitt_verify_axioms baseOffsetFoldPass_slotRel
#trjitt_verify_axioms baseOffsetFoldPass_operandWf
#trjitt_verify_axioms baseOffsetFoldPass_frameOps
#trjitt_verify_axioms baseOffsetFoldPass_fresh
#trjitt_verify_axioms witness_baseOffsetFold_fires

end Trjitt.Ir.BaseOffsetFold
