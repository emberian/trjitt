-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64FundedDivReturn

/-! # Scratch and result reloads follow from the shared stack contract -/
set_option autoImplicit false
namespace Trjitt.Backend.Arm64FundedUdiv128
open Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile Trjitt.Decompile.Summary
open Trjitt.Decompile.Udiv128 Trjitt.Decompile.MemFrame

variable {p : VerifiedProgram} {m : GuestMem} {r : Regs} {sys : SyscallHandler} {st : VmState}
  {depth len : Nat}

theorem put_spec (p : VerifiedProgram) (sys : SyscallHandler) {a : UInt64} {o : Int16}
    (v : UInt64) (hw : (vm p sys).ok m (ea a o)) :
    let t := put p m a o v
    t.loadWithCfg p.cfg .b8 (ea a o) = some v ∧
    (∀ x, (vm p sys).ok m x → (vm p sys).ok t x) ∧
    ∀ x, Apart (ea a o) 8 x 8 → t.loadWithCfg p.cfg .b8 x = m.loadWithCfg p.cfg .b8 x := by
  obtain ⟨u,hu⟩ := (vm p sys).store_some v hw
  have e : put p m a o v = u := by
    change m.storeWithCfg p.cfg .b8 (ea a o) v = some u at hu
    rw [put,hu]; rfl
  dsimp only
  rw [e]
  exact ⟨(vm p sys).self hw hu,fun _ h => (vm p sys).keep_ok hw hu h,
    fun _ h => (vm p sys).far (w := .b8) hw hu h⟩

theorem slot0 (x : UInt64) : ea x (-4096) = x - 4096 := by
  rw [ea,UInt64.sub_eq_add_neg]
  rfl

theorem first_read (hp : Pre (vm p sys) depth len st r.r10 r.r1 m) : readZero p r m := by
  have a := (vm p sys).own_ok (hp.frames 0 (Nat.zero_le _) 0 (by decide))
  simp only [Nat.zero_mul,show UInt64.ofNat 0 = 0 from rfl,UInt64.add_zero] at a
  rw [← slot0] at a
  exact (put_spec p sys 0 a).1

theorem offset (x : UInt64) (o : Int16) (k : Nat) (h : o.toInt = (k:Int) - 4096) :
    ea x o = x - 4096 + UInt64.ofNat k := by
  apply UInt64.toNat_inj.mp
  change (x.toBitVec + BitVec.ofInt 64 o.toInt).toNat = _
  rw [BitVec.toNat_add,BitVec.toNat_ofInt,h,UInt64.toNat_add,UInt64.toNat_sub,UInt64.toNat_ofNat']
  change (x.toNat + _) % _ = (_ + _) % _
  rw [show (4096 : UInt64).toNat = 4096 from rfl]
  omega

theorem inner_slot (p : VerifiedProgram) (r : Regs) (o : Int16) (k : Nat) (h : o.toInt = k) :
    ea (inner p r).r1 o = r.r10 - 4096 + UInt64.ofNat k := by
  change ea r.r10 (-4096) + (BitVec.ofInt 64 o.toInt |> UInt64.ofBitVec) = _
  rw [slot0,h]
  rfl

theorem sp_before (r : Regs) : (before r).r10 = r.r10 := by
  cases r
  rfl

#trjitt_verify_axioms sp_before

theorem wrapper_reads (hp : Pre (vm p sys) depth len st r.r10 r.r1 m) (hd : 1 ≤ depth) :
    readZero p (inner p r) m ∧ ReadBack p r m := by
  have hw := (vm p sys).own_ok (hp.frames 1 hd 0 (by decide))
  simp only [Nat.one_mul,UInt64.ofNat_toNat,show UInt64.ofNat 0 = 0 from rfl,UInt64.add_zero] at hw
  have sp : (inner p r).r10 = r.r10 + bump p :=
    congrArg (fun x => x + bump p) (sp_before r)
  rw [← sp,← slot0] at hw
  obtain ⟨first,keep,_⟩ := put_spec p sys 0 hw
  refine ⟨first,?_⟩
  let u := inner p r
  have slot (o : Int16) (k : Nat) (h : o.toInt = k) (le : k+8 ≤ 4096) :
      (vm p sys).ok (saved p u m) (ea u.r1 o) := by
    apply keep
    rw [inner_slot _ _ _ _ h]
    have a := hp.frames 0 (Nat.zero_le _) k le
    simp only [Nat.zero_mul,show UInt64.ofNat 0 = 0 from rfl,UInt64.add_zero] at a
    exact (vm p sys).own_ok a
  have a := slot 0 0 rfl (by decide)
  have b := slot 8 8 rfl (by decide)
  have c := slot 16 16 rfl (by decide)
  have d := slot 24 24 rfl (by decide)
  obtain ⟨v2,k2,_⟩ := put_spec p sys (rest u.r2 u.r4) c
  obtain ⟨v0,k0,f0⟩ := put_spec p sys (quo u.r2 u.r4) (k2 _ a)
  obtain ⟨v3,k3,f3⟩ := put_spec p sys 0 (k0 _ (k2 _ d))
  obtain ⟨v1,_,f1⟩ := put_spec p sys 0 (k3 _ (k0 _ (k2 _ b)))
  have low := hp.low
  have ht := r.r10.toNat_lt
  have loc (o : Int16) (k : Nat) (h : o.toInt = k) (le : k ≤ 24) :
      (ea u.r1 o).toNat = r.r10.toNat-4096+k := by
    rw [inner_slot _ _ _ _ h, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_sub,
      show (4096:UInt64).toNat = 4096 from rfl]
    omega
  have i0 := loc 0 0 rfl (by decide)
  have i1 := loc 8 8 rfl (by decide)
  have i2 := loc 16 16 rfl (by decide)
  have i3 := loc 24 24 rfl (by decide)
  unfold ReadBack
  dsimp only
  rw [offset r.r10 (-4096) 0 (by decide),offset r.r10 (-4088) 8 (by decide),offset r.r10 (-4080) 16 (by decide),offset r.r10 (-4072) 24 (by decide),
    ← inner_slot p r 0 0 rfl,← inner_slot p r 8 8 rfl,← inner_slot p r 16 16 rfl,← inner_slot p r 24 24 rfl]
  exact ⟨(f1 (ea u.r1 0) (by unfold Apart; omega)).trans ((f3 (ea u.r1 0) (by unfold Apart; omega)).trans v0),v1,
    (f1 (ea u.r1 16) (by unfold Apart; omega)).trans ((f3 (ea u.r1 16) (by unfold Apart; omega)).trans
      ((f0 (ea u.r1 16) (by unfold Apart; omega)).trans v2)),(f1 (ea u.r1 24) (by unfold Apart; omega)).trans v3⟩

#trjitt_verify_axioms put_spec
#trjitt_verify_axioms slot0
#trjitt_verify_axioms first_read
#trjitt_verify_axioms offset
#trjitt_verify_axioms inner_slot
#trjitt_verify_axioms wrapper_reads
end Trjitt.Backend.Arm64FundedUdiv128
