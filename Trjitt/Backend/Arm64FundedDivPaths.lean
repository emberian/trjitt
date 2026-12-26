-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64FundedPaths
import Trjitt.Backend.Arm64FundedDivMath

/-! # Exact paths through the double-word division helper -/
set_option autoImplicit false
namespace Trjitt.Backend.Arm64FundedUdiv128
open Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile Trjitt.Decompile.Summary
open Trjitt.Decompile.Udiv128 Arm64FundedTrace

variable {p : VerifiedProgram} {f : Nat} {m : GuestMem} {r : Regs}

def put (p : VerifiedProgram) (m : GuestMem) (a : UInt64) (o : Int16) (x : UInt64) :=
  (m.storeWithCfg p.cfg .b8 (ea a o) x).getD m

def saved (p : VerifiedProgram) (r : Regs) (m : GuestMem) := put p m r.r10 (-4096) 0

def memory (p : VerifiedProgram) (r : Regs) (m : GuestMem) :=
  let v := saved p r m
  let u := put p v r.r1 16 (rest r.r2 r.r4)
  let w := put p u r.r1 0 (quo r.r2 r.r4)
  put p (put p w r.r1 24 0) r.r1 8 0

def finalRegs (r : Regs) (c : Case) :=
  { returned .divmod c r with r6 := quo r.r2 r.r4, r7 := lz r.r2, r8 := 0, r9 := 0 }

def inv (x : UInt64) := smearF 6 x ^^^ 0xffffffffffffffff
def residue (x : UInt64) := (pop1F (inv x) >>> (2 &&& 63)) &&& m2

def at49 (r : Regs) : Regs :=
  { r with
    r0 := pop2F (pop1F (inv r.r4)) >>> (4 &&& 63), r3 := lz r.r4,
    r5 := r.r2, r6 := residue r.r4, r7 := (inv r.r4 >>> (1 &&& 63)) &&& m1, r8 := m3, r9 := 0 }

def at181 (r : Regs) (x y : UInt64) : Regs :=
  { r with
    r0 := lz r.r4, r3 := lz r.r4, r5 := lz r.r2,
    r6 := x, r7 := lz r.r2, r8 := y, r9 := 0 }

theorem pop_eq (x : UInt64) :
    ((pop3F (pop2F (pop1F (inv x))) * m4) >>> (56 &&& 63)) + 64 = lz x := by
  rw [UInt64.mul_comm]; rfl

set_option maxHeartbeats 800000 in
theorem first49 (h : accepts p f mRows) (r : Regs) (m : GuestMem) (h3 : r.r3 = 0) (h5 : r.r5 = 0) :
    Leg p f r m 45 (f+49) (at49 r) (saved p r m) := by
  intro k a b t
  refine go (a := 4) (b := k+41) (straight (row h 0 m0) (by decide) _ _) ?_
  refine go (a := 1) (b := k+40) (straight (row h 7 m7) (by decide) _ _) ?_
  simp only [out,m0,m7,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,evalAlu64,Option.getD_some,h3,h5]
  refine branch (j := f+9) (row h 8 m8) rfl ?_
  refine go (a := 19) (b := k+20) (straight (row h 9 m9) (by decide) _ _) ?_
  simp only [out,m9,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,evalAlu64,Option.getD_some]
  refine go (a := 20) (b := k) (straight (row h 28 m28) (by decide) _ _) ?_
  simp only [out,m28,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,evalAlu64,Option.getD_some]
  simp only [UInt64.or_zero]
  unfold at49 at t
  rw [← pop_eq] at t
  exact t

set_option maxHeartbeats 800000 in
theorem to181 (h : accepts p f mRows) (r : Regs) (m : GuestMem) :
    ∃ x y, Leg p (f+49) (at49 r) m (if r.r2 = 0 then 9 else 49) (f+181) (at181 r x y) m := by
  by_cases hz : r.r2 = 0
  · rw [ite_eq_left hz]
    refine ⟨residue r.r4,m3,?_⟩
    intro k a b t
    refine branch (j := f+136) (row h 49 m49) ?_ ?_
    · change Edge.next (if r.r2 == 0 then jumpTargetPc (f+49) 86 else f+50) _ _ = _
      rw [hz,ite_eq_left (by decide),jump_eq f (b := 136) (by decide)]
    refine go (a := 1) (b := k+7) (straight (row h 136 m136) (by decide) _ _) ?_
    refine jump (row h 137 m137) (jump_eq f (a := 137) (o := 37) (b := 175) (by decide)) ?_
    refine go (a := 6) (b := k) (straight (row h 175 m175) (by decide) _ _) ?_
    simp only [out,at49,m136,m175,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,evalAlu64,Option.getD_some]
    unfold at181 at t
    rw [hz,show lz 0 = 128 by decide] at t
    simp only [hz,show sext32To64 32 = 32 from rfl,lz_low]
    exact t
  rw [ite_eq_right hz]
  refine ⟨m1,residue r.r2,?_⟩
  intro k a b t
  refine branch (j := f+50) (row h 49 m49) ?_ ?_
  · change Edge.next (if r.r2 == 0 then jumpTargetPc (f+49) 86 else f+50) _ _ = _
    rw [ite_eq_right (fun e => hz (eq_of_beq e))]
  refine go (a := 3) (b := k+45) (straight (row h 50 m50) (by decide) _ _) ?_
  refine branch (j := f+57) (row h 56 m56) rfl ?_
  refine go (a := 19) (b := k+25) (straight (row h 57 m57) (by decide) _ _) ?_
  simp only [out,at49,m50,m57,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,evalAlu64,Option.getD_some]
  refine go (a := 18) (b := k+7) (straight (row h 76 m76) (by decide) _ _) ?_
  simp only [out,m76,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,evalAlu64,Option.getD_some]
  refine jump (row h 95 m95) (jump_eq f (a := 95) (o := 79) (b := 175) (by decide)) ?_
  refine go (a := 6) (b := k) (straight (row h 175 m175) (by decide) _ _) ?_
  simp only [out,m175,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,evalAlu64,Option.getD_some]
  unfold at181 at t
  rw [← pop_eq r.r2] at t
  have e := lz_low r.r2
  rw [← pop_eq] at e
  simp only [show sext32To64 32 = 32 from rfl,lz_low]
  conv at t => arg 3; arg 6; rw [← e]
  exact t


def readZero (p : VerifiedProgram) (r : Regs) (m : GuestMem) : Prop :=
  (saved p r m).loadWithCfg p.cfg .b8 (ea r.r10 (-4096)) = some 0

theorem write_path (h : accepts p f mRows) (c : Case) (r : Regs) (m : GuestMem) :
    Path p (f+220) (finalRegs r c) (saved p r m) 5 (finalRegs r c) (memory p r m) := by
  refine go (straight (row h 220 m220) (by decide) _ _) ?_
  apply close (row h 224 m224)
  simp only [out,m220,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set]
  rfl

theorem wide_path (h : accepts p f mRows) (r : Regs) (m : GuestMem) (x y : UInt64)
    (hb : r.r4 ≠ 0) (hw : r.r2 > smearF 6 r.r4) :
    Path p (f+181) (at181 r x y) (saved p r m) 16 (finalRegs r .wide) (memory p r m) := by
  refine branch (j := f+182) (row h 181 m181) ?_ ?_
  · change Edge.next (if decide (lz r.r4 ≤ lz r.r2) then jumpTargetPc (f+181) 10 else f+182) _ _ = _
    rw [ite_eq_right (fun e => (wide_iff _ _ hb).mp hw (of_decide_eq_true e))]
  refine branch (j := f+183) (row h 182 m182) ?_ ?_
  · change Edge.next (if decide (lz r.r2 ≤ 63) then jumpTargetPc (f+182) 42 else f+183) _ _ = _
    have hv : ¬lz r.r2 ≤ 63 := by
      rw [UInt64.le_iff_toNat_le,lzNat,show (63:UInt64).toNat = 63 from rfl]; omega
    rw [ite_eq_right (fun e => hv (of_decide_eq_true e))]
  refine go (straight (row h 183 m183) (by decide) _ _) ?_
  refine jump (row h 191 m191) (jump_eq f (a := 191) (o := 28) (b := 220) (by decide)) ?_
  have t := write_path h .wide r m
  suffices e : (out p m183 (at181 r x y) (saved p r m)).1 = finalRegs r .wide by
    rw [e]
    exact t
  simp only [out,m183,at181,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,
    evalAlu64,Option.getD_some,Bool.false_and,Bool.false_eq_true,↓reduceIte,
    ite_eq_right (show ¬(r.r4 == 0) = true from fun e => hb (eq_of_beq e))]
  unfold finalRegs returned
  simp only [Div.n,Div.den,Div.ptr,decide_true,↓reduceIte,rest,quo_eq _ _ hb]
  rfl

def at192 (r : Regs) (x y : UInt64) :=
  {at181 r x y with r6 := 0, r5 := 1, r3 := 1}

theorem narrow_path (h : accepts p f mRows) (r : Regs) (m : GuestMem) (x y : UInt64)
    (hb : r.r4 ≠ 0) (hw : ¬r.r2 > smearF 6 r.r4) :
    Leg p (f+181) (at181 r x y) m 4 (f+195) (at192 r x y) m := by
  intro k a b t
  refine branch (j := f+192) (row h 181 m181) ?_ ?_
  · have hl := Classical.byContradiction (fun he => hw ((wide_iff _ _ hb).mpr he))
    change Edge.next (if decide (lz r.r4 ≤ lz r.r2) then jumpTargetPc (f+181) 10 else f+182) _ _ = _
    rw [ite_eq_left (decide_eq_true hl),jump_eq f (b := 192) (by decide)]
  exact go (a := 3) (b := k) (straight (row h 192 m192) (by decide) _ _) t


theorem last (h : accepts p f mRows) (r : Regs) (m : GuestMem) (c : Case) (u : Regs)
    (e : u = finalRegs r c) :
    Path p (f+220) u (saved p r m) 5 (finalRegs r c) (memory p r m) := by
  rw [e]
  exact write_path h c r m

set_option maxHeartbeats 600000 in
theorem small_path (h : accepts p f mRows) (r : Regs) (m : GuestMem) (x y : UInt64)
    (hb : r.r4 ≠ 0) (hs : readZero p r m) (lt : r.r2 < r.r4) (c : Case)
    (hc : c = .small ∨ c = .zero) :
    Path p (f+195) (at192 r x y) (saved p r m) 14 (finalRegs r c) (memory p r m) := by
  refine branch (j := f+212) (row h 195 m195) ?_ ?_
  · change Edge.next (if decide (r.r2 < r.r4) then jumpTargetPc (f+195) 16 else f+196) _ _ = _
    rw [ite_eq_left (decide_eq_true lt),jump_eq f (b := 212) (by decide)]
  refine go (straight (row h 212 m212) (by decide) _ _) ?_
  unfold readZero at hs
  simp only [out,m212,at192,at181,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,hs,Option.getD_some]
  refine branch (j := f+214) (row h 213 m213) rfl ?_
  refine go (straight (row h 214 m214) (by decide) _ _) ?_
  refine branch (j := f+216) (row h 215 m215) rfl ?_
  refine go (straight (row h 216 m216) (by decide) _ _) ?_
  simp only [out,m214,m216,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,
    evalAlu64,Option.getD_some,show (1 &&& sext32To64 1) = 1 by decide]
  refine branch (j := f+218) (row h 217 m217) rfl ?_
  refine go (straight (row h 218 m218) (by decide) _ _) ?_
  refine go (straight (row h 219 m219) (by decide) _ _) ?_
  apply last h r m
  obtain ⟨q,a⟩ := div_small _ _ hb lt
  simp only [out,m218,m219,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,
    evalAlu64,Option.getD_some]
  rcases hc with rfl|rfl <;>
    simp [finalRegs,returned,Div.n,Div.den,Div.ptr,q,a,show sext32To64 0 = 0 from rfl]

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem one_path (h : accepts p f mRows) (r : Regs) (m : GuestMem) (x y : UInt64)
    (hb : r.r4 ≠ 0) (hs : readZero p r m) (ge : ¬r.r2 < r.r4) (hw : ¬r.r2 > smearF 6 r.r4) :
    Path p (f+195) (at192 r x y) (saved p r m) 23 (finalRegs r .one) (memory p r m) := by
  refine branch (j := f+196) (row h 195 m195) ?_ ?_
  · change Edge.next (if decide (r.r2 < r.r4) then jumpTargetPc (f+195) 16 else f+196) _ _ = _
    rw [ite_eq_right (fun e => ge (of_decide_eq_true e))]
  refine go (straight (row h 196 m196) (by decide) _ _) ?_
  refine go (straight (row h 197 m197) (by decide) _ _) ?_
  unfold readZero at hs
  simp only [out,m196,m197,at192,at181,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,
    evalAlu64,hs,Option.getD_some]
  refine branch (j := f+214) (row h 198 m198) ?_ ?_
  · change Edge.next (jumpTargetPc (f+198) 15) _ _ = _
    rw [jump_eq f (b := 214) (by decide)]
  refine go (straight (row h 214 m214) (by decide) _ _) ?_
  refine branch (j := f+216) (row h 215 m215) rfl ?_
  refine go (straight (row h 216 m216) (by decide) _ _) ?_
  simp only [out,m214,m216,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,
    evalAlu64,Option.getD_some,show (sext32To64 0 &&& sext32To64 1) = sext32To64 0 by decide]
  refine branch (j := f+203) (row h 217 m217) ?_ ?_
  · change Edge.next (if sext32To64 0 == sext32To64 0 then jumpTargetPc (f+217) (-15) else f+218) _ _ = _
    rw [ite_eq_left (by decide),jump_eq f (b := 203) (by decide)]
  refine go (straight (row h 203 m203) (by decide) _ _) ?_
  simp only [out,m203,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,
    evalAlu64,Option.getD_some]
  refine branch (j := f+208) (row h 207 m207) ?_ ?_
  · change Edge.next (if decide (r.r2 < r.r4) then jumpTargetPc (f+207) 1 else f+208) _ _ = _
    rw [ite_eq_right (fun e => ge (of_decide_eq_true e))]
  refine go (straight (row h 208 m208) (by decide) _ _) ?_
  refine jump (row h 211 m211) (jump_eq f (a := 211) (o := 7) (b := 219) (by decide)) ?_
  refine go (straight (row h 219 m219) (by decide) _ _) ?_
  apply last h r m
  obtain ⟨q,a⟩ := div_one _ _ hb ge hw
  simp only [out,m208,m219,List.foldl,next,edge,UInt8.reduceToNat,Regs.get,Regs.set,
    evalAlu64,Option.getD_some]
  simp [finalRegs,returned,Div.n,Div.den,Div.ptr,q,a,show sext32To64 0 = 0 from rfl,
    show sext32To64 1 = 1 from rfl]
#trjitt_verify_axioms pop_eq
#trjitt_verify_axioms first49
#trjitt_verify_axioms to181
#trjitt_verify_axioms write_path
#trjitt_verify_axioms wide_path
#trjitt_verify_axioms narrow_path
#trjitt_verify_axioms last
#trjitt_verify_axioms small_path
#trjitt_verify_axioms one_path
end Trjitt.Backend.Arm64FundedUdiv128
