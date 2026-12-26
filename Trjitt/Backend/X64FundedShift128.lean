-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedDivModRem
import Trjitt.Backend.X64IsaLemmas

/-!
# Direct unsigned 128-bit shifts
The physical SHIFT count is CL mod 64. Bit six selects the crossed limb.
The guest tests the full count for zero, so the fast path checks its domain.
-/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedShift128
open Trjitt.Sbpf Trjitt.Decompile Trjitt.Decompile.Summary Trjitt.Decompile.Udiv128
open ZellicX86 ZellicX86.Decode Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

def doubleBytes (left : Bool) : List Byte :=
  if left then [0x48,0x0f,0xa5,0xc2] else [0x48,0x0f,0xad,0xd0]

theorem decode_double (feat : Features) (fetch : Nat → Option Byte) (left : Bool)
    (h : FetchMatches fetch (doubleBytes left)) :
    Decode.decode feat fetch = .ok ⟨.bit (if left then .shld else .shrd), 64,
      [.reg ⟨64, if left then 2 else 0, false⟩, .reg ⟨64, if left then 0 else 2, false⟩,
       .reg ⟨8, 1, false⟩], 4, none, false, none, false, 0⟩ := by
  cases left <;> (
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    simp only [doubleBytes, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero,
      List.getElem_cons_succ] at h0 h1 h2 h3 ⊢
    have hp := prefixes_rex_opc fetch _ _ h0 h1 (by decide) (by decide)
    trjitt_x86_decode)

def count (v : BitVec 64) : Nat := (v.setWidth 8).toNat % 64

def cross (left : Bool) (lo hi : BitVec 64) (c : Nat) : BitVec 64 :=
  if c = 0 then (if left then hi else lo)
  else if left then ((hi ++ lo) <<< c).extractLsb' 64 64
  else ((hi ++ lo) >>> c).setWidth 64

theorem step_double (p : Profile) (s : State) (left : Bool)
    (ht : s.cpu.rflags.tf = false)
    (hc : BytesAt p.feat s s.cpu.rip (doubleBytes left)) :
    ExecSteps p 1 s (fun u => StateAt s u (s.cpu.rip.add 4)
      (s.cpu.gpr.set (if left then rdx else rax)
        (cross left s.cpu.gpr.rax s.cpu.gpr.rdx (count s.cpu.gpr.rcx)))) := by
  refine ExecSteps.one_of_bytesAt ht hc (fun f => decode_double p.feat f left) ?_
  have hn : ¬ ((s.cpu.gpr.get rcx).setWidth 8).toNat % 64 > 64 := by omega
  cases left <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, ZellicX86.exec, execBits, Sem.shld, Sem.shrd,
      doubleShift, cross, count]
    trjitt_x86_req
    by_cases hz : ((s.cpu.gpr.get rcx).setWidth 8).toNat % 64 = 0
    · simp only [show (⟨1, by omega⟩ : ZellicX86.Reg) = rcx from rfl, hz, ↓reduceIte]
      trjitt_x86_req
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, ht, ?_, rfl, rfl, rfl⟩⟩
      change (s.cpu.gpr.rcx.setWidth 8).toNat % 64 = 0 at hz
      simp only [hz, ↓reduceIte, setWidth_64_self]
      rfl
    · simp only [show (⟨1, by omega⟩ : ZellicX86.Reg) = rcx from rfl, hz, hn, ↓reduceIte]
      trjitt_x86_req
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, ht], ?_, rfl, rfl, rfl⟩⟩
      change (s.cpu.gpr.rcx.setWidth 8).toNat % 64 ≠ 0 at hz
      simp only [hz, ↓reduceIte, setWidth_64_self]
      rfl)

#trjitt_verify_axioms decode_double
#trjitt_verify_axioms step_double
open X64FundedDivModRem.Native
open Trjitt.Backend.X64IsaLemmas

theorem full_count_matters :
    Kind.words .shl 1 2 128 0 = [1,3] ∧ Kind.words .shr 1 2 128 0 = [3,2] ∧
    Kind.words .shl 1 2 (128 &&& 127) 0 = [1,2] ∧ Kind.words .shr 1 2 (128 &&& 127) 0 = [1,2] := by
  decide

theorem count_eq (b : UInt64) : count b.toBitVec = b.toNat % 64 := by
  rw [count, BitVec.toNat_setWidth]
  change b.toNat % 256 % 64 = _
  omega

theorem joined (x y : UInt64) :
    (y.toBitVec ++ x.toBitVec).toNat = nat2 x y := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt x.toBitVec.isLt, Nat.add_comm]
  rfl

theorem cross_left (x y b : UInt64) (h : b.toNat < 64) :
    UInt64.ofBitVec (cross true x.toBitVec y.toBitVec (count b.toBitVec)) =
      Fn.shlHi.eval x y b 0 := by
  rw [count_eq, Nat.mod_eq_of_lt h]
  by_cases hz : b.toNat = 0
  · have he : b = 0 := UInt64.toNat_inj.mp hz
    rw [hz, he]; rfl
  rw [(words_eq (shl_nat2 x y b (by omega))).2]
  apply UInt64.toNat_inj.mp
  simp only [cross, hz, ↓reduceIte, UInt64.toNat_ofBitVec, BitVec.extractLsb'_toNat,
    BitVec.toNat_shiftLeft, joined, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, highW_toNat]
  omega

theorem cross_right (x y b : UInt64) (h : b.toNat < 64) :
    UInt64.ofBitVec (cross false x.toBitVec y.toBitVec (count b.toBitVec)) =
      Fn.shrLo.eval x y b 0 := by
  rw [count_eq, Nat.mod_eq_of_lt h]
  by_cases hz : b.toNat = 0
  · have he : b = 0 := UInt64.toNat_inj.mp hz
    rw [hz, he]; rfl
  apply UInt64.toNat_inj.mp
  rw [shrLo_toNat _ _ _ (by omega)]
  simp only [cross, hz, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_ofBitVec,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, joined, Nat.shiftRight_eq_div_pow]

def shift (left : Bool) (x y b : UInt64) : Answer :=
  let c := count b.toBitVec
  let z := UInt64.ofBitVec (cross left x.toBitVec y.toBitVec c)
  if left then
    let l := UInt64.ofBitVec (x.toBitVec <<< c)
    if b &&& 64 = 0 then ⟨l,z,false⟩ else ⟨0,l,false⟩
  else
    let h := UInt64.ofBitVec (y.toBitVec >>> c)
    if b &&& 64 = 0 then ⟨z,h,false⟩ else ⟨h,0,false⟩

theorem result_words_shl {s : Spec} {r : Regs} (hk : s.kind = .shl)
    (h : (s.arg r 2).toNat < 128) :
    s.ok r ∧ s.words r = (shift true (s.arg r 0) (s.arg r 1) (s.arg r 2)).words := by
  refine ⟨by simp [Spec.ok, hk, Kind.divides], ?_⟩
  have e (x b : UInt64) : UInt64.ofBitVec (x.toBitVec <<< count b.toBitVec) = x <<< (b &&& 63) := by
    apply UInt64.toNat_inj.mp
    rw [count_eq, shl_toNat, UInt64.toNat_ofBitVec, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rfl
  simp only [Spec.words, hk, Kind.words, shift, ↓reduceIte, e]
  by_cases hb : s.arg r 2 &&& 64 = 0
  · have hx := (and64 _).mp hb
    rw [ite_eq_left hb, cross_left _ _ _ (by omega)]
    simp only [Answer.words, Bool.false_eq_true, ↓reduceIte, Fn.eval, hb]
  · simp only [Answer.words, hb, ↓reduceIte, Bool.false_eq_true, Fn.eval]

theorem result_words_shr {s : Spec} {r : Regs} (hk : s.kind = .shr)
    (h : (s.arg r 2).toNat < 128) :
    s.ok r ∧ s.words r = (shift false (s.arg r 0) (s.arg r 1) (s.arg r 2)).words := by
  refine ⟨by simp [Spec.ok, hk, Kind.divides], ?_⟩
  have e (x b : UInt64) : UInt64.ofBitVec (x.toBitVec >>> count b.toBitVec) = x >>> (b &&& 63) := by
    apply UInt64.toNat_inj.mp
    rw [count_eq, shr_toNat, UInt64.toNat_ofBitVec, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  simp only [Spec.words, hk, Kind.words, shift, Bool.false_eq_true, ↓reduceIte, e]
  by_cases hb : s.arg r 2 &&& 64 = 0
  · have hx := (and64 _).mp hb
    rw [ite_eq_left hb, cross_right _ _ _ (by omega)]
    simp only [Answer.words, Bool.false_eq_true, ↓reduceIte, Fn.eval, hb]
  · simp only [Answer.words, hb, ↓reduceIte, Bool.false_eq_true, Fn.eval]

#trjitt_verify_axioms full_count_matters
#trjitt_verify_axioms count_eq
#trjitt_verify_axioms joined
#trjitt_verify_axioms cross_left
#trjitt_verify_axioms cross_right
#trjitt_verify_axioms result_words_shl
#trjitt_verify_axioms result_words_shr
/-! ## SHLD/SHRD and a conditional limb exchange -/

def selectBytes (d a : X64Reg) := test64ri32 rcx 64 ++ cmovcc64rr .ne d a

def select (g : Gprs) (d a : X64Reg) : Gprs :=
  if g.rcx &&& 64 = 0 then g else g.set d (g.get a)

theorem select_run (pr : Profile) (g : Gprs) (d a : X64Reg) :
    Runs pr (selectBytes d a) 2 g (select g d a) := by
  intro x ht hg hc
  unfold selectBytes at hc ⊢
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (step_test64ri32 pr x rcx 64 ht hc.append_left) ?_
  intro y hy
  refine (step_cmovcc64rr pr y .ne d a hy.base.tf_false
    (by rw [hy.base.rip_eq]; exact hy.base.bytesAt hc.append_right)).mono ?_
  intro z hz
  obtain ⟨af,hf⟩ := hy.flags
  have e := hy.base.trans hz
  rw [hy.base.rip_eq, addr_add_add, hy.base.gprs_eq, hf, hg] at e
  have flag (f : Rflags) (v : BitVec 64) :
      (f.arith v false false af).cond X64Cond.ne.code = !(v == 0) := by rfl
  rw [flag, show (64 : Int32).toBitVec.signExtend 64 = 64 from rfl] at e
  change StateAt x z _ (if (!(g.rcx &&& 64 == 0)) then _ else _) at e
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ite_not] at e
  exact e

def shReg (left : Bool) := if left then rax else rdx

def shiftBytes (byReg left : Bool) : List Byte :=
  mov64rr rax (lowReg byReg) ++ mov64rr rdx (highReg byReg) ++
  mov64rr rcx (X64FundedUdiv128.divisorReg byReg) ++ doubleBytes left ++
  shift64cl (if left then .shl else .shr) (shReg left) ++ mov32ri rbx 0 ++
  selectBytes (shReg (!left)) (shReg left) ++ selectBytes (shReg left) rbx

def afterDouble (left : Bool) (g : Gprs) :=
  g.set (if left then rdx else rax) (cross left g.rax g.rdx (count g.rcx))

theorem double_run (pr : Profile) (g : Gprs) (left : Bool) :
    Runs pr (doubleBytes left) 1 g (afterDouble left g) := by
  intro x ht hg hc
  subst g
  cases left <;> exact step_double pr x _ ht hc

theorem single_run (pr : Profile) (g : Gprs) (left : Bool) :
    let op := if left then X64ShiftOp.shl else .shr
    Runs pr (shift64cl op (shReg left)) 1 g
      (g.set (shReg left) (evalX64Shift op (g.get (shReg left)) (count g.rcx))) := by
  intro op x ht hg hc
  subst g
  exact step_shift64cl pr x op _ ht hc

def shiftFinish (g : Gprs) (left : Bool) (x y b : UInt64) :=
  place {g with rbx := 0, rcx := b.toBitVec} (shift left x y b)

theorem shift_run (pr : Profile) (g : Gprs) (s : Spec) (r : Regs) (left : Bool) :
    Runs pr (shiftBytes s.regs left) 10 (pin g r)
      (shiftFinish (pin g r) left (s.arg r 0) (s.arg r 1) (s.arg r 2)) := by
  let x := s.arg r 0
  let y := s.arg r 1
  let b := s.arg r 2
  have prep : Runs pr (mov64rr rax (lowReg s.regs) ++ mov64rr rdx (highReg s.regs) ++
      mov64rr rcx (X64FundedUdiv128.divisorReg s.regs)) 3 (pin g r)
      {pin g r with rax := x.toBitVec, rdx := y.toBitVec, rcx := b.toBitVec} := by
    unfold x y b Spec.arg
    cases s.regs <;> exact ((move pr _ _ _).seq (move pr _ _ _)).seq (move pr _ _ _)
  have seq := ((((prep.seq (double_run pr _ left)).seq (single_run pr _ left)).seq
    (zero pr _ rbx)).seq (select_run pr _ (shReg (!left)) (shReg left))).seq
    (select_run pr _ (shReg left) rbx)
  have he : (b.toBitVec &&& 64 = 0) ↔ b &&& 64 = 0 := UInt64.toBitVec_inj
  change Runs _ _ _ _ (shiftFinish _ _ x y b)
  unfold shiftFinish shift
  cases left <;> by_cases h : b &&& 64 = 0 <;>
    simp only [select, shReg, afterDouble, Gprs.set, Gprs.get, rax, rdx, rbx, rcx,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, he, h] at seq ⊢ <;> exact seq

#trjitt_verify_axioms select_run
#trjitt_verify_axioms double_run
#trjitt_verify_axioms single_run
#trjitt_verify_axioms shift_run

open X64FundedDivModRem

structure Kernel where
  bytes : List Byte
  steps : Nat
  answer : Answer
  shifts : Bool

def choose (s : Spec) (r : Regs) : Option Kernel :=
  match s.kind with
  | .divmod => if X64FundedDivModRem.fits s r then
      some ⟨divBytes s.regs false, 3, divAnswer s r, false⟩ else none
  | .rem =>
    let wide := decide (¬s.arg r 1 < s.arg r 2)
    if s.arg r 3 = 0 ∧ s.arg r 2 ≠ 0 then
      some ⟨remBytes s.regs wide, if wide then 7 else 5, remAnswer s r, false⟩ else none
  | .shl | .shr =>
    let left := decide (s.kind = .shl)
    if (s.arg r 2).toNat < 128 then
      some ⟨shiftBytes s.regs left, 10, shift left (s.arg r 0) (s.arg r 1) (s.arg r 2), true⟩
    else none
  | _ => none

def Kernel.out (k : Kernel) (g : Gprs) (s : Spec) (r : Regs) :=
  let start := pin g r
  place (if k.shifts then {start with rbx := 0, rcx := (s.arg r 2).toBitVec} else start) k.answer

theorem choose_sound {s : Spec} {r : Regs} {k : Kernel} (h : choose s r = some k)
    (pr : Profile) (g : Gprs) :
    (s.ok r ∧ s.words r = k.answer.words) ∧
    Runs pr k.bytes k.steps (pin g r) (k.out g s r) := by
  cases hk : s.kind <;> simp only [choose, hk, reduceCtorEq, decide_true, decide_false] at h
  all_goals first | contradiction | split at h
  all_goals first | contradiction | cases h
  case shl.isTrue => exact ⟨result_words_shl hk (by assumption), shift_run pr g s r true⟩
  case shr.isTrue => exact ⟨result_words_shr hk (by assumption), shift_run pr g s r false⟩
  case divmod.isTrue => exact divmod_exec pr g hk (by assumption)
  case rem.isTrue => rename_i he; exact rem_exec pr g hk he.1 he.2

#trjitt_verify_axioms choose_sound

/-! ## Standalone per-invocation lowering

Only the arithmetic prefix is reusable unchanged. The literal continuation
is specialized to the current invocation. Preparing it runs the bounded
effects expression once. The caller must dispatch it against the same input
snapshot and at the same stack bias. There is no cache keyed by PC alone.
-/
open Trjitt.Ir Trjitt.Decompile.MemFrame
open X64FundedMulti3.Native (Block commitWords)

structure Prepared where
  kernel : Kernel
  trace : Trace

def prepare (p : VerifiedProgram) (s : Spec) (fx : X64FundedUdiv128.Effects)
    (base : Nat) (e : VmState) : Option Prepared :=
  if room p s e then do
    let k ← choose s (regs e)
    let t ← capture p.cfg (regs e) e.mem fx
    if valid base e.mem.stack.data.size t.writes then some ⟨k,t⟩ else none
  else none

def Prepared.rest (a : Prepared) (pr : Profile) (base : Nat) (s : Spec) (e : VmState) :=
  materialize pr base a.kernel.answer s.regs a.trace.r (debit s (regs e)) a.trace.writes

def Prepared.bytes (a : Prepared) (pr : Profile) (base : Nat) (s : Spec) (e : VmState) :=
  a.kernel.bytes ++ (a.rest pr base s e).bytes

def Prepared.count (a : Prepared) (pr : Profile) (base : Nat) (s : Spec) (e : VmState) :=
  a.kernel.steps + (a.rest pr base s e).count

def emit (pr : Profile) (base : Nat) (s : Spec) (e : VmState) (o : Option Prepared) :=
  (o.map fun a => a.bytes pr base s e).getD []

variable {p : VerifiedProgram} {sys : SyscallHandler} {s : Spec} {f base : Nat}
  {pr : Profile} {x : State} {a : Prepared} {c e : VmState}

theorem miss {fx : X64FundedUdiv128.Effects}
    (h : prepare p s fx base e = none) :
    emit pr base s e (prepare p s fx base e) = [] ∧ ExecSteps pr 0 x (fun y => y = x) := by
  rw [h]
  exact ⟨rfl,ExecSteps.zero rfl⟩

theorem prepare_sound {fx : X64FundedUdiv128.Effects}
    (h : prepare p s fx base e = some a) :
    room p s e ∧ choose s (regs e) = some a.kernel ∧
    capture p.cfg (regs e) e.mem fx = some a.trace ∧
    valid base e.mem.stack.data.size a.trace.writes := by
  unfold prepare at h
  split at h
  · rename_i hg
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨k,hk,t,ht,h⟩ := h
    split at h
    · cases h; exact ⟨hg,hk,ht,by assumption⟩
    · cases h
  · cases h

theorem first_two (st : VmState) (n : Nat) (r : Regs) (m : GuestMem) :
    [(regs (leave st n r m)).get 0,(regs (leave st n r m)).get 1] = [r.r0,r.r1] := by
  have e : ∀ R : Regs, Regs.ofArray R.arr = R := fun _ => rfl
  unfold regs leave
  dsimp only
  rw [e]
  rfl

#trjitt_verify_axioms first_two
set_option maxHeartbeats 350000 in
/-- The same concrete trace determines all memory bytes and all volatile
    registers at both the VM and the x86 continuation. -/
theorem hit (hc : certifyAt p f = some s) (he : e.pc = f)
    (h : prepare p s (X64FundedUdiv128.compileEffects p f s.bound) base e = some a)
    (hg : x.cpu.gpr = pin x.cpu.gpr (regs e))
    (hr : x.cpu.gpr.r15 = e.cu.toBitVec)
    (hb : Block.Ready pr x (a.bytes pr base s e) (hostLog x.cpu.gpr.rbp base a.trace.writes)) :
    let t := leave e (debit s (regs e)) a.trace.r a.trace.m
    Exact p sys s a.kernel.answer.words e t ∧
    applyStores e.mem a.trace.writes = t.mem ∧
    valid base e.mem.stack.data.size a.trace.writes ∧
    ExecSteps pr (a.count pr base s e) x fun y =>
      StateAt (x.withMem (commitWords (hostLog x.cpu.gpr.rbp base a.trace.writes)
        x.proc.mm.mem)) y (x.cpu.rip.add (a.bytes pr base s e).length)
        (resume (a.kernel.out x.cpu.gpr s (regs e)) a.trace.r (debit s (regs e))) ∧
      y.cpu.gpr.r15 = t.cu.toBitVec := by
  obtain ⟨hg0,hk,ht,hv⟩ := prepare_sound h
  obtain ⟨hp,hf,hs,hbgt⟩ := room_sound (sys := sys) hg0
  obtain ⟨hw,hrun⟩ := choose_sound hk pr x.cpu.gpr
  obtain ⟨hfx,hm⟩ := capture_sound ht
  have hx := funded hc he hf hs hp hw hbgt
  unfold returnedState at hx
  dsimp only at hx
  rw [hfx] at hx
  have out : s.regs = true → a.kernel.answer.words = [a.trace.r.r0,a.trace.r.r1] :=
    fun hreg => (hx.output.inRegs hreg).trans (first_two ..)
  let u := if a.kernel.shifts then
      {pin x.cpu.gpr (regs e) with rbx := 0, rcx := (s.arg (regs e) 2).toBitVec}
    else pin x.cpu.gpr (regs e)
  have hu : u.rbp = x.cpu.gpr.rbp ∧ u.r15 = x.cpu.gpr.r15 := by
    unfold u; split <;> exact ⟨rfl,rfl⟩
  have code : Block.Ready pr x (a.bytes pr base s e) (hostLog u.rbp base a.trace.writes) := by
    rw [hu.1]; exact hb
  have run := commit_exec (pr := pr) (g := pin x.cpu.gpr (regs e)) (x := x)
    (bs := a.kernel.bytes) (steps := a.kernel.steps) (byReg := s.regs) (r := a.trace.r) (u := u) (a := a.kernel.answer) (n := debit s (regs e))
    (xs := a.trace.writes) (base := base) hrun hg out code
  dsimp only at run
  rw [hu.1] at run
  refine ⟨hx,hm,hv,run.mono ?_⟩
  intro y hy
  refine ⟨hy,?_⟩
  rw [hy.gprs_eq]
  change u.r15 - BitVec.ofNat 64 (debit s (regs e)) =
    (e.cu - Int64.ofInt (debit s (regs e))).toBitVec
  rw [hu.2,hr,Int64.toBitVec_sub,Int64.toBitVec_ofInt,BitVec.ofInt_natCast]

theorem direct_hit {ir : PackedIrProg}
    (hv : verifyProgramWithConfig ir.version ir.rawText ir.entryPc ir.cfg = .ok p)
    (hsz : ir.rawText.size / 8 + 1 < 2^32)
    (hc : certifyAt p f = some s) (hi : Fetch p c.pc (.callImm f))
    (hok : CallOk p c f) (hl : ¬c.cu ≤ 0)
    (h : prepare p s (X64FundedUdiv128.compileEffects p f s.bound) base (enterCall p c f) = some a)
    (hg : x.cpu.gpr = pin x.cpu.gpr (regs (enterCall p c f)))
    (hr : x.cpu.gpr.r15 = (enterCall p c f).cu.toBitVec)
    (hb : Block.Ready pr x (a.bytes pr base s (enterCall p c f))
      (hostLog x.cpu.gpr.rbp base a.trace.writes)) :
    let entry := enterCall p c f
    let n := debit s (regs entry)
    let t := leave entry n a.trace.r a.trace.m
    let src := liftVerifiedProgramWithRaw p ir.rawText
    t.pc = c.pc + 1 ∧ t.frames = c.frames ∧ Reaches p sys c (n+1) t ∧
    (∀ fuel, packedSemantics.runFuel src sys (fuel + (n+1)) c = packedSemantics.runFuel src sys fuel t) ∧
    applyStores c.mem a.trace.writes = t.mem ∧
    Post (vm p sys) s a.kernel.answer.words (regs entry) c.mem (regs t) t.mem ∧
    ExecSteps pr (a.count pr base s entry) x fun y =>
      StateAt (x.withMem (commitWords (hostLog x.cpu.gpr.rbp base a.trace.writes)
        x.proc.mm.mem)) y (x.cpu.rip.add (a.bytes pr base s entry).length)
        (resume (a.kernel.out x.cpu.gpr s (regs entry)) a.trace.r n) ∧
      y.cpu.gpr.r15 = t.cu.toBitVec := by
  obtain ⟨hx,hm,_,run⟩ := hit (sys := sys) hc rfl h hg hr hb
  have reach := Reaches.cons (step_call hi hl hok) hx.run
  refine ⟨?_,?_,reach,fun fuel => ?_,hm,hx.output,run⟩
  · rw [hx.returned.pc]; simp [enterCall]
  · rw [hx.returned.frames]; simp [enterCall]
  · rw [verifyProgramWithConfig_liftWithRaw_eq_sbpf _ _ _ _ _ hv hsz,
        verifyProgramWithConfig_liftWithRaw_eq_sbpf _ _ _ _ _ hv hsz]
    exact reach fuel

#trjitt_verify_axioms miss
#trjitt_verify_axioms prepare_sound
#trjitt_verify_axioms hit
#trjitt_verify_axioms direct_hit

/-- Arithmetic for a caller which normalizes its count before dispatch. For
    an unmodified helper, choose tests the *original* operand. -/
theorem masked (x y b : UInt64) (left : Bool) :
    let k := b &&& 127
    let v := if left then nat2 x y * 2^k.toNat else nat2 x y / 2^k.toNat
    (shift left x y k).words = [lowW v,highW v] := by
  intro k v
  have h : k.toNat < 128 := by
    rw [show k.toNat = b.toNat % 128 by
      rw [show k = b &&& 127 from rfl, UInt64.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 7]
    omega
  let r : Regs := ⟨0,x,y,k,0,0,0,0,0,0,0⟩
  cases left with
  | true =>
    let s : Spec := ⟨.shl,true,0,0,{}⟩
    exact (result_words_shl (s := s) (r := r) rfl h).2.symm.trans (words_shl x y k 0 h)
  | false =>
    let s : Spec := ⟨.shr,true,0,0,{}⟩
    exact (result_words_shr (s := s) (r := r) rfl h).2.symm.trans (words_shr x y k 0 h)

#trjitt_verify_axioms masked

/-! ## Composition of the branch chain and the prepared body -/
open X64FundedMulti3.Native (Write)
open_private Trjitt.Backend.X64FundedMulti3.Native.Block.Ready.tail
  from Trjitt.Backend.X64FundedMulti3

private theorem hot_suffix (hot : List Byte) (cs : List Check) :
    ∃ pre, guarded hot cs = pre ++ hot := by
  induction cs with
  | nil => exact ⟨[],rfl⟩
  | cons c cs ih =>
    obtain ⟨pre,he⟩ := ih
    refine ⟨c.cmp ++ jccRel32 c.cc (Int32.ofInt (guarded hot cs).length) ++ pre,?_⟩
    simp only [guarded,he,List.append_assoc]

private theorem hot_ready {v : State} {body trailer : List Byte} {cs : List Check}
    {ws : List Write} {cold : Addr}
    (hb : Block.Ready pr x (guarded (body ++ trailer) cs) ws)
    (he : x.cpu.rip.add (guarded (body ++ trailer) cs).length = cold)
    (hv : StateAt x v v.cpu.rip x.cpu.gpr)
    (hd : v.cpu.rip.add (body ++ trailer).length = cold) :
    Block.Ready pr v body ws := by
  obtain ⟨pre,eq⟩ := hot_suffix (body ++ trailer) cs
  rw [eq] at hb he
  rw [List.length_append, ← addr_add_add, ← hd] at he
  have ip : v.cpu.rip = x.cpu.rip.add pre.length := by
    have hx := congrArg (fun a => a - BitVec.ofNat 64 (body ++ trailer).length) he.symm
    simpa only [Addr.add, BitVec.add_sub_cancel] using hx
  have step : StateAt x v (x.cpu.rip.add pre.length) x.cpu.gpr := by rw [← ip]; exact hv
  have h := tail hb step
  exact ⟨h.tf,h.ac,h.priv,h.code.append_left,h.writable,
    fun w hw i hi => h.separate w hw i (by rw [List.length_append]; omega)⟩

def Prepared.stub (a : Prepared) (pr : Profile) (base : Nat) (s : Spec) (e : VmState)
    (trailer : List Byte) : List Byte :=
  let wide := s.kind == .rem && !(s.arg (regs e) 1 < s.arg (regs e) 2)
  guarded (a.bytes pr base s e ++ trailer) (checks s wide)

theorem resume_leave (g : Gprs) (st : VmState) (n : Nat) (r : Regs) (m : GuestMem) :
    resume g (regs (leave st n r m)) n = resume g r n := by
  have e : ∀ R : Regs, Regs.ofArray R.arr = R := fun _ => rfl
  unfold regs leave
  dsimp only
  rw [e]
  simp only [resume, pin, Regs.set_6, Regs.set_7, Regs.set_8, Regs.set_9, Regs.set_10]

#trjitt_verify_axioms resume_leave

set_option maxHeartbeats 400000 in
/-- On rejection all GPRs and all process memory agree with entry. On success
    execution is poised at the trailer with the exact VM effects and debit.
    A standalone harness may use a RET there or a caller may skip its cold call. -/
theorem guarded_direct {ir : PackedIrProg} {trailer : List Byte} {cold : Addr}
    (hv : verifyProgramWithConfig ir.version ir.rawText ir.entryPc ir.cfg = .ok p)
    (hsz : ir.rawText.size / 8 + 1 < 2^32)
    (hc : certifyAt p f = some s) (hi : Fetch p c.pc (.callImm f))
    (hok : CallOk p c f) (hl : ¬c.cu ≤ 0)
    (h : prepare p s (X64FundedUdiv128.compileEffects p f s.bound) base (enterCall p c f) = some a)
    (hg : x.cpu.gpr = pin x.cpu.gpr (regs (enterCall p c f)))
    (hr : x.cpu.gpr.r15 = (enterCall p c f).cu.toBitVec)
    (hb : Block.Ready pr x (a.stub pr base s (enterCall p c f) trailer)
      (hostLog x.cpu.gpr.rbp base a.trace.writes))
    (he : x.cpu.rip.add (a.stub pr base s (enterCall p c f) trailer).length = cold)
    (hn : Addr.canonical pr.feat.la57 cold = true)
    (hs : (a.stub pr base s (enterCall p c f) trailer).length < 2^31) :
    let entry := enterCall p c f
    let n := debit s (regs entry)
    let t := leave entry n a.trace.r a.trace.m
    let src := liftVerifiedProgramWithRaw p ir.rawText
    let wide := s.kind == .rem && !(s.arg (regs entry) 1 < s.arg (regs entry) 2)
    let bad := (checks s wide).any (Check.bad x.cpu.gpr)
    ExecReach pr x fun y => (bad = true ∧ StateAt x y cold x.cpu.gpr) ∨
      (bad = false ∧ y.cpu.rip.add trailer.length = cold ∧ t.pc = c.pc + 1 ∧ t.frames = c.frames ∧
       Reaches p sys c (n+1) t ∧
       (∀ fuel, packedSemantics.runFuel src sys (fuel + (n+1)) c = packedSemantics.runFuel src sys fuel t) ∧
       applyStores c.mem a.trace.writes = t.mem ∧
       Post (vm p sys) s a.kernel.answer.words (regs entry) c.mem (regs t) t.mem ∧
       StateAt (x.withMem (commitWords (hostLog x.cpu.gpr.rbp base a.trace.writes)
         x.proc.mm.mem)) y y.cpu.rip (resume (a.kernel.out x.cpu.gpr s (regs entry)) (regs t) n) ∧
       y.cpu.gpr.r15 = t.cu.toBitVec) := by
  intro entry n t src wide bad
  let cs := checks s wide
  let body := a.bytes pr base s entry
  refine (guard_exec (hot := body ++ trailer) cs hb.tf hb.code he hn hs).trans ?_
  rintro v (failed | ⟨pass,hd,hv'⟩)
  · exact .refl (.inl failed)
  have ready : Block.Ready pr v body (hostLog v.cpu.gpr.rbp base a.trace.writes) := by
    rw [hv'.gprs_eq]
    exact hot_ready (cs := cs) (trailer := trailer) hb he hv' hd
  obtain ⟨pc,frames,reach,packed,mem,out,exec⟩ := direct_hit (sys := sys) (ir := ir)
    (x := v) hv hsz hc hi hok hl h (by rw [hv'.gprs_eq]; exact hg)
    (by rw [hv'.gprs_eq]; exact hr) ready
  refine (ExecReach.of_steps exec).mono ?_
  rintro y ⟨hy,bill⟩
  have hip : y.cpu.rip.add trailer.length = cold := by
    rw [hy.rip_eq, addr_add_add, ← List.length_append]; exact hd
  rw [hv'.gprs_eq, hv'.proc_eq, ← hy.rip_eq] at hy
  let m := commitWords (hostLog x.cpu.gpr.rbp base a.trace.writes) x.proc.mm.mem
  have step : StateAt (x.withMem m) (v.withMem m) v.cpu.rip x.cpu.gpr :=
    ⟨by simp only [State.withMem,hv'.proc_eq], hv'.pkru_eq, rfl, hv'.tf_false,
     hv'.gprs_eq, hv'.vec_eq, hv'.thread_eq, hv'.acdf_eq⟩
  refine .inr ⟨pass,hip,pc,frames,reach,packed,mem,out,?_,bill⟩
  unfold t
  rw [resume_leave]
  exact step.trans hy

#trjitt_verify_axioms hot_suffix
#trjitt_verify_axioms hot_ready
#trjitt_verify_axioms guarded_direct

end Trjitt.Backend.X64FundedShift128
