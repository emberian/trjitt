-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedUdiv128
import Trjitt.Tactics.OpenPrivate
import Trjitt.Backend.X64FundedMulti3
import Trjitt.Backend.X64FundedMulti3Guards
import Trjitt.Backend.FrameGuest

/-!
# Unsigned division with remainder and wide modulus

The short path needs a one-word quotient. The two-DIV path needs only a
nonzero one-word divisor. Both use the finite expression from X64FundedUdiv128
for observable effects and the checked, operand-dependent body charge.
-/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedDivModRem

open Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile
open Trjitt.Decompile.MemFrame Trjitt.Decompile.Summary Trjitt.Decompile.Udiv128
open Trjitt.Backend.X64FundedUdiv128 (DivResult divq divq_exact result charge charge_eq
  Values Effects compileEffects)
open_private Trjitt.Backend.X64FundedUdiv128.product Trjitt.Backend.X64FundedUdiv128.finish
  from Trjitt.Backend.X64FundedUdiv128

abbrev fits := X64FundedUdiv128.fits

theorem result_words_divmod {s : Spec} {r : Regs} (hk : s.kind = .divmod) (h : fits s r) :
    s.ok r ∧ s.words r = [(result s r).quot, 0, (result s r).rem, 0] := by
  simp only [fits, X64FundedUdiv128.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hd : nat2 (s.arg r 2) (s.arg r 3) = (s.arg r 2).toNat := by simp [h.1, nat2]
  have hq := (divq_exact (s.arg r 0) _ _ h.2).2.1
  have hp : 0 < (s.arg r 2).toNat := by have := UInt64.lt_iff_toNat_lt.mp h.2; omega
  have hr := Nat.lt_trans (Nat.mod_lt (nat2 (s.arg r 0) (s.arg r 1)) hp) (s.arg r 2).toNat_lt
  refine ⟨fun _ => by rw [hd]; omega, ?_⟩
  simp only [Spec.words, hk, Kind.words, hd, highW, Nat.div_eq_of_lt hq, Nat.div_eq_of_lt hr]
  rfl

def rem2 (lo hi d : UInt64) : UInt64 :=
  (divq lo (divq hi 0 d).rem d).rem

theorem reduce_high (lo hi d : UInt64) :
    nat2 lo hi % d.toNat = nat2 lo (hi % d) % d.toNat := by
  unfold nat2
  rw [UInt64.toNat_mod, Nat.add_mod, Nat.add_mod lo.toNat (2^64 * (hi.toNat % d.toNat)),
    Nat.mul_mod_mod]

theorem rem2_exact (lo hi d : UInt64) (hd : d ≠ 0) :
    0 < d.toNat ∧ (divq hi 0 d).rem = hi % d ∧ (divq hi 0 d).rem < d ∧
    nat2 hi 0 / d.toNat < 2^64 ∧ nat2 lo (divq hi 0 d).rem / d.toNat < 2^64 ∧
    (rem2 lo hi d).toNat = nat2 lo hi % d.toNat := by
  have hn : 0 < d := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hd (UInt64.toNat_inj.mp h))
  have h1 := divq_exact hi 0 d hn
  have h2 := divq_exact lo _ _ h1.2.2.2.2.1
  have he : (divq hi 0 d).rem = hi % d := by
    apply UInt64.toNat_inj.mp
    rw [h1.2.2.2.1, UInt64.toNat_mod]; simp [nat2]
  refine ⟨UInt64.lt_iff_toNat_lt.mp hn, he, h1.2.2.2.2.1, h1.2.1, h2.2.1, ?_⟩
  rw [rem2, h2.2.2.2.1, he, ← reduce_high]

theorem rem2_short (lo hi d : UInt64) (h : hi < d) :
    rem2 lo hi d = (divq lo hi d).rem := by
  have e := divq_exact lo hi d h
  exact UInt64.toNat_inj.mp ((rem2_exact _ _ _ e.1).2.2.2.2.2.trans e.2.2.2.1.symm)

theorem result_words_rem {s : Spec} {r : Regs} (hk : s.kind = .rem)
    (hu : s.arg r 3 = 0) (hd : s.arg r 2 ≠ 0) :
    s.ok r ∧ s.words r = [rem2 (s.arg r 0) (s.arg r 1) (s.arg r 2), 0] := by
  have he : nat2 (s.arg r 2) (s.arg r 3) = (s.arg r 2).toNat := by simp [hu, nat2]
  have hx := rem2_exact (s.arg r 0) (s.arg r 1) _ hd
  have hr := Nat.lt_trans (Nat.mod_lt (nat2 (s.arg r 0) (s.arg r 1)) hx.1) (s.arg r 2).toNat_lt
  refine ⟨fun _ => by rw [he]; have := hx.1; omega, ?_⟩
  simp only [Spec.words, hk, Kind.words, he, highW, Nat.div_eq_of_lt hr]
  congr 1
  apply UInt64.toNat_inj.mp
  rw [lowW_toNat, Nat.mod_eq_of_lt hr, hx.2.2.2.2.2]

#trjitt_verify_axioms result_words_divmod
#trjitt_verify_axioms reduce_high
#trjitt_verify_axioms rem2_exact
#trjitt_verify_axioms rem2_short
#trjitt_verify_axioms result_words_rem

/-! ## One certificate interpretation for both ABIs and arbitrary output widths -/

def debit (s : Spec) (r : Regs) : Nat :=
  (charge s.cost).eval (operands (s.arg r 0) (s.arg r 1) (s.arg r 2) (s.arg r 3))

theorem debit_eq (s : Spec) (r : Regs) : debit s r = s.steps r := charge_eq _ _

def returnedState (cfg : AgaveConfig) (s : Spec) (fx : Effects) (st : VmState) : VmState :=
  let x := fx.eval cfg (regs st) st.mem
  leave st (debit s (regs st)) x.1 x.2

structure Exact (p : VerifiedProgram) (sys : SyscallHandler) (s : Spec)
    (w : List UInt64) (st t : VmState) : Prop where
  bounded : debit s (regs st) ≤ s.bound
  run : Reaches p sys st (debit s (regs st)) t
  returned : Returned st t
  balance : t.cu = st.cu - Int64.ofInt (debit s (regs st))
  size : t.regs.size = 11
  output : Post (vm p sys) s w (regs st) st.mem (regs t) t.mem

variable {p : VerifiedProgram} {sys : SyscallHandler} {s : Spec} {f : Nat} {st : VmState}
  {w : List UInt64}

theorem funded (hc : certifyAt p f = some s)
    (he : st.pc = f) (hf : 0 < st.frames.size) (hs : st.regs.size = 11)
    (hp : Pre (vm p sys) s.depth s.len st ((regs st).get 10) ((regs st).get 1) st.mem)
    (h : s.ok (regs st) ∧ s.words (regs st) = w) (hb : Budget st s.bound) :
    Exact p sys s w st (returnedState p.cfg s (compileEffects p f s.bound) st) := by
  subst f
  let pcs := (needs p st.pc).flatMap fun t => (dfs p reach {} ({}, none) t).1.toList
  have pre : Pre (product p sys pcs) s.depth s.len st ((regs st).get 10) ((regs st).get 1) st.mem :=
    ⟨hp.low, hp.high, hp.frames, hp.room, hp.fits, hp.out, hp.apart⟩
  obtain ⟨n, t, r, m, hn, hle, hgo, hx, hpost⟩ :=
    certifyAt_sound (product p sys pcs) hc st (regs st) st.mem pre h.1
  rw [h.2] at hpost
  have post : Post (vm p sys) s w (regs st) st.mem r m :=
    ⟨⟨hpost.frame.loads, hpost.frame.ok, hpost.frame.own⟩, hpost.inRegs, hpost.inMem⟩
  have fx : (compileEffects p st.pc s.bound).eval p.cfg (regs st) st.mem = ((r,m) : Values) :=
    hgo.2 1 _ (finish hx _ _) s.bound (by omega)
  have e : debit s (regs st) = n+1 := (debit_eq ..).trans hn.symm
  unfold returnedState
  dsimp only
  rw [fx]
  refine ⟨by omega, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, post.of_leave⟩
  rw [e]
  exact return_at hf hs hb hle hgo.1 hx

theorem direct {ir : PackedIrProg} {c : VmState}
    (hv : verifyProgramWithConfig ir.version ir.rawText ir.entryPc ir.cfg = .ok p)
    (hsz : ir.rawText.size / 8 + 1 < 2^32)
    (hc : certifyAt p f = some s) (hi : Fetch p c.pc (.callImm f))
    (hok : CallOk p c f) (hl : ¬c.cu ≤ 0)
    (hs : (enterCall p c f).regs.size = 11)
    (hp : Pre (vm p sys) s.depth s.len (enterCall p c f)
      ((regs (enterCall p c f)).get 10) ((regs (enterCall p c f)).get 1) c.mem)
    (h : s.ok (regs (enterCall p c f)) ∧ s.words (regs (enterCall p c f)) = w)
    (hb : Budget (enterCall p c f) s.bound) :
    let e := enterCall p c f
    let t := returnedState p.cfg s (compileEffects p f s.bound) e
    let n := debit s (regs e) + 1
    let src := liftVerifiedProgramWithRaw p ir.rawText
    Exact p sys s w e t ∧ t.pc = c.pc + 1 ∧ t.frames = c.frames ∧ Reaches p sys c n t ∧
    ∀ fuel, packedSemantics.runFuel src sys (fuel + n) c = packedSemantics.runFuel src sys fuel t := by
  have hf : 0 < (enterCall p c f).frames.size := by simp [enterCall]
  have hx := funded hc rfl hf hs hp h hb
  have hr := Reaches.cons (step_call hi hl hok) hx.run
  refine ⟨hx, ?_, ?_, hr, fun fuel => ?_⟩
  · rw [hx.returned.pc]; simp [enterCall]
  · rw [hx.returned.frames]; simp [enterCall]
  · rw [verifyProgramWithConfig_liftWithRaw_eq_sbpf _ _ _ _ _ hv hsz,
        verifyProgramWithConfig_liftWithRaw_eq_sbpf _ _ _ _ _ hv hsz]
    exact hr fuel

#trjitt_verify_axioms debit_eq
#trjitt_verify_axioms funded
#trjitt_verify_axioms direct
/-! ## Native register kernels

RAX and RDX hold either adjacent words or the two nonzero limbs of a
four-word answer. The continuation alone owns stores and the CU subtraction.
-/
namespace Native
open ZellicX86 Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open X64FundedUdiv128 (divisorReg hardware)

structure Answer where
  lo : UInt64
  hi : UInt64
  four : Bool := false

def Answer.words (a : Answer) : List UInt64 :=
  if a.four then [a.lo,0,a.hi,0] else [a.lo,a.hi]

def pin (g : Gprs) (r : Regs) : Gprs :=
  { g with rbx := r.r0.toBitVec, rdi := r.r1.toBitVec, rsi := r.r2.toBitVec,
           r8 := r.r3.toBitVec, r9 := r.r4.toBitVec, r10 := r.r5.toBitVec }

def place (g : Gprs) (a : Answer) : Gprs :=
  { g with rax := a.lo.toBitVec, rdx := a.hi.toBitVec }

def Runs (pr : Profile) (bs : List Byte) (n : Nat) (g g' : Gprs) : Prop :=
  ∀ x : State, x.cpu.rflags.tf = false → x.cpu.gpr = g → BytesAt pr.feat x x.cpu.rip bs →
    ExecSteps pr n x (fun y => StateAt x y (x.cpu.rip.add bs.length) g')

variable {pr : Profile} {g g' g'' : Gprs} {bs cs : List Byte} {n k : Nat}

theorem Runs.seq (a : Runs pr bs n g g') (b : Runs pr cs k g' g'') :
    Runs pr (bs ++ cs) (n+k) g g'' := by
  intro x ht hg hc
  refine ExecSteps.trans (a x ht hg hc.append_left) ?_
  intro y hy
  refine (b y hy.tf_false hy.gprs_eq (by rw [hy.rip_eq]; exact hy.bytesAt hc.append_right)).mono ?_
  intro z hz
  rw [List.length_append, ← addr_add_add, ← hy.rip_eq]
  exact hy.trans hz

theorem move (pr : Profile) (g : Gprs) (d a : X64Reg) :
    Runs pr (mov64rr d a) 1 g (g.set d (g.get a)) := by
  intro x ht hg hc
  subst g
  exact step_mov64rr pr x d a ht hc

theorem zero (pr : Profile) (g : Gprs) (d : X64Reg) :
    Runs pr (mov32ri d 0) 1 g (g.set d 0) := by
  intro x ht hg hc
  subst g
  exact step_mov32ri pr x d 0 ht hc

theorem divide (pr : Profile) (g : Gprs) (reg : Bool) (lo hi d : UInt64)
    (ha : g.rax = lo.toBitVec) (hh : g.rdx = hi.toBitVec)
    (hd : g.get (divisorReg reg) = d.toBitVec) (h : hi < d) :
    Runs pr (div64 (divisorReg reg)) 1 g
      ((g.set rax (divq lo hi d).quot.toBitVec).set rdx (divq lo hi d).rem.toBitVec) := by
  intro x ht hg hc
  subst g
  exact hardware pr x reg lo hi d ht ha hh hd h hc

def lowReg (byReg : Bool) : X64Reg := if byReg then rdi else rsi
def highReg (byReg : Bool) : X64Reg := if byReg then rsi else r8

def divBytes (byReg reduce : Bool) : List Byte :=
  let prep := if reduce then
    mov64rr rax (highReg byReg) ++ mov32ri rdx 0 ++ div64 (divisorReg byReg)
    else mov64rr rdx (highReg byReg)
  prep ++ mov64rr rax (lowReg byReg) ++ div64 (divisorReg byReg)

def remBytes (byReg reduce : Bool) : List Byte :=
  divBytes byReg reduce ++ mov64rr rax rdx ++ mov32ri rdx 0

def divAnswer (s : Spec) (r : Regs) : Answer := ⟨(result s r).quot, (result s r).rem, true⟩
def remAnswer (s : Spec) (r : Regs) : Answer :=
  ⟨rem2 (s.arg r 0) (s.arg r 1) (s.arg r 2), 0, false⟩

theorem div_run (pr : Profile) (g : Gprs) (s : Spec) (r : Regs) (h : s.arg r 1 < s.arg r 2) :
    Runs pr (divBytes s.regs false) 3 (pin g r) (place (pin g r) (divAnswer s r)) := by
  let a := move pr (pin g r) rdx (highReg s.regs)
  refine (a.seq (move pr _ rax (lowReg s.regs))).seq
    (divide pr _ s.regs (s.arg r 0) (s.arg r 1) (s.arg r 2) ?_ ?_ ?_ h)
  all_goals simp only [Spec.arg]; cases s.regs <;> rfl

theorem divmod_exec (pr : Profile) (g : Gprs) {r : Regs} (hk : s.kind = .divmod)
    (h : fits s r) :
    (s.ok r ∧ s.words r = (divAnswer s r).words) ∧
    Runs pr (divBytes s.regs false) 3 (pin g r) (place (pin g r) (divAnswer s r)) := by
  refine ⟨result_words_divmod hk h, div_run _ _ _ _ ?_⟩
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

theorem rem_run (pr : Profile) (g : Gprs) (s : Spec) (r : Regs)
    (hd : s.arg r 2 ≠ 0) :
    let wide := decide (¬s.arg r 1 < s.arg r 2)
    Runs pr (remBytes s.regs wide) (if wide then 7 else 5) (pin g r)
      (place (pin g r) (remAnswer s r)) := by
  have hx := rem2_exact (s.arg r 0) (s.arg r 1) _ hd
  by_cases h : s.arg r 1 < s.arg r 2
  · simp only [h, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      remAnswer, rem2_short _ _ _ h]
    exact ((div_run pr g s r h).seq (move pr _ rax rdx)).seq (zero pr _ rdx)
  · simp only [h, not_false_eq_true, decide_true, ↓reduceIte]
    have hp := ((move pr (pin g r) rax (highReg s.regs)).seq (zero pr _ rdx)).seq
      (divide pr _ s.regs (s.arg r 1) 0 (s.arg r 2)
        (by simp only [Spec.arg]; cases s.regs <;> rfl) rfl
        (by simp only [Spec.arg]; cases s.regs <;> rfl) (UInt64.lt_iff_toNat_lt.mpr hx.1))
    have hq := (hp.seq (move pr _ rax (lowReg s.regs))).seq
      (divide pr _ s.regs (s.arg r 0) (divq (s.arg r 1) 0 (s.arg r 2)).rem (s.arg r 2)
        (by simp only [Spec.arg]; cases s.regs <;> rfl) rfl
        (by simp only [Spec.arg]; cases s.regs <;> rfl) hx.2.2.1)
    exact (hq.seq (move pr _ rax rdx)).seq (zero pr _ rdx)

theorem rem_exec (pr : Profile) (g : Gprs) {r : Regs} (hk : s.kind = .rem)
    (hu : s.arg r 3 = 0) (hd : s.arg r 2 ≠ 0) :
    let wide := decide (¬s.arg r 1 < s.arg r 2)
    (s.ok r ∧ s.words r = (remAnswer s r).words) ∧
    Runs pr (remBytes s.regs wide) (if wide then 7 else 5) (pin g r)
      (place (pin g r) (remAnswer s r)) :=
  ⟨result_words_rem hk hu hd, rem_run pr g s r hd⟩

#trjitt_verify_axioms Runs.seq
#trjitt_verify_axioms move
#trjitt_verify_axioms zero
#trjitt_verify_axioms divide
#trjitt_verify_axioms div_run
#trjitt_verify_axioms divmod_exec
#trjitt_verify_axioms rem_run
#trjitt_verify_axioms rem_exec
end Native

/-- Guard after the ordinary CALL charge. Check the deepest possible nested
    frame, including for a path that happens to call no other helper. -/
def room (p : VerifiedProgram) (s : Spec) (e : VmState) : Bool :=
  let sp := ((regs e).get 10).toNat
  let dst := ((regs e).get 1).toNat
  let base := e.mem.stack.vaddr.toNat
  let top := base + e.mem.stack.data.size
  decide (p.cfg.enableStackFrameGaps = false ∧ e.mem.stack.writable = true ∧ top < 2^64 ∧
    base + 4096 ≤ sp ∧ sp + s.depth * (bump p).toNat ≤ top ∧
    e.frames.size + s.depth < p.cfg.maxCallDepth ∧
    (s.len = 0 ∨ base ≤ dst ∧ dst + s.len + 4096 ≤ sp) ∧
    0 < e.frames.size ∧ e.regs.size = 11 ∧ (s.bound : Int) ≤ e.cu.toInt)

theorem room_sound (h : room p s st) :
    Pre (vm p sys) s.depth s.len st ((regs st).get 10) ((regs st).get 1) st.mem ∧
    0 < st.frames.size ∧ st.regs.size = 11 ∧ Budget st s.bound := by
  obtain ⟨a,b,c,d,e,f,g,j⟩ := of_decide_eq_true h
  exact ⟨Pre.contiguous a b c d e f g, j⟩

#trjitt_verify_axioms room_sound

/-! ## Reifying the finite product's ordered stack effects

The compiler keeps the exact store order. A failed translation produces
no bytes. In particular, an address outside the writable stack does not
become a displacement by truncating a guest address.
-/
namespace Native
open ZellicX86 Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open X64FundedMulti3.Native (Block Code Write commitWords)

abbrev Stores := List (Nat × UInt64)

def applyStores : GuestMem → Stores → GuestMem
  | m, [] => m
  | m, (i,x)::xs => applyStores (writeRegionBytes m .stack i .b8 x) xs

theorem apply_append (m : GuestMem) (xs ys : Stores) :
    applyStores m (xs ++ ys) = applyStores (applyStores m xs) ys := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih => cases a; rw [List.cons_append, applyStores, applyStores]; exact ih _

structure Trace where
  r : Regs
  m : GuestMem
  writes : Stores

def capture (cfg : AgaveConfig) (r : Regs) (m : GuestMem) : Effects → Option Trace
  | .done => some ⟨r,m,[]⟩
  | .assign d v k => capture cfg (r.set d (v r)) m k
  | .read d a w k => capture cfg (r.set d ((m.loadWithCfg cfg w (a r)).getD 0)) m k
  | .choose c t f => if c r then capture cfg r m t else capture cfg r m f
  | .write a v k => do
    guard (!cfg.enableStackFrameGaps && m.stack.writable)
    let i ← m.stack.offsetOf (a r) MemWidth.b8.bytes
    let t ← capture cfg r (writeRegionBytes m .stack i .b8 (v r)) k
    return {t with writes := (i,v r) :: t.writes}
  | .scope sp b k => do
    let u ← capture cfg (r.set 10 (sp r)) m b
    let t ← capture cfg (back u.r r) u.m k
    return {t with writes := u.writes ++ t.writes}

theorem capture_sound {cfg : AgaveConfig} {r : Regs} {m : GuestMem} {fx : Effects} {t : Trace}
    (h : capture cfg r m fx = some t) :
    fx.eval cfg r m = (t.r,t.m) ∧ applyStores m t.writes = t.m := by
  induction fx generalizing r m t with
  | done => rw [capture] at h; cases h; exact ⟨rfl,rfl⟩
  | assign d v k ih => rw [Effects.eval]; exact ih h
  | read d a w k ih => rw [Effects.eval]; exact ih h
  | choose c t f ih jh =>
    rw [capture] at h
    rw [Effects.eval]
    split at h <;> rename_i he
    · rw [ite_eq_left he]; exact ih h
    · rw [ite_eq_right he]; exact jh h
  | write a v k ih =>
    simp only [capture, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Bool.and_eq_true,
      Bool.not_eq_true', pure, Pure.pure] at h
    split at h
    · rename_i he
      obtain ⟨_,_,i,hi,u,hu,eq⟩ := h
      cases eq
      rw [Effects.eval, FrameGuest.store_stack (mw := .b8) (x := v r) he.1 he.2 hi]
      simp only [Option.getD_some, applyStores]
      exact ih hu
    · obtain ⟨_,hx,_⟩ := h; cases hx
  | scope sp b k ib ik =>
    simp only [capture, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
    obtain ⟨u,hu,v,hv,eq⟩ := h
    cases eq
    obtain ⟨e,h1⟩ := ib hu
    obtain ⟨e',h2⟩ := ik hv
    simp only [Effects.eval, e, e', apply_append, h1, h2, and_self]

#trjitt_verify_axioms apply_append
#trjitt_verify_axioms capture_sound

/-- A word displacement is relative to the byte of the host stack in RBP. -/
def disp (base i : Nat) : Int32 := Int32.ofInt ((i : Int) - (base : Int))

def hostLog (rbpVal : Addr) (base : Nat) (xs : Stores) : List Write :=
  xs.map fun (i,x) => (rbpVal + (disp base i).toBitVec.signExtend 64, x.toBitVec)

def lit (pr : Profile) (d : X64Reg) (x : UInt64) : Code pr :=
  ⟨mov64ri d x, 1, fun g => g.set d x.toBitVec, fun s ht hc => step_mov64ri pr s d x ht hc⟩

def mov (pr : Profile) (d a : X64Reg) : Code pr :=
  ⟨mov64rr d a, 1, fun g => g.set d (g.get a), fun s ht hc => step_mov64rr pr s d a ht hc⟩

def bill (pr : Profile) (n : Nat) : Code pr :=
  (lit pr rcx (UInt64.ofNat n)).thenDo
    ⟨alu64rr .sub r15 rcx, 1, fun g => g.set r15 (g.r15 - g.rcx),
      fun s ht hc => step_alu64rr pr s .sub (by decide) r15 rcx ht hc⟩

def restore (pr : Profile) (byReg : Bool) (r : Regs) (n : Nat) : Code pr :=
  let pair := if byReg then (mov pr rbx rax).thenDo (mov pr rdi rdx)
    else (lit pr rbx r.r0).thenDo (lit pr rdi r.r1)
  pair.thenDo <| (lit pr rsi r.r2).thenDo <| (lit pr r8 r.r3).thenDo <|
    (lit pr r9 r.r4).thenDo <| (lit pr r10 r.r5).thenDo (bill pr n)

/-- Use hardware limbs for matching stores, including stores inside nested
    calls. A distinct volatile or scratch value comes from the product. -/
def materialize (pr : Profile) (base : Nat) (a : Answer) (byReg : Bool) (r : Regs) (n : Nat) :
    Stores → Block pr
  | [] => .math (restore pr byReg r n) .done
  | (i,x) :: xs =>
    let rest := materialize pr base a byReg r n xs
    if x = a.lo then .put (disp base i) rax rest
    else if x = a.hi then .put (disp base i) rdx rest
    else .math (lit pr rcx x) (.put (disp base i) rcx rest)

def resume (g : Gprs) (r : Regs) (n : Nat) : Gprs :=
  { pin g r with rcx := BitVec.ofNat 64 n, r15 := g.r15 - BitVec.ofNat 64 n }

theorem materialize_eq (pr : Profile) (g : Gprs) (base : Nat) (a : Answer) (byReg : Bool)
    (r : Regs) (n : Nat) (xs : Stores)
    (hout : byReg = true → a.words = [r.r0,r.r1]) :
    let b := materialize pr base a byReg r n xs
    b.writes (place g a) = hostLog g.rbp base xs ∧ b.finish (place g a) = resume (place g a) r n := by
  induction xs generalizing g with
  | nil =>
    cases byReg
    · exact ⟨rfl,rfl⟩
    · specialize hout rfl
      unfold Answer.words at hout
      split at hout
      · simp at hout
      · simp only [List.cons.injEq] at hout
        obtain ⟨he,hf,_⟩ := hout
        unfold place
        rw [he,hf]
        exact ⟨rfl,rfl⟩
  | cons w xs ih =>
    obtain ⟨i,x⟩ := w
    simp only [materialize]
    split
    · rename_i hx
      subst x
      exact ⟨congrArg (List.cons _) (ih g).1, (ih g).2⟩
    · split
      · rename_i hx
        subst x
        exact ⟨congrArg (List.cons _) (ih g).1, (ih g).2⟩
      · exact ⟨congrArg (List.cons _) (ih {g with rcx := x.toBitVec}).1,
          (ih {g with rcx := x.toBitVec}).2⟩

#trjitt_verify_axioms materialize_eq
end Native

namespace Native
open ZellicX86 Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open X64FundedMulti3.Native (Block Write commitWords)
open_private Trjitt.Backend.X64FundedMulti3.Native.Block.Ready.tail
  Trjitt.Backend.X64FundedMulti3.Native.Block.subrun from Trjitt.Backend.X64FundedMulti3

def valid (base len : Nat) (xs : Stores) : Bool :=
  xs.all fun w => decide (w.1 + 8 ≤ len ∧
    (disp base w.1).toBitVec.signExtend 64 = BitVec.ofNat 64 w.1 - BitVec.ofNat 64 base)

theorem address_eq {xs : Stores} {base len : Nat} (ptr : Addr) (h : valid base len xs) :
    hostLog (ptr.add base) base xs = xs.map fun w => (ptr.add w.1,w.2.toBitVec) := by
  apply List.map_congr_left
  rintro ⟨i,x⟩ hi
  have he := (of_decide_eq_true (List.all_eq_true.mp h _ hi)).2
  dsimp only at he ⊢
  rw [he, Addr.add, Addr.add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 base),
    BitVec.sub_add_cancel]

theorem commit_exec {pr : Profile} {g u : Gprs} {bs : List Byte} {steps : Nat}
    {x : State} {a : Answer} {base n : Nat} {r : Regs} {byReg : Bool} {xs : Stores}
    (hrun : Runs pr bs steps g (place u a))
    (hg : x.cpu.gpr = g)
    (hout : byReg = true → a.words = [r.r0,r.r1])
    (hc : Block.Ready pr x (bs ++ (materialize pr base a byReg r n xs).bytes)
      (hostLog u.rbp base xs)) :
    let b := materialize pr base a byReg r n xs
    ExecSteps pr (steps + b.count) x fun y =>
      StateAt (x.withMem (commitWords (hostLog u.rbp base xs) x.proc.mm.mem)) y
        (x.cpu.rip.add (bs ++ b.bytes).length) (resume (place u a) r n) := by
  let b := materialize pr base a byReg r n xs
  have hw : b.writes (place u a) = hostLog u.rbp base xs := (materialize_eq pr u base a byReg r n xs hout).1
  have hf : b.finish (place u a) = resume (place u a) r n := (materialize_eq pr u base a byReg r n xs hout).2
  refine ExecSteps.trans (hrun x hc.tf hg hc.code.append_left) ?_
  intro v hv
  have ready : Block.Ready pr v b.bytes (b.writes (place u a)) := by
    rw [hw]; exact tail hc hv
  have exec := b.exec v _ hv.gprs_eq ready
  rw [hw, hf] at exec
  exact exec.mono fun _ he => subrun (cs := b.bytes) hv he

#trjitt_verify_axioms address_eq
#trjitt_verify_axioms commit_exec
end Native

namespace Native
open ZellicX86 Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64RunKit Trjitt.Backend.X64OpSimLatch Trjitt.Backend.X64IsaLemmas
open Trjitt.Decompile.Udiv128
open_private Trjitt.Backend.X64FundedMulti3.Native.Here
  Trjitt.Backend.X64FundedMulti3.Native.Here.mk
  Trjitt.Backend.X64FundedMulti3.Native.Here.branch
  Trjitt.Backend.X64FundedMulti3.Native.Here.kept
  Trjitt.Backend.X64FundedMulti3.Native.Here.dest from Trjitt.Backend.X64FundedMulti3Guards

/-! ## Read-only preflight

The standalone ABI passes the unsigned caller depth in RCX. All rejecting
branches target the first byte after the supplied hot span. Include the
return or skip in that span. The tests do not modify even a scratch GPR.
-/
inductive Check where
  | imm (d : X64Reg) (i : Int32) (c : JmpCond) (h : c ≠ .set)
  | reg (d a : X64Reg) (c : JmpCond) (h : c ≠ .set)

def Check.cmp : Check → List Byte
  | .imm d i .. => alu64ri32 .cmp d i
  | .reg d a .. => alu64rr .cmp d a

def Check.cc : Check → X64Cond
  | .imm _ _ c _ | .reg _ _ c _ => jmpCondToX64 c

def Check.bad (g : Gprs) : Check → Bool
  | .imm d i c _ => evalJcc64 c (UInt64.ofBitVec (g.get d)) (sext32To64 i)
  | .reg d a c _ => evalJcc64 c (UInt64.ofBitVec (g.get d)) (UInt64.ofBitVec (g.get a))

theorem Check.test (pr : Profile) (g : Gprs) (c : Check) :
    FlagInsn pr c.cmp g c.cc (c.bad g) := by
  cases c with
  | imm d i c h => exact flag_cmp64ri pr c h i (x := UInt64.ofBitVec (g.get d)) rfl
  | reg d a c h =>
    exact flag_cmp64rr pr c h (x := UInt64.ofBitVec (g.get d)) (y := UInt64.ofBitVec (g.get a)) rfl rfl

def checks (s : Spec) (wide : Bool) : List Check :=
  let d := X64FundedUdiv128.divisorReg s.regs
  let top := if s.regs then r9 else r10
  let hi := highReg s.regs
  [.imm r15 (Int32.ofInt s.bound) .slt (by decide),
   .imm rcx (Int32.ofInt (63 - s.depth : Nat)) .ge (by decide)] ++
    match s.kind with
    | .divmod => [.imm top 0 .ne (by decide), .reg hi d .ge (by decide)]
    | .rem => [.imm top 0 .ne (by decide), .imm d 0 .eq (by decide)] ++
        (if wide then [] else [.reg hi d .ge (by decide)])
    | .shl | .shr => [.imm d 128 .ge (by decide)]
    | _ => [.reg d d .eq (by decide)]

def guarded (hot : List Byte) : List Check → List Byte
  | [] => hot
  | c::cs =>
    let rest := guarded hot cs
    c.cmp ++ (jccRel32 c.cc (Int32.ofInt rest.length) ++ rest)

private theorem guard_chain {pr : Profile} {x y : State} {cold : Addr} {hot : List Byte}
    (cs : List Check) (h : Here pr x y cold x.cpu.gpr (guarded hot cs)) :
    ExecReach pr y fun z =>
      (cs.any (Check.bad x.cpu.gpr) = true ∧ StateAt x z cold x.cpu.gpr) ∨
      (cs.any (Check.bad x.cpu.gpr) = false ∧ Here pr x z cold x.cpu.gpr hot) := by
  induction cs generalizing y with
  | nil => exact .refl (.inr ⟨rfl,h⟩)
  | cons c cs ih =>
    rw [guarded] at h
    refine (branch h (c.test pr x.cpu.gpr)).trans ?_
    rintro z (⟨e,hz⟩ | ⟨e,hz⟩)
    · exact .refl (.inl ⟨by simp [e],hz⟩)
    · simpa only [List.any_cons, e, Bool.false_or] using ih hz

theorem guard_exec {pr : Profile} {x : State} {cold : Addr} {hot : List Byte}
    (cs : List Check) (ht : x.cpu.rflags.tf = false)
    (hc : BytesAt pr.feat x x.cpu.rip (guarded hot cs))
    (he : x.cpu.rip.add (guarded hot cs).length = cold)
    (hn : Addr.canonical pr.feat.la57 cold = true) (hs : (guarded hot cs).length < 2^31) :
    ExecReach pr x fun y =>
      (cs.any (Check.bad x.cpu.gpr) = true ∧ StateAt x y cold x.cpu.gpr) ∨
      (cs.any (Check.bad x.cpu.gpr) = false ∧ y.cpu.rip.add hot.length = cold ∧
        StateAt x y y.cpu.rip x.cpu.gpr) := by
  have h : Here pr x x cold x.cpu.gpr (guarded hot cs) :=
    mk ⟨rfl,rfl,rfl,ht,rfl,rfl,rfl,rfl⟩ hc he hn hs
  exact (guard_chain cs h).mono fun _ hz => hz.imp_right fun ⟨e,hv⟩ =>
    ⟨e,dest hv,kept hv⟩

#trjitt_verify_axioms Check.test
#trjitt_verify_axioms guard_chain
#trjitt_verify_axioms guard_exec
end Native

end Trjitt.Backend.X64FundedDivModRem
