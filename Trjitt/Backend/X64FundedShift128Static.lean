-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedShift128
import Trjitt.Backend.X64Machine
import Trjitt.Ir.FastFrontend

/-!
# Static direct-call shifts

A site depends only on relocated code, packed slots, a bias and a frame
displacement. Check each of the three paths symbolically. The volatile
registers left by two versions of the right-shift helper differ even though
their return words coincide. No helper state is evaluated by the emitter.
-/
set_option autoImplicit false
namespace Trjitt.Backend.X64FundedShift128Static
open Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile Trjitt.Decompile.Summary
open X64FundedMulti3 (E Cursor Event Result put resultOf raw)
open X64FundedDivModRem.Native (Answer pin place Runs)
open X64FundedShift128 (shift shift_run shiftBytes shiftFinish)

structure Shape where
  byReg : Bool
  left : Bool
  /-- High store first for pointers, r4 contains low output on register SHR. -/
  alt : Bool
  deriving DecidableEq, Repr

def Shape.bound (q : Shape) : Nat := if q.left then 17 else 18

inductive Arm where
  | zero | mid | wide
  deriving DecidableEq

def arm (b : UInt64) : Arm :=
  if b &&& 64 = 0 then (if b = 0 then .zero else .mid) else .wide

def charge (q : Shape) : Arm → Nat
  | .zero => 7
  | .mid => q.bound
  | .wide => 10

def spec (q : Shape) : Udiv128.Spec :=
  ⟨if q.left then .shl else .shr, q.byReg, 0, q.bound, {}⟩

def amount (q : Shape) (r : Regs) := (spec q).arg r 2
def answer (q : Shape) (r : Regs) :=
  shift q.left ((spec q).arg r 0) ((spec q).arg r 1) (amount q r)

def debit (q : Shape) (r : Regs) := charge q (arm (amount q r))

theorem bounds (q : Shape) (a : Arm) : 1 ≤ charge q a ∧ charge q a ≤ q.bound := by
  cases a <;> cases h : q.left <;> simp [charge,Shape.bound,h]

def compute (op : AluOp) (x y : E) : Option E :=
  match op with
  | .mov => some y
  | .neg => some (.bin .neg x (.lit 0))
  | .and | .or | .lsh | .rsh => some (.bin op x y)
  | _ => none

private theorem compute_ok {op : AluOp} {x y z : E} (v : Version) (imm : Bool) (r : Regs)
    (h : compute op x y = some z) :
    evalAlu64 v op imm (x.val r) (y.val r) = some (z.val r) := by
  cases op <;> cases h <;> rfl

def advance (c : Cursor) : Insn → Option Cursor
  | .alu64Reg op d a =>
    (compute op (c.file d.toNat) (c.file a.toNat)).map fun z =>
      ⟨c.pc + 1, put c.file d z, c.todo⟩
  | .alu64Imm op d x =>
    (compute op (c.file d.toNat) (.lit (sext32To64 x))).map fun z =>
      ⟨c.pc + 1, put c.file d z, c.todo⟩
  | .stx .b8 d a o =>
    match c.todo with
    | .store b off v :: es =>
      if c.file d.toNat = b ∧ o = off ∧ c.file a.toNat = v then
        some ⟨c.pc+1, c.file, es⟩ else none
    | _ => none
  | .ja o => some ⟨jumpTargetPc c.pc o, c.file, c.todo⟩
  | .jcc64Imm j d o i =>
    match c.todo with
    | .test x (.lit 0) t :: es =>
      if (j = .eq ∨ j = .ne) ∧ c.file d.toNat = x ∧ i = 0 then
        some ⟨if (if j = .eq then t else !t) then jumpTargetPc c.pc o else c.pc+1,c.file,es⟩
      else none
    | _ => none
  | _ => none

/-- Test entries assert equality. Only the two final output stores are allowed. -/
def Effects (cfg : AgaveConfig) (r : Regs) : List Event → GuestMem → GuestMem → Prop
  | [], m, out => m = out
  | .store a o v :: es, m, out =>
    ∃ m', m.storeWithCfg cfg .b8 (ea (a.val r) o) (v.val r) = some m' ∧ Effects cfg r es m' out
  | .test a b t :: es, m, out =>
    (a.val r == b.val r) = t ∧ Effects cfg r es m out
  | _, _, _ => False

def slot (ir : PackedIrProg) (pc : Nat) : Option Insn := do
  let i ← raw ir.version ir.rawText pc
  if pc < ir.numSlots ∧ ir.getSlot pc = IrOpView.ofInsn i then some i else none

def walk (ir : PackedIrProg) (z : Result) : Nat → Cursor → Bool
  | 0, c => c.todo.isEmpty && decide (slot ir c.pc = some .exit) && decide (resultOf c.file = z)
  | n+1, c =>
    match slot ir c.pc with
    | some i => match advance c i with
      | some u => walk ir z n u
      | none => false
    | none => false

structure Path where
  result : Result
  lo : E
  hi : E
  tests : List Event

def path (q : Shape) (a : Arm) : Path :=
  let x := E.reg (if q.byReg then 1 else 2)
  let y := E.reg (if q.byReg then 2 else 3)
  let b := E.reg (if q.byReg then 3 else 4)
  let w := E.bin .and b (.lit 64)
  let c := E.bin .and b (.lit 63)
  let m := E.bin .and (.bin .neg b (.lit 0)) (.lit 63)
  let aux := E.bin .rsh x (if q.left then m else c)
  let lo := match a with
    | .zero => x
    | .mid => if q.left then .bin .lsh x c else .bin .or (.bin .lsh y m) aux
    | .wide => if q.left then .lit 0 else .bin .rsh y c
  let hi := match a with
    | .zero => y
    | .mid => if q.left then .bin .or (.bin .lsh y c) aux else .bin .rsh y c
    | .wide => if q.left then .bin .lsh x c else .lit 0
  let cnt := match a with | .zero => b | .mid => m | .wide => c
  let z : Result := if q.byReg then
      ⟨lo,hi,hi,cnt,if a = .mid then (if !q.left && q.alt then lo else aux) else .reg 4,.reg 5⟩
    else
      ⟨if a = .mid then (if q.left then aux else lo) else .reg 0,.reg 1,lo,hi,cnt,
        if a = .mid then c else w⟩
  let tests := if a = .wide then [Event.test w (.lit 0) false]
    else [Event.test w (.lit 0) true, .test b (.lit 0) (decide (a = .zero))]
  ⟨z,lo,hi,tests⟩

def stores (q : Shape) (a : Arm) : List Event :=
  let lo := Event.store (.reg 1) 0 (path q a).lo
  let hi := Event.store (.reg 1) 8 (path q a).hi
  if q.byReg then [] else if q.alt then [hi,lo] else [lo,hi]

def check (ir : PackedIrProg) (f : Nat) (q : Shape) (a : Arm) : Bool :=
  walk ir (path q a).result (charge q a - 1) ⟨f,E.reg,(path q a).tests ++ stores q a⟩

def certified (ir : PackedIrProg) (f : Nat) (q : Shape) : Bool :=
  check ir f q .zero && check ir f q .mid && check ir f q .wide

def guess (ir : PackedIrProg) (f : Nat) : Option Bool :=
  match raw ir.version ir.rawText f with
    | some (.alu64Reg .mov 0 1) => some true
    | some (.alu64Reg .mov 5 4) => some false
    | _ => none

def recognize (ir : PackedIrProg) (f : Nat) : Option Shape :=
  (guess ir f).bind fun reg =>
  [Shape.mk reg true false, ⟨reg,true,true⟩, ⟨reg,false,false⟩, ⟨reg,false,true⟩].find?
    (certified ir f)

def candidates (ir : PackedIrProg) : List Nat := Id.run do
  let mut fs : Std.HashSet Nat := {}
  for pc in [:ir.rawText.size / 8] do
    if ir.rawText[8*pc]! == 0x85 then
      if let .callImm f := ir.getSlot pc then fs := fs.insert f.toNat
  return fs.toList

def targets (ir : PackedIrProg) : List (Nat × Shape) :=
  (candidates ir).filterMap fun f => (recognize ir f).map (f, ·)

variable {p : VerifiedProgram} {sys : SyscallHandler} {ir : PackedIrProg} {q : Shape}
  {f : Nat} {s : VmState}

theorem recognize_sound (h : recognize ir f = some q) : certified ir f q = true := by
  unfold recognize at h
  obtain ⟨reg,_,h⟩ := Option.bind_eq_some_iff.mp h
  exact List.find?_some h

theorem checked (h : certified ir f q = true) (a : Arm) : check ir f q a = true := by
  simp only [certified,Bool.and_eq_true] at h
  cases a
  · exact h.1.1
  · exact h.1.2
  · exact h.2

#trjitt_verify_axioms bounds
#trjitt_verify_axioms compute_ok
#trjitt_verify_axioms recognize_sound
#trjitt_verify_axioms checked

private def Agrees (r : Regs) (c : Cursor) (R : Regs) : Prop :=
  ∀ i, R.get i = (c.file i).val r

private theorem put_ok {r R : Regs} {c : Cursor} (h : Agrees r c R) (d : Reg)
    (e : E) (es : List Event) :
    Agrees r ⟨c.pc + 1, put c.file d e, es⟩ (R.set d.toNat (e.val r)) := by
  intro i
  rw [Udiv128.Regs.get_set, h i]
  dsimp only [put]
  split <;> rfl

private theorem advance_sound {r R : Regs} {c u : Cursor} {i : Insn} {m out : GuestMem}
    {s : VmState} {k : Nat} (hf : Fetch p c.pc i) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0)
    (h : advance c i = some u) (ha : Agrees r c R) (he : Effects p.cfg r c.todo m out) :
    ∃ R' m', stepInsn p sys (St s c.pc k R m) = .cont (St s u.pc (k+1) R' m') ∧
      Agrees r u R' ∧ Effects p.cfg r u.todo m' out := by
  unfold advance at h
  split at h
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨_, _, aluR hf hl ?_, put_ok ha _ z _, he⟩
    rw [ha, ha]
    exact compute_ok _ _ _ hz
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨_, _, aluI hf hl ?_, put_ok ha _ z _, he⟩
    rw [ha]
    exact compute_ok _ _ _ hz
  · split at h
    · rename_i b off val es ht
      split at h
      · rename_i eq
        cases h
        rw [ht, Effects] at he
        obtain ⟨m', hw, hr⟩ := he
        refine ⟨R, m', store hf hl ?_, ha, hr⟩
        rw [ha, ha, eq.1, eq.2.1, eq.2.2]
        exact hw
      · cases h
    · cases h

  · cases h
    exact ⟨R,m,Udiv128.jump hf hl,ha,he⟩
  · split at h
    · rename_i x t es ht
      split at h
      · rename_i eq
        cases h
        rw [ht, Effects] at he
        refine ⟨R,m,?_,ha,he.2⟩
        obtain ⟨hj,hx,hi⟩ := eq
        rw [Udiv128.branchI hf hl, ha, hx, hi]
        have hh : (x.val r == 0) = t := he.1
        rw [← hh]; rcases hj with rfl | rfl <;> rfl
      · cases h
    · cases h
  · cases h

private theorem fetched (hd : Decoded p ir.version ir.rawText ir.version.staticSyscalls)
    {pc : Nat} {i : Insn} (h : slot ir pc = some i) : Fetch p pc i := by
  unfold slot at h
  obtain ⟨j,hj,he⟩ := Option.bind_eq_some_iff.mp h
  split at he
  · cases he
    unfold raw at hj
    split at hj
    · rename_i w hw
      split at hj
      · cases hj
      · rename_i hn
        apply hd.fetch hw hn
        cases hx : decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls <;> rw [hx] at hj <;> cases hj
        rfl
    · cases hj
  · cases he

private theorem walk_sound (hd : Decoded p ir.version ir.rawText ir.version.staticSyscalls)
    {s : VmState} (hf : 0 < s.frames.size) {r : Regs} {z : Result} {out : GuestMem} :
    ∀ {n k : Nat} {c : Cursor} {R : Regs} {m : GuestMem}, walk ir z n c = true →
      Budget s (k + n + 1) → Agrees r c R → Effects p.cfg r c.todo m out →
      Reaches p sys (St s c.pc k R m) (n + 1) (leave s (k+n+1) (z.regs r) out) := by
  intro n
  induction n with
  | zero =>
    intro k c R m h hb ha he
    simp only [walk, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨⟨ht, hx⟩, rfl⟩ := h
    rw [ht, Effects] at he
    subst m
    have eq : leave s (k+1) R out = leave s (k+1) ((resultOf c.file).regs r) out := by
      have e0 : R.r0 = _ := ha 0
      have e1 : R.r1 = _ := ha 1
      have e2 : R.r2 = _ := ha 2
      have e3 : R.r3 = _ := ha 3
      have e4 : R.r4 = _ := ha 4
      have e5 : R.r5 = _ := ha 5
      simp only [leave, Regs.set, Regs.arr, Result.regs, resultOf, e0, e1, e2, e3, e4, e5]
    rw [← eq]
    exact Reaches.cons (Summary.exit (fetched hd hx) (live hb (by omega)) hf) (Reaches.refl _)
  | succ n ih =>
    intro k c R m h hb ha he
    rw [walk] at h
    split at h
    · rename_i i hi
      split at h
      · rename_i u hu
        obtain ⟨R',m',hs,ha',he'⟩ := advance_sound (sys := sys) (fetched hd hi)
          (live hb (k := k) (by omega)) hu ha he
        rw [show k + (n+1) + 1 = k+1+n+1 by omega] at hb ⊢
        exact Reaches.cons hs (ih h hb ha' he')
      · cases h
    · cases h


#trjitt_verify_axioms put_ok
#trjitt_verify_axioms advance_sound
#trjitt_verify_axioms fetched
#trjitt_verify_axioms walk_sound

def route (q : Shape) (r : Regs) := path q (arm (amount q r))
def result (q : Shape) (r : Regs) := (route q r).result.regs r

def residual (q : Shape) (r : Regs) (b x : UInt64) (a : Answer) : Regs :=
  let c := b &&& 63
  let m := (0-b) &&& 63
  let cnt := if b &&& 64 = 0 then m else c
  let side := if q.left then x >>> m else if q.byReg && !q.alt then x >>> c else a.lo
  let keep := if q.byReg then r.r4 else r.r0
  let z := if b = 0 then keep else if b &&& 64 = 0 then side else keep
  if q.byReg then ⟨a.lo,a.hi,a.hi,cnt,z,r.r5,0,0,0,0,0⟩
  else ⟨z,r.r1,a.lo,a.hi,cnt,if b &&& 64 = 0 then c else b &&& 64,0,0,0,0,0⟩

private theorem dup (b : UInt64) : b &&& 63 &&& 63 = b &&& 63 := by
  rw [UInt64.and_assoc]; rfl

set_option maxHeartbeats 900000 in
private theorem route_eval (q : Shape) (r : Regs) :
    let b := amount q r
    let x := (spec q).arg r 0
    let a := (route q r)
    let w := Answer.mk (a.lo.val r) (a.hi.val r) false
    result q r = residual q r b x w := by

  rcases q with ⟨u,v,w⟩
  cases u <;> cases v <;> cases w <;>
    simp only [result,route,amount,spec,Udiv128.Spec.arg,arm,↓reduceIte,Bool.false_eq_true,
      show 1+2 = 3 from rfl,show 2+2 = 4 from rfl] <;>
    (split <;> try split) <;>
    simp_all [path,Result.regs,residual,E.val,evalAlu64,dup] <;> first | rfl | exact ⟨rfl,rfl⟩

#trjitt_verify_axioms dup
#trjitt_verify_axioms route_eval

set_option maxHeartbeats 700000 in
private theorem route_words (q : Shape) (r : Regs) :
    [(route q r).lo.val r,(route q r).hi.val r] = (spec q).words r := by
  rcases q with ⟨u,v,w⟩
  cases u <;> cases v <;>
    simp only [route,amount,spec,Udiv128.Spec.arg,arm,↓reduceIte,Bool.false_eq_true,
      show 1+2 = 3 from rfl,show 2+2 = 4 from rfl] <;>
    (split <;> try split) <;>
    simp_all [path,E.val,evalAlu64,dup,Udiv128.Spec.words,Udiv128.Spec.arg,
      Udiv128.Kind.words,Udiv128.Fn.eval,UInt64.or_comm]

theorem words (q : Shape) (r : Regs) (h : (amount q r).toNat < 128) :
    (route q r).lo.val r = (answer q r).lo ∧ (route q r).hi.val r = (answer q r).hi := by
  have e : (spec q).words r = (answer q r).words := by
    cases hl : q.left
    · rw [answer,hl]
      exact (X64FundedShift128.result_words_shr (s := spec q) (r := r) (by simp [spec,hl]) h).2
    · rw [answer,hl]
      exact (X64FundedShift128.result_words_shl (s := spec q) (r := r) (by simp [spec,hl]) h).2
  have e' := (route_words q r).trans e
  have two : (answer q r).four = false := by
    unfold answer X64FundedShift128.shift
    split <;> split <;> rfl
  simpa only [Answer.words,two,Bool.false_eq_true,↓reduceIte,List.cons.injEq,and_true] using e'

theorem result_eq (q : Shape) (r : Regs) (h : (amount q r).toNat < 128) :
    result q r = residual q r (amount q r) ((spec q).arg r 0) (answer q r) := by
  have hx := route_eval q r
  dsimp only at hx
  rw [(words q r h).1,(words q r h).2] at hx
  exact hx

def Output (q : Shape) (cfg : AgaveConfig) (r : Regs) (m out : GuestMem) :=
  Effects cfg r (stores q (arm (amount q r))) m out

private theorem tested {cfg : AgaveConfig} {r : Regs} {m out : GuestMem} (h : Output q cfg r m out) :
    Effects cfg r ((route q r).tests ++ stores q (arm (amount q r))) m out := by
  unfold route
  unfold Output at h
  let b := amount q r
  have eq : (E.reg (if q.byReg then 3 else 4)).val r = b := by
    unfold b amount spec Udiv128.Spec.arg
    cases q.byReg <;> rfl
  generalize hb : amount q r = z at h ⊢
  change r.get (if q.byReg then 3 else 4) = amount q r at eq
  rw [hb] at eq
  unfold arm at h ⊢
  split <;> (try split) <;>
    simp_all [path,Effects,E.val,evalAlu64]

#trjitt_verify_axioms route_words
#trjitt_verify_axioms words
#trjitt_verify_axioms result_eq
#trjitt_verify_axioms tested

def returned (p : VerifiedProgram) (q : Shape) (s : VmState) (f : Nat) (out : GuestMem) :=
  let t := enterCall p s f
  let r := Regs.ofArray t.regs
  leave t (debit q r) (result q r) out

theorem direct (hv : verifyProgramWithConfig ir.version ir.rawText ir.entryPc ir.cfg = .ok p)
    (hsz : ir.rawText.size / 8 + 1 < 2^32)
    (h : certified ir f q) (hc : Fetch p s.pc (.callImm f)) (ok : CallOk p s f)
    (sz : s.regs.size = 11) (hb : Budget s (q.bound + 1)) (out : GuestMem)
    (hm : Output q p.cfg (Regs.ofArray (enterCall p s f).regs) s.mem out) :
    let r := Regs.ofArray (enterCall p s f).regs
    let n := debit q r
    let u := returned p q s f out
    let src := liftVerifiedProgramWithRaw p ir.rawText
    Reaches p sys s (n+1) u ∧ u.pc = s.pc+1 ∧ u.frames = s.frames ∧ u.mem = out ∧
    u.cu.toInt = s.cu.toInt - (n+1 : Nat) ∧
    ∀ fuel, packedSemantics.runFuel src sys (fuel+(n+1)) s = packedSemantics.runFuel src sys fuel u := by
  let t := enterCall p s f
  let r := Regs.ofArray t.regs
  let n := debit q r
  have hn : 1 ≤ n ∧ n ≤ q.bound := bounds _ _
  have hcu : ¬s.cu ≤ 0 := by
    have hh := live hb (k := 0) (by omega)
    simpa using hh
  have hsize : t.regs.size = 11 := by simp [t, enterCall, sz]
  have he : St t f 0 r t.mem = t := by
    unfold St r
    rw [Regs.ofArray_arr hsize]
    simp [t, enterCall]
  have ht : Budget t n := by
    have hu := spent hb (k := 1) (by omega)
    change (n : Int) ≤ (s.cu - Int64.ofInt (1 : Nat)).toInt
    rw [hu]
    unfold Budget at hb
    omega
  have hw := checked h (arm (amount q r))
  unfold check at hw
  have hr := walk_sound (sys := sys) (s := t) (decoded_config _ hv).1 (by simp [t, enterCall]) hw
    (k := 0) (R := r) (m := t.mem) (r := r) (by change Budget t (0+(n-1)+1); rwa [show 0 + (n-1) + 1 = n by omega])
    (fun _ => rfl) (tested hm)
  change Reaches p sys (St t f 0 r t.mem) (n-1+1) (leave t (0+(n-1)+1) _ out) at hr
  rw [he, Nat.zero_add, Nat.sub_add_cancel (by omega : 1 ≤ n)] at hr
  have run : Reaches p sys s (n+1) (returned p q s f out) := .cons (step_call hc hcu ok) hr
  refine ⟨run,?_,?_,rfl,?_,?_⟩
  · simp [returned,leave,enterCall]
  · simp [returned,leave,enterCall]
  · change (s.cu - Int64.ofInt (1 : Nat) - Int64.ofInt n).toInt = _
    rw [sub_ofInt, Nat.add_comm, spent hb (by omega)]
  · intro fuel
    rw [verifyProgramWithConfig_liftWithRaw_eq_sbpf _ _ _ _ _ hv hsz,
        verifyProgramWithConfig_liftWithRaw_eq_sbpf _ _ _ _ _ hv hsz]
    exact run fuel

#trjitt_verify_axioms direct

namespace Native
open ZellicX86 Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64Proofs
open X64FundedMulti3.Native (Code Block Write commitWords)
open X64FundedDivModRem.Native (mov)
variable {pr : Profile}

private theorem self_move (g : Gprs) (d : X64Reg) : g.set d (g.get d) = g := by
  apply gprs_ext
  intro i
  by_cases h : d = i
  · subst i; rw [gprs_get_set_self]
  · rw [gprs_get_set_ne _ h]

def mux (g : Gprs) (d a : X64Reg) (b : Bool) :=
  g.set d (if b then g.get a else g.get d)

private theorem mux_eq (g : Gprs) (d a : X64Reg) (b : Bool) :
    (if b then g.set d (g.get a) else g) = mux g d a b := by
  cases b
  · exact (self_move ..).symm
  · rfl

def zeroPick (p : Profile) (b d a : X64Reg) : Code p where
  bytes := test64rr b b ++ cmovcc64rr .e d a
  count := 2
  run g := mux g d a (g.get b == 0)
  exec x ht hc := by
    refine ExecSteps.trans (n1 := 1) (n2 := 1) (step_test64rr p x b b ht hc.append_left) ?_
    intro y hy
    refine (step_cmovcc64rr p y .e d a hy.base.tf_false
      (by rw [hy.base.rip_eq]; exact hy.base.bytesAt hc.append_right)).mono ?_
    intro z hz
    obtain ⟨af,hf⟩ := hy.flags
    have e := hy.base.trans hz
    rw [hy.base.rip_eq,addr_add_add,hy.base.gprs_eq,hf,BitVec.and_self] at e
    have flag (f : Rflags) (v : BitVec 64) :
        (f.arith v false false af).cond X64Cond.e.code = (v == 0) := by rfl
    rw [flag,mux_eq] at e
    exact e

def widePick (p : Profile) (b d a : X64Reg) : Code p where
  bytes := test64ri32 b 64 ++ cmovcc64rr .ne d a
  count := 2
  run g := mux g d a (!(g.get b &&& 64 == 0))
  exec x ht hc := by
    refine ExecSteps.trans (n1 := 1) (n2 := 1) (step_test64ri32 p x b 64 ht hc.append_left) ?_
    intro y hy
    refine (step_cmovcc64rr p y .ne d a hy.base.tf_false
      (by rw [hy.base.rip_eq]; exact hy.base.bytesAt hc.append_right)).mono ?_
    intro z hz
    obtain ⟨af,hf⟩ := hy.flags
    have e := hy.base.trans hz
    rw [hy.base.rip_eq,addr_add_add,hy.base.gprs_eq,hf] at e
    have flag (f : Rflags) (v : BitVec 64) :
        (f.arith v false false af).cond X64Cond.ne.code = !(v == 0) := by rfl
    rw [flag,mux_eq] at e
    exact e

def small (p : Profile) (d : X64Reg) (n : UInt32) : Code p :=
  ⟨mov32ri d n,1,fun g => g.set d (n.toBitVec.setWidth 64),fun s => step_mov32ri p s d n⟩

def mask (p : Profile) (d : X64Reg) (n : Int32) : Code p :=
  ⟨alu64ri32 .and d n,1,fun g => g.set d (g.get d &&& n.toBitVec.signExtend 64),
    fun s => step_alu64ri32 p s .and (by decide) d n⟩

def negate (p : Profile) : Code p :=
  ⟨neg64 rcx,1,fun g => g.set rcx (0-g.rcx),fun s => step_neg64 p s rcx⟩

def spill (p : Profile) (d : X64Reg) : Code p :=
  ⟨shift64cl .shr d,1,fun g => g.set d (g.get d >>> X64FundedShift128.count g.rcx),
    fun s => step_shift64cl p s .shr d⟩

def pay (p : Profile) : Code p :=
  ⟨alu64rr .sub r15 rbx,1,fun g => g.set r15 (g.r15-g.rbx),
    fun s => step_alu64rr p s .sub (by decide) r15 rbx⟩

#trjitt_verify_axioms self_move
#trjitt_verify_axioms mux_eq
#trjitt_verify_axioms zeroPick
#trjitt_verify_axioms widePick

/-- The shift kernel needs a zero in RBX. Keep the incoming guest r0 in
    the dead r5 slot for both pointer paths that leave r0 unchanged. -/
def before (q : Shape) : List Byte :=
  if q.byReg then [] else mov64rr r10 rbx

def saved (q : Shape) (r : Regs) : Regs :=
  if q.byReg then r else {r with r5 := r.r0}

def middle (q : Shape) (g : Gprs) (r : Regs) : Gprs :=
  place {pin g (saved q r) with rbx := 0, rcx := (amount q r).toBitVec} (answer q r)

theorem core (p : Profile) (q : Shape) (g : Gprs) (r : Regs) :
    Runs p (before q ++ shiftBytes q.byReg q.left) (if q.byReg then 10 else 11)
      (pin g r) (middle q g r) := by
  rcases q with ⟨u,v,w⟩
  cases u
  · exact (X64FundedDivModRem.Native.move p (pin g r) r10 rbx).seq
      (shift_run p g (spec ⟨false,v,w⟩) {r with r5 := r.r0} v)
  · exact shift_run p g (spec ⟨true,v,w⟩) r v

def carry (p : Profile) (q : Shape) : Code p :=
  let x := if q.byReg then rdi else rsi
  let inv := (negate p).thenDo (mask p rcx 63)
  if q.left then inv.thenDo (spill p x)
  else if q.byReg && !q.alt then (spill p x).thenDo inv
  else (mov p x rax).thenDo inv

/-- The auxiliary value and the two count registers depend only on the
    input limbs and CL. Save the old auxiliary on both non-middle paths. -/
def clobbers (p : Profile) (q : Shape) : Code p :=
  let b := if q.byReg then r8 else r9
  let x := if q.byReg then rdi else rsi
  let y := if q.byReg then rsi else r8
  let old := if q.byReg then r9 else r10
  let last := if q.byReg then mov p r9 rdi else
    (mov p r10 y).thenDo <| (mov p y b).thenDo <| (mask p y 64).thenDo (widePick p b r10 y)
  (carry p q).thenDo <| (widePick p b x old).thenDo <| (zeroPick p b x old).thenDo <|
    (mov p y b).thenDo <| (mask p y 63).thenDo <| (widePick p b rcx y).thenDo last

def meter (p : Profile) (q : Shape) : Code p :=
  let b := if q.byReg then r8 else r9
  let y := if q.byReg then rsi else r8
  (small p rbx q.bound.toUInt32).thenDo <| (small p y 10).thenDo <|
    (widePick p b rbx y).thenDo <| (small p y 7).thenDo <|
    (zeroPick p b rbx y).thenDo (pay p)

def restore (p : Profile) (q : Shape) : Code p :=
  if q.byReg then
    (mov p r8 rcx).thenDo <| (mov p rbx rax).thenDo <| (mov p rdi rdx).thenDo (mov p rsi rdx)
  else
    (mov p r9 rcx).thenDo <| (mov p rbx rsi).thenDo <| (mov p rsi rax).thenDo (mov p r8 rdx)

def finish (p : Profile) (q : Shape) :=
  (clobbers p q).thenDo <| (meter p q).thenDo (restore p q)

def resumed (q : Shape) (g : Gprs) (r : Regs) (a : Answer) (n : Nat) : Gprs :=
  let u := place (pin g r) a
  {u with rcx := if q.byReg then r.r3.toBitVec else r.r4.toBitVec, r15 := g.r15 - BitVec.ofNat 64 n}

def adjusted (q : Shape) (g : Gprs) (r : Regs) (b : UInt64) (a : Answer) :=
  resumed q g
    (residual q r b (if q.byReg then r.r1 else r.r2) a) a (charge q (arm b))

private theorem shr_val (x b : UInt64) :
    x.toBitVec >>> X64FundedShift128.count b.toBitVec = (x >>> (b &&& 63)).toBitVec := by
  suffices UInt64.ofBitVec (x.toBitVec >>> X64FundedShift128.count b.toBitVec) = x >>> (b &&& 63) from congrArg UInt64.toBitVec this
  apply UInt64.toNat_inj.mp
  rw [X64FundedShift128.count_eq,Udiv128.shr_toNat,UInt64.toNat_ofBitVec,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rfl

private theorem shr_neg (x b : UInt64) :
    x.toBitVec >>> X64FundedShift128.count ((0 - b.toBitVec) &&& 63) =
      (x >>> ((0-b) &&& 63)).toBitVec := by
  change x.toBitVec >>> X64FundedShift128.count ((0-b) &&& 63).toBitVec = _
  rw [shr_val,dup]

/-- Word-level form of the fixed sequence. All three choices are CMOVs,
    including the 7/10/17 or 7/10/18 path cost. -/
def picked (q : Shape) (g : Gprs) (r : Regs) (b : UInt64) (a : Answer) :=
  let x := if q.byReg then r.r1 else r.r2
  let t := if q.left then x.toBitVec >>> X64FundedShift128.count ((0 - b.toBitVec) &&& 63)
    else if q.byReg && !q.alt then x.toBitVec >>> X64FundedShift128.count b.toBitVec else a.lo.toBitVec
  let old := if q.byReg then r.r4.toBitVec else r.r0.toBitVec
  let wide := !(b.toBitVec &&& 64 == 0)
  let z := b.toBitVec == 0
  let v := if z then old else if wide then old else t
  let n := if z then 7#64 else if wide then 10#64 else q.bound.toUInt32.toBitVec.setWidth 64
  let cnt := if wide then b.toBitVec &&& 63 else (0 - b.toBitVec) &&& 63
  let last := if wide then b.toBitVec &&& 64 else b.toBitVec &&& 63
  let u := place g a
  {u with rbx := if q.byReg then a.lo.toBitVec else v
          rdi := if q.byReg then a.hi.toBitVec else r.r1.toBitVec
          rsi := if q.byReg then a.hi.toBitVec else a.lo.toBitVec
          r8 := if q.byReg then cnt else a.hi.toBitVec
          r9 := if q.byReg then v else cnt
          r10 := if q.byReg then r.r5.toBitVec else last
          rcx := cnt, r15 := g.r15 - n}

set_option maxHeartbeats 800000 in
private theorem finish_val (p : Profile) (q : Shape) (g : Gprs) (r : Regs) (a : Answer) :
    (finish p q).run (place {pin g (saved q r) with rbx := 0, rcx := (amount q r).toBitVec} a) =
      picked q g r (amount q r) a := by
  rcases q with ⟨u,v,w⟩
  cases u <;> cases v <;> cases w <;>
    simp only [finish, clobbers, carry, restore, meter, Code.thenDo, mov, widePick, zeroPick,
      mux, small, mask, pay, negate, spill, Bool.false_eq_true, Bool.not_false, Bool.not_true,
      Bool.and_true, Bool.and_false, ↓reduceIte, Gprs.set, Gprs.get, rax, rbx, rdi, rsi, r8,
      r9, r10, rcx, rdx, r15] <;> rfl

private theorem picked_eq (q : Shape) (g : Gprs) (r : Regs) (b : UInt64) (a : Answer) :
    picked q g r b a = adjusted q g r b a := by
  have ez : (b.toBitVec == 0) = decide (b = 0) := by apply Bool.eq_iff_iff.mpr; simp; exact UInt64.toBitVec_inj
  have ew : (b.toBitVec &&& 64 == 0) = decide (b &&& 64 = 0) := by apply Bool.eq_iff_iff.mpr; simp; exact UInt64.toBitVec_inj
  unfold picked adjusted
  simp only [shr_neg,shr_val,ez,ew,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  by_cases hz : b = 0
  · subst b
    rcases q with ⟨u,v,w⟩
    cases u <;> rfl
  by_cases hw : b &&& 64 = 0
  · simp only [arm,residual,hw,hz,↓reduceIte,not_true_eq_false]
    rcases q with ⟨u,v,w⟩
    cases u <;> cases v <;> cases w <;> rfl
  · simp only [arm,residual,hw,hz,↓reduceIte,not_false_eq_true]
    rcases q with ⟨u,v,w⟩
    cases u <;> rfl

theorem finish_eq (p : Profile) (q : Shape) (g : Gprs) (r : Regs)
    (h : (amount q r).toNat < 128) :
    (finish p q).run (middle q g r) =
      resumed q g (result q r) (answer q r) (debit q r) := by
  rw [middle,finish_val,picked_eq,result_eq _ _ h]
  unfold adjusted
  cases hq : q.byReg <;> simp [spec,Udiv128.Spec.arg,hq,debit] <;> rfl

#trjitt_verify_axioms core
#trjitt_verify_axioms shr_val
#trjitt_verify_axioms shr_neg
#trjitt_verify_axioms finish_val
#trjitt_verify_axioms picked_eq
#trjitt_verify_axioms finish_eq

def commit (p : Profile) (q : Shape) (bias d : Int32) : Block p :=
  let k := Block.math (finish p q) .done
  let lo := bias + d
  let hi := bias + d + 8
  if q.byReg then k
  else if q.alt then .put hi rdx (.put lo rax k)
  else .put lo rax (.put hi rdx k)

def log (q : Shape) (bias d : Int32) (g : Gprs) (a : Answer) : List Write :=
  let lo := (g.rbp + (bias+d).toBitVec.signExtend 64,a.lo.toBitVec)
  let hi := (g.rbp + (bias+d+8).toBitVec.signExtend 64,a.hi.toBitVec)
  if q.byReg then [] else if q.alt then [hi,lo] else [lo,hi]

def bodyBytes (q : Shape) (bias d : Int32) : List Byte :=
  (before q ++ shiftBytes q.byReg q.left) ++
    (commit X64Machine.zellicBaseProfile q bias d).bytes

private theorem commit_eq (p : Profile) (q : Shape) (bias d : Int32) (g : Gprs) (r : Regs) :
    let b := commit p q bias d
    b.writes (middle q g r) = log q bias d g (answer q r) ∧
    b.finish (middle q g r) = (finish p q).run (middle q g r) := by
  simp only [commit,log]
  split <;> (try split) <;> exact ⟨rfl,rfl⟩

open_private Trjitt.Backend.X64FundedMulti3.Native.Block.Ready.tail
  Trjitt.Backend.X64FundedMulti3.Native.Block.Ready.write
  Trjitt.Backend.X64FundedMulti3.Native.Block.subrun from Trjitt.Backend.X64FundedMulti3

private theorem commit_bytes (p : Profile) (q : Shape) (bias d : Int32) :
    (before q ++ shiftBytes q.byReg q.left) ++ (commit p q bias d).bytes = bodyBytes q bias d := by
  rcases q with ⟨u,v,w⟩
  cases u <;> cases v <;> cases w <;> rfl

theorem body_exec {g : Gprs} {r : Regs} {bias d : Int32} {x : State}
    (hc : (amount q r).toNat < 128) (hg : x.cpu.gpr = pin g r)
    (hb : Block.Ready pr x (bodyBytes q bias d) (log q bias d g (answer q r))) :
    ExecReach pr x fun y =>
      StateAt (x.withMem (commitWords (log q bias d g (answer q r)) x.proc.mm.mem)) y
        (x.cpu.rip.add (bodyBytes q bias d).length) (resumed q g (result q r) (answer q r) (debit q r)) := by
  rw [← commit_bytes pr] at hb ⊢
  let b := commit pr q bias d
  refine (ExecReach.of_steps (core pr q g r x hb.tf hg hb.code.append_left)).trans ?_
  intro t ht
  obtain ⟨hw,hf⟩ := commit_eq pr q bias d g r
  have ready : Block.Ready pr t b.bytes (b.writes (middle q g r)) := by
    unfold b; rw [hw]; exact tail hb ht
  have run := b.exec t _ ht.gprs_eq ready
  unfold b at run
  rw [hw,hf,finish_eq _ _ _ _ hc] at run
  exact (ExecReach.of_steps run).mono fun _ hu => subrun (cs := b.bytes) ht hu

#trjitt_verify_axioms commit_eq
#trjitt_verify_axioms commit_bytes
#trjitt_verify_axioms body_exec

open Trjitt.Tactics Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64RunKit Trjitt.Backend.X64OpSimLatch Trjitt.Backend.X64Adequacy
open X64FundedMulti3.Native (Scratch)
open_private Trjitt.Backend.X64FundedMulti3.Native.Here
  Trjitt.Backend.X64FundedMulti3.Native.Here.mk
  Trjitt.Backend.X64FundedMulti3.Native.Here.branch
  Trjitt.Backend.X64FundedMulti3.Native.Here.load
  Trjitt.Backend.X64FundedMulti3.Native.Here.done
  Trjitt.Backend.X64FundedMulti3.Native.ptrBytes
  Trjitt.Backend.X64FundedMulti3.Native.depBytes
  Trjitt.Backend.X64FundedMulti3.Native.ptr_exec from Trjitt.Backend.X64FundedMulti3Guards

def countReg (q : Shape) := if q.byReg then r8 else r9

def guards (q : Shape) (d : Int32) (hot : Nat) : List Byte :=
  let ptr := if q.byReg then [] else ptrBytes d hot
  let dep := depBytes (ptr.length + hot)
  let budget := alu64ri32 .cmp r15 (Int32.ofInt q.bound) ++
    (jccRel32 .l (Int32.ofInt (dep.length + (ptr.length + hot))) ++ (dep ++ ptr))
  alu64ri32 .cmp (countReg q) 128 ++
    (jccRel32 .ae (Int32.ofInt (budget.length + hot)) ++ budget)

def guardedBytes (q : Shape) (bias d : Int32) :=
  let hot := bodyBytes q bias d ++ jmpRel8 10
  guards q d hot.length ++ hot

def eligible (ir : PackedIrProg) (q : Shape) (bias : Nat) (d : Int32) : Bool :=
  bias ≤ 3968 && !ir.version.manualStackFrameBump &&
  !ir.cfg.enableStackFrameGaps && ir.cfg.stackFrameSize == 4096 && ir.cfg.maxCallDepth == 64 &&
  (q.byReg || decide (-4096 ≤ d.toInt ∧ d.toInt ≤ -16))

def site (ir : PackedIrProg) (ts : List (Nat × Shape)) (bias : Nat)
    (start : Option Nat) (pc f : Nat) : Option (Shape × Int32) := do
  let first ← start
  let q ← ts.lookup f
  let d := if q.byReg then (0 : Int32) else
    match (X64MemCall.valuesAt ir first pc)[1]! with
    | .frame o => Int32.ofInt o
    | _ => 0
  if eligible ir q bias d then some (q,d) else none

def siteBytes (ir : PackedIrProg) (ts : List (Nat × Shape)) (bias : Nat)
    (start : Option Nat) (pc f : Nat) : List Byte :=
  match site ir ts bias start pc f with
  | some (q,d) => guardedBytes q (Int32.ofInt bias) d
  | none => []

def Passed (q : Shape) (g : Gprs) (depth : Nat) (fp : UInt64) (d : Int32) : Prop :=
  (UInt64.ofBitVec (g.get (countReg q))).toNat < 128 ∧
  (q.bound : Int) ≤ g.r15.toInt ∧ depth < 63 ∧
    (q.byReg = false → g.rdi = fp.toBitVec + d.toBitVec.signExtend 64)

variable {x y : State} {cold : Addr} {d bias : Int32} {fp : UInt64} {depth : Nat}

theorem guards_exec {p : Profile} {s : State} {endIp : Addr} {hot : List Byte} {q : Shape} {d : Int32} {sp : HostSpan} {o : Nat}
    {fp : UInt64} {depth : Nat}
    (ht : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hr : X86SpanPerm p.feat s sp .read) (hin : o + 48 ≤ sp.len)
    (hea : s.cpu.gpr.get rsp = Addr.add sp.base o)
    (hx : load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) 32) = fp.toBitVec)
    (hd : load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) 40) = BitVec.ofNat 64 depth)
    (hdn : depth < 2^64)
    (code : BytesAt p.feat s s.cpu.rip (guards q d hot.length ++ hot))
    (he : s.cpu.rip.add (guards q d hot.length ++ hot).length = endIp)
    (hc : Addr.canonical p.feat.la57 endIp = true)
    (hs : (guards q d hot.length ++ hot).length < 2^31) :
    ExecReach p s fun t => Scratch s t endIp ∨
      (Passed q s.cpu.gpr depth fp d ∧ Scratch s t (s.cpu.rip.add (guards q d hot.length).length)) := by
  let ptr := if q.byReg then [] else ptrBytes d hot.length
  let dep := depBytes (ptr.length + hot.length)
  let ip := s.cpu.rip.add (guards q d hot.length).length
  have hei : ip.add hot.length = endIp := by
    rw [List.length_append] at he
    exact (addr_add_add ..).trans he
  have h : Here p s s endIp s.cpu.gpr (guards q d hot.length ++ hot) :=
    mk ⟨rfl,rfl,rfl,ht,rfl,rfl,rfl,rfl⟩ code he hc hs
  let budget := alu64ri32 .cmp r15 (Int32.ofInt q.bound) ++
    (jccRel32 .l (Int32.ofInt (dep.length + (ptr.length + hot.length))) ++ (dep ++ ptr))
  change Here _ _ _ _ _ ((alu64ri32 .cmp (countReg q) 128 ++
    (jccRel32 .ae (Int32.ofInt (budget.length + hot.length)) ++ budget)) ++ hot) at h
  rw [List.append_assoc,List.append_assoc,← Int.natCast_add,← List.length_append] at h
  refine (branch h (flag_cmp64ri p .ge (by decide) 128
     (x := UInt64.ofBitVec (s.cpu.gpr.get (countReg q))) rfl)).trans ?_
  rintro y (⟨_,hy⟩ | ⟨hb,hy⟩)
  · exact .refl (.inl ⟨s.cpu.gpr.rax,hy⟩)
  have hc' : (UInt64.ofBitVec (s.cpu.gpr.get (countReg q))).toNat < 128 := by
    exact UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp (of_decide_eq_false hb))
  unfold budget at hy
  rw [List.append_assoc,List.append_assoc,List.append_assoc,
    ← Int.natCast_add,← Int.natCast_add,← List.length_append,← List.length_append] at hy
  refine (branch hy (flag_cmp64ri p .slt (by decide) _ (x := UInt64.ofBitVec s.cpu.gpr.r15) rfl)).trans ?_
  rintro t (⟨_, ht'⟩ | ⟨hcu, ht'⟩)
  · exact .refl (.inl ⟨s.cpu.gpr.rax, ht'⟩)
  have hu : (q.bound : Int) ≤ s.cpu.gpr.r15.toInt := by
    have a := Int64.le_iff_toInt_le.mp (Int64.not_lt.mp (of_decide_eq_false hcu))
    have b : (Int64.ofUInt64 (sext32To64 (Int32.ofInt q.bound))).toInt = (q.bound : Int) := by
      unfold Shape.bound; split <;> rfl
    rwa [b] at a
  rw [hea, addr_add_add] at hd
  unfold dep depBytes at ht'
  rw [List.append_assoc, List.append_assoc, ← List.length_append] at ht'
  refine (load ht' hac hr (by omega : o + 40 + 8 ≤ sp.len) ?_ hd).trans ?_
  · rw [hea, ← addr_add_add]; rfl
  intro u ha
  refine (branch ha (flag_cmp64ri p .ge (by decide) 63 (x := UInt64.ofNat depth) rfl)).trans ?_
  rintro v (⟨_, hv⟩ | ⟨hlt, hv⟩)
  · exact .refl (.inl ⟨_,hv⟩)
  have hdep : depth < 63 := by
    have a : ¬ (63 : UInt64) ≤ UInt64.ofNat depth := of_decide_eq_false hlt
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hdn] at a
    exact Nat.lt_of_not_ge a
  unfold ptr at hv
  split at hv
  · rename_i hreg
    exact .refl (.inr ⟨⟨hc',hu,hdep,by simp [hreg]⟩,done hv hei⟩)
  · exact (ptr_exec hv hac hr hin hea hx hei).mono (fun _ hv' =>
      hv'.imp_right fun ⟨eq,hh⟩ => ⟨⟨hc',hu,hdep,fun _ => eq⟩,hh⟩)

#trjitt_verify_axioms guards_exec

theorem targets_sound (h : (targets ir).lookup f = some q) : certified ir f q = true := by
  have mem : ∀ {l : List (Nat × Shape)}, l.lookup f = some q → (f,q) ∈ l := by
    intro l
    induction l with
    | nil => simp [List.lookup]
    | cons a l ih =>
      intro he
      simp only [List.lookup] at he
      split at he
      · rename_i eq
        cases he
        rw [beq_iff_eq.mp eq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih he)
  obtain ⟨z,_,e⟩ := List.mem_filterMap.mp (mem h)
  obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp e
  cases eq
  exact recognize_sound hv

theorem site_sound {start : Option Nat} {pc b : Nat}
    (h : site ir (targets ir) b start pc f = some (q,d)) :
    certified ir f q ∧ eligible ir q b d := by
  unfold site at h
  obtain ⟨first,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
  have pick (x : Int32) (e : (if eligible ir k b x then some (k,x) else none) = some (q,d)) :
      certified ir f q ∧ eligible ir q b d := by
    split at e
    · cases e; exact ⟨targets_sound hk,by assumption⟩
    · cases e
  exact pick _ h

private theorem after_writes {bs : List Byte} {ws : List Write}
    (h : Block.Ready pr x bs ws) :
    BytesAt pr.feat (x.withMem (commitWords ws x.proc.mm.mem)) x.cpu.rip bs := by
  induction ws generalizing x with
  | nil => exact h.code
  | cons a ws ih =>
    obtain ⟨ptr,v⟩ := a
    exact ih (write h)

private theorem skip {bs : List Byte} {ws : List Write} {g : Gprs}
    (hb : Block.Ready pr x (bs ++ jmpRel8 10) ws)
    (he : x.cpu.rip.add (bs ++ jmpRel8 10).length = cold)
    (hn : Addr.canonical pr.feat.la57 (cold.add 10) = true)
    (hy : StateAt (x.withMem (commitWords ws x.proc.mm.mem)) y (x.cpu.rip.add bs.length) g) :
    ExecReach pr y fun z =>
      StateAt (x.withMem (commitWords ws x.proc.mm.mem)) z (cold.add 10) g := by
  have ip : y.cpu.rip.add 2 + (10 : Int8).toBitVec.signExtend 64 = cold.add 10 := by
    rw [hy.rip_eq,addr_add_add,← he,List.length_append]
    rfl
  have code := hy.bytesAt (after_writes hb).append_right
  rw [← hy.rip_eq] at code
  refine (ExecReach.of_steps (step_jmpRel8 pr y 10 hy.tf_false (by rw [ip]; exact hn) code)).mono ?_
  intro z hz
  rw [ip,hy.gprs_eq] at hz
  exact hy.trans hz

structure Header (pr : Profile) (x : State) (depth : Nat) (fp : UInt64)
    (bs : List Byte) (cold : Addr) : Prop where
  tf : x.cpu.rflags.tf = false
  ac : x.cpu.rflags.ac = false
  span : ∃ sp : HostSpan, ∃ o : Nat, X86SpanPerm pr.feat x sp .read ∧ o+48 ≤ sp.len ∧
    x.cpu.gpr.get rsp = Addr.add sp.base o
  frame : load64 x.proc.mm.mem (Addr.add (x.cpu.gpr.get rsp) 32) = fp.toBitVec
  dep : load64 x.proc.mm.mem (Addr.add (x.cpu.gpr.get rsp) 40) = BitVec.ofNat 64 depth
  fits : depth < 2^64
  code : BytesAt pr.feat x x.cpu.rip bs
  endIp : x.cpu.rip.add bs.length = cold
  canonical : Addr.canonical pr.feat.la57 cold = true
  resume : Addr.canonical pr.feat.la57 (cold.add 10) = true
  small : bs.length < 2^31

theorem guarded_exec {r : Regs}
    (hg : x.cpu.gpr = pin x.cpu.gpr r)
    (hh : Header pr x depth fp (guardedBytes q bias d) cold)
    (hb : Passed q x.cpu.gpr depth fp d →
      Block.Ready pr x (guardedBytes q bias d) (log q bias d x.cpu.gpr (answer q r))) :
    ExecReach pr x fun z => Scratch x z cold ∨
      (Passed q x.cpu.gpr depth fp d ∧ (amount q r).toNat < 128 ∧
       StateAt (x.withMem (commitWords (log q bias d x.cpu.gpr (answer q r)) x.proc.mm.mem)) z
         (cold.add 10) (resumed q x.cpu.gpr (result q r) (answer q r) (debit q r))) := by
  let body := bodyBytes q bias d
  let hot := body ++ jmpRel8 10
  let pre := guards q d hot.length
  obtain ⟨sp,o,hp,hi,ha⟩ := hh.span
  refine (guards_exec (q := q) (d := d) (hot := hot) hh.tf hh.ac hp hi ha hh.frame
    hh.dep hh.fits hh.code hh.endIp hh.canonical hh.small).trans ?_
  rintro t (miss | ⟨pass,w,ht⟩)
  · exact .refl (.inl miss)
  have cnt : (amount q r).toNat < 128 := by
    have e := pass.1
    rw [hg] at e
    rcases q with ⟨u,v,j⟩
    cases u <;> exact e
  have ready := hb pass
  have hotReady := tail (bs := pre) (cs := hot) ready ht
  have rb : Block.Ready pr t body (log q bias d x.cpu.gpr (answer q r)) :=
    ⟨hotReady.tf,hotReady.ac,hotReady.priv,hotReady.code.append_left,hotReady.writable,
      fun a ha i hi => hotReady.separate a ha i (by unfold hot; rw [List.length_append]; omega)⟩
  have gin : t.cpu.gpr = pin (x.cpu.gpr.set rax w) r := by
    rw [ht.gprs_eq]; exact congrArg (fun g : Gprs => g.set rax w) hg
  refine (body_exec (q := q) (bias := bias) (d := d) cnt gin rb).trans ?_
  intro y hy
  let ws := log q bias d x.cpu.gpr (answer q r)
  have e : StateAt (x.withMem (commitWords ws x.proc.mm.mem)) y
      (x.cpu.rip.add (pre++body).length) (resumed q x.cpu.gpr (result q r) (answer q r) (debit q r)) :=
    subrun (ws := ws) (bs := pre) (cs := body) ht hy
  have he : x.cpu.rip.add ((pre ++ body) ++ jmpRel8 10).length = cold := by
    rw [List.append_assoc]; exact hh.endIp
  change Block.Ready pr x (pre ++ (body ++ jmpRel8 10)) ws at ready
  rw [← List.append_assoc] at ready
  exact (skip ready he hh.resume e).mono fun _ hz => .inr ⟨pass,cnt,hz⟩

#trjitt_verify_axioms targets_sound
#trjitt_verify_axioms site_sound
#trjitt_verify_axioms after_writes
#trjitt_verify_axioms skip
#trjitt_verify_axioms guarded_exec

/-! ## One ordered stack log for the host and the VM -/

open Trjitt.Backend.FrameGuest
open X64FundedDivModRem.Native (Stores applyStores)
private theorem offset {m : GuestMem} {a : UInt64} {i : Nat}
    (hv : m.stack.vaddr = stackBase) (ha : a.toNat = stackBase.toNat + i)
    (hi : i + 8 ≤ m.stack.data.size) : m.stack.offsetOf a MemWidth.b8.bytes = some i := by
  have h : m.stack.vaddr ≤ a := UInt64.le_iff_toNat_le.mpr (by rw [hv, ha]; omega)
  have e : (a - m.stack.vaddr).toNat = i := by rw [UInt64.toNat_sub_of_le _ _ h, hv, ha]; omega
  unfold MemRegion.offsetOf
  rw [ite_eq_left h]
  dsimp only
  rw [e, show MemWidth.b8.bytes.toNat = 8 from rfl, ite_eq_left hi]

private theorem dst {base : Addr} {bias o : Nat} {g : Gprs}
    (hb : bias ≤ 3968) (ho : 4096 ≤ o)
    (ht : g.rbp = base + BitVec.ofNat 64 o - BitVec.ofNat 64 bias)
    (n : Int) (hn : -4096 ≤ n ∧ n ≤ 4088) :
    g.rbp + (Int32.ofInt bias + Int32.ofInt n).toBitVec.signExtend 64 =
      Addr.add base ((o : Int) + n).toNat := by
  rw [ht, ← Int32.ofInt_add, sext_ofInt _ (by omega), BitVec.ofInt_add,
    BitVec.ofInt_natCast, ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.add_assoc]
  unfold Addr.add
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add, ← BitVec.ofInt_natCast,
    Int.toNat_of_nonneg (by omega)]

private theorem ea_eq {a : UInt64} {o : Int16} {i : Nat}
    (h : (a.toNat : Int) + o.toInt = (i : Int)) (hi : i < 2^64) :
    (ea a o).toNat = i := by
  change (a.toBitVec + BitVec.ofInt 64 o.toInt).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  change (a.toNat + _) % _ = _
  omega

private theorem ptr_eq {a fp : UInt64} {d : Int32} {o : Nat}
    (ha : a.toBitVec = fp.toBitVec + d.toBitVec.signExtend 64)
    (hf : fp.toNat = stackBase.toNat + o) (ho : 4096 ≤ o)
    (hd : -4096 ≤ d.toInt ∧ d.toInt ≤ -16) :
    a.toNat = stackBase.toNat + ((o : Int) + d.toInt).toNat := by
  have ht := fp.toNat_lt
  change a.toBitVec.toNat = _
  rw [ha, ← BitVec.ofInt_toInt (x := d.toBitVec.signExtend 64),
    BitVec.toInt_signExtend_of_le (by decide), BitVec.toNat_add, BitVec.toNat_ofInt]
  change (fp.toNat + (d.toInt % _).toNat) % _ = _
  omega


def stackLog (q : Shape) (a : Answer) (i : Nat) : Stores :=
  if q.byReg then []
  else if q.alt then [(i+8,a.hi),(i,a.lo)] else [(i,a.lo),(i+8,a.hi)]

def translated (base : Addr) (xs : Stores) : List Write :=
  xs.map fun w => (base.add w.1,w.2.toBitVec)

private theorem layout (m : GuestMem) (i : Nat) (v : UInt64) :
    let u := writeRegionBytes m .stack i .b8 v
    u.stack.vaddr = m.stack.vaddr ∧ u.stack.writable = m.stack.writable ∧
    u.stack.data.size = m.stack.data.size := by
  simp only [writeRegionBytes,writeBytesLE_size,and_self]

#trjitt_verify_axioms layout

set_option maxHeartbeats 500000 in
private theorem storePair {cfg : AgaveConfig} {r : Regs} {m : GuestMem}
    {i j : Nat} {lo hi : Int16} {a b : E}
    (hg : cfg.enableStackFrameGaps = false) (hv : m.stack.vaddr = stackBase)
    (hw : m.stack.writable = true)
    (ha : (ea r.r1 lo).toNat = stackBase.toNat + i)
    (hb : (ea r.r1 hi).toNat = stackBase.toNat + j)
    (hi' : i + 8 ≤ m.stack.data.size) (hj : j + 8 ≤ m.stack.data.size) :
    Effects cfg r [.store (.reg 1) lo a,.store (.reg 1) hi b] m
      (applyStores m [(i,a.val r),(j,b.val r)]) := by
  let m' := writeRegionBytes m .stack i .b8 (a.val r)
  obtain ⟨va,wr,sz⟩ := layout m i (a.val r)
  have off := offset (m := m') (i := j) (a := ea r.r1 hi) (va.trans hv) hb (Nat.le_trans hj (Nat.le_of_eq sz.symm))
  have off0 := offset (m := m) (i := i) (a := ea r.r1 lo) hv ha hi'
  rw [Effects]
  refine ⟨m',store_stack (m := m) (mw := .b8) (x := a.val r) hg hw off0,?_⟩
  rw [Effects]
  exact ⟨_,store_stack (m := m') (mw := .b8) (x := b.val r) hg (wr.trans hw) off,rfl⟩

structure Mapping (m : GuestMem) (g : Gprs) (base : Addr) (b o : Nat) (fp : UInt64) : Prop where
  guest : m.stack.vaddr = stackBase
  writable : m.stack.writable = true
  position : fp.toNat = stackBase.toNat + o
  frame : 4096 ≤ o
  size : o ≤ m.stack.data.size
  host : g.rbp = base + BitVec.ofNat 64 o - BitVec.ofNat 64 b

theorem window {r : Regs} {m : GuestMem} {cfg : AgaveConfig} {b o : Nat} {g : Gprs}
    {base : Addr} (hg : cfg.enableStackFrameGaps = false) (hb : b ≤ 3968)
    (hm : Mapping m g base b o fp)
    (hd : q.byReg = false → -4096 ≤ d.toInt ∧ d.toInt ≤ -16)
    (hp : q.byReg = false → r.r1.toBitVec = fp.toBitVec + d.toBitVec.signExtend 64)
    (hc : (amount q r).toNat < 128) :
    let ws := stackLog q (answer q r) ((o : Int) + d.toInt).toNat
    Output q cfg r m (applyStores m ws) ∧ log q (Int32.ofInt b) d g (answer q r) = translated base ws := by
  intro ws
  obtain ⟨hv,hw,hf,ho,hs,ht⟩ := hm
  by_cases h : q.byReg = true
  · simp only [Output,stores,ws,stackLog,log,h,↓reduceIte]
    exact ⟨rfl,rfl⟩
  have no := Bool.eq_false_iff.mpr h
  specialize hd no
  let u := ((o : Int)+d.toInt).toNat
  have he : r.r1.toNat = stackBase.toNat + u := ptr_eq (hp no) hf ho hd
  have hu : u+16 ≤ o := by unfold u; omega
  have a0 : (ea r.r1 0).toNat = stackBase.toNat + u := by
    apply ea_eq
    · rw [show (0 : Int16).toInt = 0 from rfl]; omega
    · have := fp.toNat_lt; omega
  have a8 : (ea r.r1 8).toNat = stackBase.toNat + (u+8) := by
    apply ea_eq
    · rw [show (8 : Int16).toInt = 8 from rfl]; omega
    · have := fp.toNat_lt; omega
  have dest := dst hb ho ht
  have e1 := dest d.toInt (by omega)
  have e2 := dest (d.toInt+8) (by omega)
  rw [Int32.ofInt_toInt] at e1
  rw [Int32.ofInt_add,Int32.ofInt_toInt,← Int32.add_assoc,
    show ((o : Int) + (d.toInt+8)).toNat = u+8 by unfold u; omega] at e2
  obtain ⟨el,eh⟩ := words q r hc
  change g.rbp + (Int32.ofInt b + d + 8).toBitVec.signExtend 64 = Addr.add base (u+8) at e2
  simp only [Output,stores,ws,stackLog,log,no,Bool.false_eq_true,↓reduceIte,e1,e2]
  rw [← el,← eh]
  split
  · exact ⟨storePair (r := r) (a := (route q r).hi) (b := (route q r).lo) hg hv hw a8 a0 (by omega) (by omega),rfl⟩
  · exact ⟨storePair (r := r) (a := (route q r).lo) (b := (route q r).hi) hg hv hw a0 a8 (by omega) (by omega),rfl⟩

#trjitt_verify_axioms offset
#trjitt_verify_axioms dst
#trjitt_verify_axioms ea_eq
#trjitt_verify_axioms ptr_eq
#trjitt_verify_axioms storePair
#trjitt_verify_axioms window

/-! ## Direct call, including the precharged CALL and final two-byte skip -/

def inputs (p : VerifiedProgram) (s : VmState) (f : Nat) := Regs.ofArray (enterCall p s f).regs

private theorem resume_return (g : Gprs) (q : Shape) (a : Answer)
    (st : VmState) (n : Nat) (r : Regs) (m : GuestMem) :
    resumed q g (Regs.ofArray (leave st n r m).regs) a n = resumed q g r a n := by
  have e : ∀ R : Regs, Regs.ofArray R.arr = R := fun _ => rfl
  unfold leave
  dsimp only
  rw [e]
  simp only [resumed,pin,Regs.set_6,Regs.set_7,Regs.set_8,Regs.set_9,Regs.set_10]

def Success (p : VerifiedProgram) (ir : PackedIrProg) (sys : SyscallHandler)
    (s : VmState) (f : Nat) (base cold : Addr) (x y : State) (q : Shape) (d : Int32) (o : Nat) : Prop :=
  let r := inputs p s f
  let n := debit q r
  let ws := stackLog q (answer q r) ((o : Int) + d.toInt).toNat
  let t := returned p q s f (applyStores s.mem ws)
  let src := liftVerifiedProgramWithRaw p ir.rawText
  (amount q r).toNat < 128 ∧ t.pc = s.pc+1 ∧ t.frames = s.frames ∧
  t.mem = applyStores s.mem ws ∧ t.cu.toInt = s.cu.toInt - (n+1 : Nat) ∧
  Reaches p sys s (n+1) t ∧
  (∀ fuel, packedSemantics.runFuel src sys (fuel+(n+1)) s = packedSemantics.runFuel src sys fuel t) ∧
  StateAt (x.withMem (commitWords (translated base ws) x.proc.mm.mem)) y (cold.add 10)
    (resumed q x.cpu.gpr (Regs.ofArray t.regs) (answer q r) n) ∧
  y.cpu.gpr.r15 = t.cu.toBitVec

variable {b o : Nat} {base : Addr}

theorem guarded_direct
    (hv : verifyProgramWithConfig ir.version ir.rawText ir.entryPc ir.cfg = .ok p)
    (hsz : ir.rawText.size / 8 + 1 < 2^32) (cert : certified ir f q)
    (hel : eligible ir q b d)
    (hc : Fetch p s.pc (.callImm f)) (ht : f < p.numSlots ∧ p.insns[f]!.isSome)
    (sz : s.regs.size = 11)
    (hg : x.cpu.gpr = pin x.cpu.gpr (inputs p s f))
    (hr : x.cpu.gpr.r15.toInt = s.cu.toInt - 1)
    (hm : Mapping s.mem x.cpu.gpr base b o (s.getReg 10))
    (hh : Header pr x s.frames.size (s.getReg 10) (guardedBytes q (Int32.ofInt b) d) cold)
    (hb : Passed q x.cpu.gpr s.frames.size (s.getReg 10) d →
      Block.Ready pr x (guardedBytes q (Int32.ofInt b) d)
        (log q (Int32.ofInt b) d x.cpu.gpr (answer q (inputs p s f)))) :
    ExecReach pr x fun y =>
      Scratch x y cold ∨ Success p ir sys s f base cold x y q d o := by
  refine (guarded_exec hg hh hb).mono ?_
  rintro y (miss | ⟨pass,cnt,run⟩)
  · exact .inl miss
  simp only [eligible,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq,
    Bool.or_eq_true] at hel
  obtain ⟨⟨⟨⟨⟨hbias,_⟩,gap⟩,_⟩,maxD⟩,hd⟩ := hel
  have cfg := (decoded_config _ hv).2.2
  let r := inputs p s f
  let a := answer q r
  let n := debit q r
  let ws := stackLog q a ((o : Int)+d.toInt).toNat
  let m := applyStores s.mem ws
  have ok : CallOk p s f := ⟨ht,by rw [cfg,maxD]; have := pass.2.2.1; omega⟩
  have budget : Budget s (q.bound+1) := by
    unfold Budget
    have := pass.2.1
    omega
  have g1 : x.cpu.gpr.rdi = r.r1.toBitVec := congrArg Gprs.rdi hg
  obtain ⟨mem,addr⟩ := window (q := q) (d := d) (r := r) (cfg := p.cfg)
    (by rw [cfg,gap]) hbias hm (fun e => hd.resolve_left (by simp [e]))
    (fun e => g1.symm.trans (pass.2.2.2 e)) cnt
  obtain ⟨reach,pc,fr,mem',cu,packed⟩ := direct (sys := sys) hv hsz cert hc ok sz budget m mem
  rw [addr] at run
  refine .inr ⟨cnt,pc,fr,mem',cu,reach,packed,?_,?_⟩
  · unfold returned inputs
    dsimp only
    rw [resume_return]
    exact run
  · rw [run.gprs_eq]
    have h15 : x.cpu.gpr.r15 = s.cu.toBitVec - 1 := by
      rw [← BitVec.ofInt_toInt (x := x.cpu.gpr.r15),hr,show s.cu.toInt - 1 = s.cu.toBitVec.toInt + (-1) by rfl,BitVec.ofInt_add,BitVec.ofInt_toInt,BitVec.sub_eq_add_neg]
      rfl
    change x.cpu.gpr.r15 - BitVec.ofNat 64 n = (s.cu - 1 - Int64.ofInt n).toBitVec
    rw [h15, Int64.toBitVec_sub, Int64.toBitVec_sub,Int64.toBitVec_ofInt,BitVec.ofInt_natCast]
    rfl

theorem site_run {start : Option Nat}
    (hv : verifyProgramWithConfig ir.version ir.rawText ir.entryPc ir.cfg = .ok p)
    (hsz : ir.rawText.size / 8 + 1 < 2^32)
    (hc : Fetch p s.pc (.callImm f)) (ht : f < p.numSlots ∧ p.insns[f]!.isSome)
    (sz : s.regs.size = 11)
    (hg : x.cpu.gpr = pin x.cpu.gpr (inputs p s f))
    (hr : x.cpu.gpr.r15.toInt = s.cu.toInt - 1)
    (hm : Mapping s.mem x.cpu.gpr base b o (s.getReg 10))
    (hh : Header pr x s.frames.size (s.getReg 10)
      (siteBytes ir (targets ir) b start s.pc f) cold)
    (hb : ∀ q d, site ir (targets ir) b start s.pc f = some (q,d) →
      Passed q x.cpu.gpr s.frames.size (s.getReg 10) d →
      Block.Ready pr x (siteBytes ir (targets ir) b start s.pc f)
        (log q (Int32.ofInt b) d x.cpu.gpr (answer q (inputs p s f)))) :
    ExecReach pr x fun y => Scratch x y cold ∨
      ∃ q d, site ir (targets ir) b start s.pc f = some (q,d) ∧
        Success p ir sys s f base cold x y q d o := by
  unfold siteBytes at hh hb
  cases hs : site ir (targets ir) b start s.pc f with
  | none =>
    rw [hs] at hh
    have e : x.cpu.rip = cold := by
      have h : x.cpu.rip.add 0 = cold := hh.endIp
      simpa [Addr.add] using h
    refine .refl (.inl ⟨x.cpu.gpr.get rax, ?_⟩)
    rw [self_move]
    exact ⟨rfl,rfl,e,hh.tf,rfl,rfl,rfl,rfl⟩
  | some z =>
    obtain ⟨q,d⟩ := z
    rw [hs] at hh hb
    obtain ⟨cert,hel⟩ := site_sound hs
    exact (guarded_direct (sys := sys) hv hsz cert hel hc ht sz hg hr hm hh
      (hb _ _ rfl)).mono fun _ h => h.imp_right fun ok => ⟨q,d,rfl,ok⟩

#trjitt_verify_axioms resume_return
#trjitt_verify_axioms guarded_direct
#trjitt_verify_axioms site_run

/-- The actual packed object from verifyAndLiftPacked, for every continuation fuel. -/
theorem Success.packed
    (hv : verifyProgramWithConfig ir.version ir.rawText ir.entryPc ir.cfg = .ok p)
    (hlift : FastFrontend.verifyAndLiftPacked ir.version ir.cfg ir.rawText ir.entryPc = .ok ir)
    (h : Success p ir sys s f base cold x y q d o) :
    let r := inputs p s f
    let ws := stackLog q (answer q r) ((o : Int) + d.toInt).toNat
    let t := returned p q s f (applyStores s.mem ws)
    ∀ fuel, packedSemantics.runFuel ir sys (fuel+(debit q r+1)) s =
      packedSemantics.runFuel ir sys fuel t := by
  unfold FastFrontend.verifyAndLiftPacked at hlift
  rw [hv] at hlift
  have he : liftVerifiedProgramWithRaw p ir.rawText = ir := Except.ok.inj hlift
  have exactRun := h.2.2.2.2.2.2.1
  rw [he] at exactRun
  exact exactRun

#trjitt_verify_axioms Success.packed

end Native
end Trjitt.Backend.X64FundedShift128Static
