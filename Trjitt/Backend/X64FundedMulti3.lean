-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Sim
import Trjitt.Decompile.Multi3
import Trjitt.Backend.X64BlockRun
import Trjitt.Backend.X64ConstDivSeq
import Trjitt.Backend.X64FundedMulti3Core

/-!
# Funded direct calls of compiler-builtins' 128-bit multiply

Check the relocated raw text and the packed IR separately. Each certified path accounts
for both branch decisions, all six volatile registers and every load and store,
including writes in a popped frame.
The meter at a direct call with zero refund has already paid for the call instruction.
-/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedMulti3
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}
open Trjitt.Sbpf Trjitt.Decompile Trjitt.Decompile.Summary

def E.val (r : Regs) : E → UInt64
  | .reg i => r.get i
  | .lit x => x
  | .bin op a b => (evalAlu64 .v0 op false (a.val r) (b.val r)).getD 0

private theorem compute_ok {op : AluOp} {x y z : E} (v : Version) (imm : Bool) (r : Regs)
    (h : compute op x y = some z) :
    evalAlu64 v op imm (x.val r) (y.val r) = some (z.val r) := by
  cases op <;> cases h <;> rfl

/-- Exact effects. A failed access or an alias that changes a reload cannot
    satisfy this relation. Includes all writes, even those outside the result. -/
def Effects (cfg : AgaveConfig) (r : Regs) : List Event → GuestMem → GuestMem → Prop
  | [], m, out => m = out
  | .store a o v :: es, m, out =>
    ∃ m', m.storeWithCfg cfg .b8 (ea (a.val r) o) (v.val r) = some m' ∧ Effects cfg r es m' out
  | .load a o v :: es, m, out =>
    m.loadWithCfg cfg .b8 (ea (a.val r) o) = some (v.val r) ∧ Effects cfg r es m out
  | .test a b t :: es, m, out =>
    decide (a.val r < b.val r) = t ∧ Effects cfg r es m out

private def Agrees (r : Regs) (c : Cursor) (R : Regs) : Prop :=
  ∀ i, R.get i = (c.file i).val r

private theorem put_ok {r R : Regs} {c : Cursor} (h : Agrees r c R) (d : Reg)
    (e : E) (es : List Event) :
    Agrees r ⟨c.pc + 1, put c.file d e, es⟩ (R.set d.toNat (e.val r)) := by
  intro i
  rw [Udiv128.Regs.get_set, h i]
  dsimp only [put]
  split <;> rfl

private theorem cond_ok {j : JmpCond} {x y a b : E} (r : Regs)
    (h : cond j x y a b = true) :
    evalJcc64 j (x.val r) (y.val r) = decide (a.val r < b.val r) := by
  cases j <;> simp [cond] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

variable {p : VerifiedProgram} {sys : SyscallHandler} {v : Version} {text : ByteArray}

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
        refine ⟨_, m, load hf hl ?_, put_ok ha _ val _, he.2⟩
        rw [ha, eq.1, eq.2]
        exact he.1
      · cases h
    · cases h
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
  · split at h
    · rename_i x y t es ht
      split at h
      · rename_i eq
        cases h
        rw [ht, Effects] at he
        refine ⟨R, m, ?_, ha, he.2⟩
        rw [branchR hf hl, ha, ha, cond_ok r eq, he.1]
      · cases h
    · cases h
  · cases h

private theorem raw_ok (hd : Decoded p v text v.staticSyscalls) {pc : Nat} {i : Insn}
    (h : raw v text pc = some i) : Fetch p pc i := by
  unfold raw at h
  split at h
  · rename_i w hw
    split at h
    · cases h
    · rename_i hn
      apply hd.fetch hw hn
      cases hx : decodeAtWithMode v text pc v.staticSyscalls <;> rw [hx] at h <;> cases h
      rfl
  · cases h

def Result.regs (z : Result) (r : Regs) : Regs :=
  ⟨z.r0.val r, z.r1.val r, z.r2.val r, z.r3.val r, z.r4.val r, z.r5.val r, 0, 0, 0, 0, 0⟩

private theorem walk_sound (hd : Decoded p v text v.staticSyscalls)
    {s : VmState} (hf : 0 < s.frames.size) {r : Regs} {z : Result} {out : GuestMem} :
    ∀ {n k : Nat} {c : Cursor} {R : Regs} {m : GuestMem}, walk v text z n c = true →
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
    exact Reaches.cons (Summary.exit (raw_ok hd hx) (live hb (by omega)) hf) (Reaches.refl _)
  | succ n ih =>
    intro k c R m h hb ha he
    rw [walk] at h
    split at h
    · rename_i i hi
      split at h
      · rename_i u hu
        obtain ⟨R',m',hs,ha',he'⟩ := advance_sound (sys := sys) (raw_ok hd hi)
          (live hb (k := k) (by omega)) hu ha he
        rw [show k + (n+1) + 1 = k+1+n+1 by omega] at hb ⊢
        exact Reaches.cons hs (ih h hb ha' he')
      · cases h
    · cases h

def carryX (a b : UInt64) : Bool :=
  decide (Multi3.cross a b < Multi3.hi32 b * Multi3.lo32 a)

def carryL (a b : UInt64) : Bool :=
  decide (Multi3.low a b < Multi3.lo32 b * Multi3.lo32 a)

def debit (q : Shape) (a b : UInt64) : Nat := charge q (carryX a b) (carryL a b)

theorem charge_bounds (q : Shape) (c d : Bool) : 41 ≤ charge q c d ∧ charge q c d ≤ q.bound := by
  cases q <;> cases c <;> cases d <;> simp [charge, Shape.bound]

private theorem checked {f : Nat} {q : Shape} (h : multi3Cert v text f = some q)
    (c d : Bool) : checkPath v text f q c d = true := by
  unfold multi3Cert at h
  have hp := (Option.filter_eq_some_iff.mp h).2
  simp only [Bool.and_eq_true] at hp
  cases c <;> cases d
  · exact hp.1.1.1
  · exact hp.1.1.2
  · exact hp.1.2
  · exact hp.2

def argA (q : Shape) (r : Regs) := if q.byReg then r.r1 else r.r2
def argAH (q : Shape) (r : Regs) := if q.byReg then r.r2 else r.r3
def argB (q : Shape) (r : Regs) := if q.byReg then r.r3 else r.r4
def argBH (q : Shape) (r : Regs) := if q.byReg then r.r4 else r.r5
def route (q : Shape) (r : Regs) :=
  path q (carryX (argA q r) (argB q r)) (carryL (argA q r) (argB q r))

private theorem crossSwap (a b : UInt64) :
    Multi3.lo32 b * Multi3.hi32 a + Multi3.hi32 b * Multi3.lo32 a = Multi3.cross a b :=
  UInt64.add_comm _ _

private theorem highLate (a ah b bh : UInt64) :
    Multi3.hi32 b * Multi3.hi32 a +
      (((if carryX a b then 1 else 0) : UInt64) <<< Multi3.sh ||| Multi3.cross a b >>> Multi3.sh) +
      (if carryL a b then 1 else 0) + (bh * a + b * ah) = Multi3.high a ah b bh := by
  simp only [carryX, carryL, decide_eq_true_eq, Multi3.high]
  have perm (i j k x : UInt64) : i+j+k+x = i+x+j+k := by
    rw [UInt64.add_assoc (i+j), UInt64.add_comm k x, ← UInt64.add_assoc,
        UInt64.add_assoc i j, UInt64.add_comm j x, ← UInt64.add_assoc]
  exact perm _ _ _ _

theorem path_words (q : Shape) (r : Regs) :
    (route q r).lo.val r = Multi3.low (argA q r) (argB q r) ∧
    (route q r).hi.val r = Multi3.high (argA q r) (argAH q r) (argB q r) (argBH q r) := by
  have he := Multi3.high_eq (argA q r) (argAH q r) (argB q r) (argBH q r)
    (carryX (argA q r) (argB q r)) (carryL (argA q r) (argB q r)) rfl rfl
  have hl := highLate (argA q r) (argAH q r) (argB q r) (argBH q r)
  have hs := (UInt64.add_comm _ _).trans hl
  cases q with
  | regs b w => exact ⟨rfl, he⟩
  | ptr b t =>
    cases t
    · exact ⟨rfl, he⟩
    · exact ⟨rfl, hl⟩
    · exact ⟨rfl, hs⟩
  | spill =>
    have hx := crossSwap r.r2 r.r4
    generalize hq : carryX (argA .spill r) (argB .spill r) = c at hl
    generalize hd : carryL (argA .spill r) (argB .spill r) = d at hl
    unfold route
    rw [hq, hd]
    change _ + (Multi3.lo32 r.r4 * Multi3.hi32 r.r2 +
      Multi3.hi32 r.r4 * Multi3.lo32 r.r2) <<< Multi3.sh = _ ∧
      Multi3.hi32 r.r4 * Multi3.hi32 r.r2 +
      (((if c then 1 else 0) : UInt64) <<< Multi3.sh |||
        (Multi3.lo32 r.r4 * Multi3.hi32 r.r2 + Multi3.hi32 r.r4 * Multi3.lo32 r.r2) >>> Multi3.sh) +
      (if d then 1 else 0) + (r.r5 * r.r2 + r.r4 * r.r3) = _
    rw [hx]
    exact ⟨rfl, hl⟩

/-- Relate live guest memory to exactly the accesses required, without
    assuming that either guest branch took the expected direction. -/
def MemoryOK (cfg : AgaveConfig) (r : Regs) : List Event → GuestMem → GuestMem → Prop
  | [], m, out => m = out
  | .store a o v :: es, m, out =>
    ∃ m', m.storeWithCfg cfg .b8 (ea (a.val r) o) (v.val r) = some m' ∧ MemoryOK cfg r es m' out
  | .load a o v :: es, m, out =>
    m.loadWithCfg cfg .b8 (ea (a.val r) o) = some (v.val r) ∧ MemoryOK cfg r es m out
  | .test .. :: es, m, out => MemoryOK cfg r es m out

private def Tests (r : Regs) : List Event → Prop
  | [] => True
  | .test x y b :: es => decide (x.val r < y.val r) = b ∧ Tests r es
  | _ :: es => Tests r es

private theorem effects_of_tests {cfg : AgaveConfig} {r : Regs} {out : GuestMem} :
    ∀ {es m}, Tests r es → MemoryOK cfg r es m out → Effects cfg r es m out := by
  intro es
  induction es with
  | nil => exact fun _ h => h
  | cons e es ih =>
    intro m ht hm
    cases e with
    | store =>
      obtain ⟨m',h1,h2⟩ := hm
      exact ⟨m',h1,ih ht h2⟩
    | load => exact ⟨hm.1, ih ht hm.2⟩
    | test => exact ⟨ht.1, ih ht.2 hm⟩

private theorem both (x y : UInt64) : decide (y + x < y) = decide (x + y < x) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt,
    UInt64.toNat_add, UInt64.toNat_add]
  have := x.toNat_lt
  have := y.toNat_lt
  omega

private theorem tests_ok (q : Shape) (r : Regs) : Tests r (route q r).events := by
  cases q with
  | regs b w => exact ⟨rfl, rfl, trivial⟩
  | ptr b t => exact ⟨rfl, rfl, trivial⟩
  | spill =>
    have hx := both (Multi3.hi32 r.r4 * Multi3.lo32 r.r2) (Multi3.lo32 r.r4 * Multi3.hi32 r.r2)
    have hl : decide (Multi3.lo32 r.r4 * Multi3.lo32 r.r2 +
        (Multi3.lo32 r.r4 * Multi3.hi32 r.r2 + Multi3.hi32 r.r4 * Multi3.lo32 r.r2) <<< Multi3.sh <
        Multi3.lo32 r.r4 * Multi3.lo32 r.r2) = carryL r.r2 r.r4 := by
      rw [crossSwap]
      rfl
    unfold route
    change Tests r (path .spill (carryX r.r2 r.r4) (carryL r.r2 r.r4)).events
    generalize hd : carryL r.r2 r.r4 = d at hl ⊢
    cases d <;> exact ⟨hx,hl,trivial⟩

/-- Exact reference call. The conclusion fixes the entire VM, including all
    volatile registers, popped frame, memory and meter. -/
theorem multi3Cert_sound {f : Nat} {q : Shape} (hd : Decoded p v text v.staticSyscalls)
    (h : multi3Cert v text f = some q) (sys : SyscallHandler) (s : VmState)
    (hc : Fetch p s.pc (.callImm f)) (ok : CallOk p s f) (sz : s.regs.size = 11)
    (hb : Budget s (q.bound + 1)) (out : GuestMem)
    (hm : let t := enterCall p s f
          let r := Regs.ofArray t.regs
          MemoryOK p.cfg r (route q r).events s.mem out) :
    let t := enterCall p s f
    let r := Regs.ofArray t.regs
    let n := debit q (argA q r) (argB q r)
    let u := leave t n ((route q r).result.regs r) out
    Reaches p sys s (n+1) u ∧ u.cu.toInt = s.cu.toInt - (n+1 : Nat) ∧
      ((route q r).lo.val r).toNat + 2^64 * ((route q r).hi.val r).toNat =
        ((argA q r).toNat + 2^64 * (argAH q r).toNat) *
          ((argB q r).toNat + 2^64 * (argBH q r).toNat) % 2^128 := by
  let t := enterCall p s f
  let r := Regs.ofArray t.regs
  let n := debit q (argA q r) (argB q r)
  have hn : 41 ≤ n ∧ n ≤ q.bound := charge_bounds _ _ _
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
  have hw : walk v text (route q r).result (n-1) ⟨f, E.reg, (route q r).events⟩ = true :=
    checked h _ _
  have hr := walk_sound (sys := sys) (s := t) hd (by simp [t, enterCall]) hw
    (k := 0) (R := r) (m := t.mem) (r := r) (by rwa [show 0 + (n-1) + 1 = n by omega])
    (fun _ => rfl) (effects_of_tests (tests_ok q r) hm)
  change Reaches p sys (St t f 0 r t.mem) (n-1+1) (leave t (0+(n-1)+1) _ out) at hr
  rw [he, Nat.zero_add, Nat.sub_add_cancel (by omega : 1 ≤ n)] at hr
  refine ⟨.cons (step_call hc hcu ok) hr, ?_, ?_⟩
  · change (s.cu - Int64.ofInt (1 : Nat) - Int64.ofInt n).toInt = _
    rw [sub_ofInt, Nat.add_comm, spent hb (by omega)]
  · rw [(path_words _ _).1, (path_words _ _).2]
    exact Multi3.low_high _ _ _ _

#trjitt_verify_axioms multi3Cert_sound

/-! ## Register code with paired flag producer and consumer -/

namespace Native
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}
open ZellicX86
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Tactics.ZellicX86Sim
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64ConstDivSeq Trjitt.Backend.X64OpSimAlu32

/-- A sequence with no exported flag dependency. This lets us interleave
    compare/adc pairs with the backend's single-instruction register rules. -/
structure Code (prof : Profile) where
  bytes : List Byte
  count : Nat
  run : Gprs → Gprs
  exec : ∀ s : State, s.cpu.rflags.tf = false → BytesAt prof.feat s s.cpu.rip bytes →
    ExecSteps prof count s (fun u => StateAt s u (s.cpu.rip.add bytes.length) (run s.cpu.gpr))

variable {prof : Profile}

def Code.thenDo (a b : Code prof) : Code prof where
  bytes := a.bytes ++ b.bytes
  count := a.count + b.count
  run g := b.run (a.run g)
  exec s ht hb := by
    refine ExecSteps.trans (a.exec s ht hb.append_left) ?_
    intro t ha
    refine (b.exec t ha.tf_false (by rw [ha.rip_eq]; exact ha.bytesAt hb.append_right)).mono ?_
    intro u hu
    have h := ha.trans hu
    rw [ha.rip_eq, addr_add_add, ha.gprs_eq] at h
    rw [List.length_append]
    exact h

def regsCode (is : List (RegInsn prof)) (h : ∀ g, RegInsn.Pre is g) : Code prof :=
  ⟨RegInsn.bytes is, is.length, RegInsn.run is, fun s ht => RegInsn.exec is s ht (h _)⟩

def flag (b : Bool) : BitVec 64 := ((if b then 1 else 0 : UInt64)).toBitVec

def cmpAdd (p : Profile) (x y dst : X64Reg) : Code p where
  bytes := alu64rr .cmp x y ++ adc64ri8 dst 0
  count := 2
  run g := g.set dst (g.get dst + flag (decide (g.get x < g.get y)))
  exec s ht hb := by
    refine ExecSteps.trans (n1 := 1) (n2 := 1) (step_cmp64rr p s x y ht hb.append_left) ?_
    intro t h
    have cf : t.cpu.rflags.cf = decide (s.cpu.gpr.get x < s.cpu.gpr.get y) := by
      rw [h.flags]
      simp only [Rflags.arith, borrowSub, Bool.toNat_false, Nat.add_zero, BitVec.lt_def]
    refine (step_adc64ri8 p t dst 0 h.base.tf_false
      (by rw [h.base.rip_eq]; exact h.base.bytesAt hb.append_right)).mono ?_
    intro u hu
    have e := h.base.trans hu
    rw [h.base.rip_eq, addr_add_add, h.base.gprs_eq, cf,
        show (0 : Int8).toBitVec.signExtend 64 = 0#64 from rfl, BitVec.add_zero] at e
    have he (b : Bool) : (if b then 1#64 else 0#64) = flag b := by cases b <;> rfl
    rw [he] at e
    exact e

/-- Produce the cross carry directly from ADD. The low product must be
    formed first because IMUL overwrites CF. -/
def crossAdd (p : Profile) : Code p where
  bytes := alu64rr .add rdx rcx ++ adc64ri8 r15 0
  count := 2
  run g := (g.set rdx (g.rdx + g.rcx)).set r15
    (g.r15 + flag (decide (g.rdx + g.rcx < g.rcx)))
  exec s ht hb := by
    refine ExecSteps.trans (n1 := 1) (n2 := 1)
      (Trjitt.Backend.X64IsaLemmas.step_add64rr_cf p s rdx rcx ht hb.append_left) ?_
    intro t h
    have cf : t.cpu.rflags.cf = decide (s.cpu.gpr.rdx + s.cpu.gpr.rcx < s.cpu.gpr.rcx) := by
      rw [h.flags]
      change decide (2^64 ≤ s.cpu.gpr.rdx.toNat + s.cpu.gpr.rcx.toNat) = _
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_add]
      omega
    refine (step_adc64ri8 p t r15 0 h.base.tf_false
      (by rw [h.base.rip_eq]; exact h.base.bytesAt hb.append_right)).mono ?_
    intro u hu
    have e := h.base.trans hu
    rw [h.base.rip_eq, addr_add_add, h.base.gprs_eq, cf,
        show (0 : Int8).toBitVec.signExtend 64 = 0#64 from rfl, BitVec.add_zero] at e
    have he (b : Bool) : (if b then 1#64 else 0#64) = flag b := by cases b <;> rfl
    rw [he] at e
    exact e

private def alignArgs (p : Profile) (q : Shape) : Code p :=
  if q.byReg then
    regsCode [iMov64rr p r10 r9, iMov64rr p r9 r8, iMov64rr p r8 rsi, iMov64rr p rsi rdi]
      (by intro; exact ⟨trivial, trivial, trivial, trivial, trivial⟩)
  else regsCode [] (by intro; trivial)

/-- Compute both 32-bit cross products and the low 32-by-32 product.
    The cross addition is deliberately ordered like the reference comparison. -/
private def crosses (p : Profile) (q : Shape) : Code p :=
  regsCode [
    iAlu64ri p .sub (by decide) r15 (Int32.ofInt q.bound),
    iMov32rr p rax rsi, iMov32rr p rbx r9,
    iMov64rr p rdx rsi, iShift64imm p .shr rdx 32,
    iMov64rr p rcx r9, iShift64imm p .shr rcx 32,
    iImul64rr p rdx rbx, iImul64rr p rcx rax,
    iImul64rr p rbx rax]
    (by intro; exact ⟨trivial,trivial,trivial,trivial,trivial,trivial,
      trivial,trivial,trivial,trivial,trivial⟩)

private def wide (p : Profile) : Code p :=
  regsCode [iMov64rr p rax rsi, iMul64 p r9]
    (by intro; exact ⟨trivial,trivial,trivial⟩)

/-- Pointer returns never expose the second carry as a separate word. -/
private def lowPay (p : Profile) : Shape → Code p
  | .ptr .. => cmpAdd p rax rbx r15
  | _ => (regsCode [iMov32ri p rcx 0] (by intro; exact ⟨trivial,trivial⟩)).thenDo <|
      (cmpAdd p rax rbx rcx).thenDo <|
        regsCode [iAlu64rr p .add (by decide) r15 rcx] (by intro; exact ⟨trivial,trivial⟩)

private def combine (p : Profile) (q : Shape) : Code p :=
  (regsCode [iImul64rr p r9 r8, iImul64rr p r10 rsi, iAlu64rr p .add (by decide) r10 r9]
    (by intro; exact ⟨trivial,trivial,trivial,trivial⟩)).thenDo <|
  (match q with
    | .ptr _ .swap => regsCode [iMov64rr p rbx rdx] (by intro; exact ⟨trivial,trivial⟩)
    | _ => regsCode [] (by intro; trivial)).thenDo <|
  regsCode [iAlu64rr p .add (by decide) rdx r10] (by intro; exact ⟨trivial,trivial⟩)

private def restore (p : Profile) : Shape → Code p
  | .regs _ false => regsCode [
      iMov64rr p rbx rax, iMov64rr p rdi rdx, iMov64rr p rsi rcx,
      iMov64rr p r8 r9, iMov64rr p r9 r10, iMov64rr p r10 rdx]
      (by intro; exact ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩)
  | .regs _ true => regsCode [
      iMov64rr p rbx rax, iMov64rr p rdi rsi, iShift64imm p .shr rdi 32, iMov64rr p rsi rdx,
      iMov64rr p r8 r9, iMov64rr p r9 r10, iMov64rr p r10 rdx]
      (by intro; exact ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩)
  | .ptr _ t => regsCode [
      iMov64rr p (if t = .swap then r10 else rbx) rdx,
      iMov64rr p rcx rdi, iMov64rr p rdi r8, iMov64rr p r8 rcx]
      (by intro; exact ⟨trivial,trivial,trivial,trivial,trivial⟩)
  | .spill => regsCode [
      iAlu64rr p .add (by decide) r15 rcx, iMov64rr p rbx rdx, iMov64rr p rsi rcx]
      (by intro; exact ⟨trivial,trivial,trivial,trivial⟩)

/-- RAX and RDX hold the full result for output stores. R15 starts after
    the call debit. All six caller-visible registers are materialized. -/
def kernel (p : Profile) (q : Shape) : Code p :=
  (alignArgs p q).thenDo <| (crosses p q).thenDo <| (crossAdd p).thenDo <|
  (wide p).thenDo <| (lowPay p q).thenDo <| (combine p q).thenDo (restore p q)

def pin (g : Gprs) (r : Regs) : Gprs :=
  { g with rbx := r.r0.toBitVec, rdi := r.r1.toBitVec, rsi := r.r2.toBitVec,
           r8 := r.r3.toBitVec, r9 := r.r4.toBitVec, r10 := r.r5.toBitVec }

private def loZ (x : BitVec 64) := (x.setWidth 32).setWidth 64

private theorem loZ_eq (a : UInt64) : loZ a.toBitVec = (Multi3.lo32 a).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  change (loZ _).toNat = (Multi3.lo32 a).toNat
  rw [Multi3.lo32_toNat, loZ, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  change a.toNat % 2^32 % 2^64 = _
  omega

private theorem hiZ_eq (a : UInt64) : a.toBitVec >>> 32 = (Multi3.hi32 a).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  change (a.toBitVec >>> 32).toNat = (Multi3.hi32 a).toNat
  rw [Multi3.hi32_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private def product (a b : UInt64) : BitVec 128 :=
  a.toBitVec.setWidth 128 * b.toBitVec.setWidth 128

private theorem product_eq (a b : UInt64) :
    (product a b).setWidth 64 = (Multi3.low a b).toBitVec ∧
    (product a b).extractLsb' 64 64 = (Multi3.high a 0 b 0).toBitVec := by
  have h := Multi3.low_high a 0 b 0
  simp only [UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero] at h
  have hp : (product a b).toNat = (a.toNat * b.toNat) % 2^128 := by
    rw [product, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mul_mod_mod, Nat.mod_mul_mod]
    rfl
  have := (Multi3.low a b).toNat_lt
  have := (Multi3.high a 0 b 0).toNat_lt
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hp]
    change _ = (Multi3.low a b).toNat
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, hp, Nat.shiftRight_eq_div_pow]
    change _ = (Multi3.high a 0 b 0).toNat
    omega

private theorem high_add (a ah b bh : UInt64) :
    Multi3.high a 0 b 0 + (bh*a + b*ah) = Multi3.high a ah b bh := by
  have e := highLate a 0 b 0
  rw [UInt64.zero_mul, UInt64.mul_zero, UInt64.add_zero, UInt64.add_zero] at e
  rw [← e]
  exact highLate _ _ _ _


private def cFlag (a b : UInt64) : BitVec 64 :=
  let x := (b.toBitVec >>> 32) * loZ a.toBitVec
  let y := (a.toBitVec >>> 32) * loZ b.toBitVec
  flag (decide (y + x < x))

private def dFlag (a b : UInt64) : BitVec 64 :=
  flag (decide ((product a b).setWidth 64 < loZ b.toBitVec * loZ a.toBitVec))

private theorem cFlag_eq (a b : UInt64) : cFlag a b = flag (carryX a b) := by
  unfold cFlag
  rw [loZ_eq, loZ_eq, hiZ_eq, hiZ_eq]
  change flag (decide (Multi3.hi32 a * Multi3.lo32 b + Multi3.hi32 b * Multi3.lo32 a <
    Multi3.hi32 b * Multi3.lo32 a)) = _
  rw [UInt64.mul_comm (Multi3.hi32 a), crossSwap]
  rfl

private theorem dFlag_eq (a b : UInt64) : dFlag a b = flag (carryL a b) := by
  unfold dFlag
  rw [(product_eq a b).1, loZ_eq, loZ_eq]
  rfl

private def pay (q : Shape) (cu : BitVec 64) (c d : Bool) : BitVec 64 :=
  let paid := cu - (Int32.ofInt q.bound).toBitVec.signExtend 64 + flag c + flag d
  if q = .spill then paid + flag d else paid

private theorem pay_eq (q : Shape) (cu : BitVec 64) (c d : Bool) :
    pay q cu c d = cu - BitVec.ofNat 64 (charge q c d) := by
  have e : (Int32.ofInt q.bound).toBitVec.signExtend 64 = BitVec.ofNat 64 q.bound := by
    cases q <;> rfl
  unfold pay
  rw [e]
  apply BitVec.eq_of_toNat_eq
  cases q <;> cases c <;> cases d <;>
    simp [charge, flag, Shape.bound, BitVec.toNat_add, BitVec.toNat_sub] <;> omega

/-- Intermediate register state just before materializing the ABI-specific outputs. -/
private def mid (q : Shape) (g : Gprs) (r : Regs) : Gprs :=
  let a := argA q r
  let b := argB q r
  let ah := argAH q r
  let bh := argBH q r
  let m := product a b
  let outer := (bh * a + b * ah).toBitVec
  { g with
    rsi := a.toBitVec
    r8 := ah.toBitVec
    rdi := r.r1.toBitVec
    r9 := (b * ah).toBitVec
    r10 := outer
    rax := m.setWidth 64
    rbx := m.extractLsb' 64 64
    rdx := m.extractLsb' 64 64 + outer
    rcx := dFlag a b
    r15 := g.r15 - (Int32.ofInt q.bound).toBitVec.signExtend 64 + cFlag a b + dFlag a b }

private def normalized (q : Shape) (g : Gprs) (r : Regs) : Gprs :=
  { pin g r with
    rsi := (argA q r).toBitVec
    r8 := (argAH q r).toBitVec
    r9 := (argB q r).toBitVec
    r10 := (argBH q r).toBitVec }

private def wideDone (q : Shape) (g : Gprs) (r : Regs) : Gprs :=
  let a := argA q r
  let b := argB q r
  { normalized q g r with
    rax := (product a b).setWidth 64
    rbx := loZ b.toBitVec * loZ a.toBitVec
    rdx := (product a b).extractLsb' 64 64
    rcx := (b.toBitVec >>> 32) * loZ a.toBitVec
    r15 := g.r15 - (Int32.ofInt q.bound).toBitVec.signExtend 64 + cFlag a b }

set_option maxHeartbeats 1500000 in
private theorem to_mid (p : Profile) (q : Shape) (g : Gprs) (r : Regs) :
    (kernel p q).run (pin g r) = (restore p q).run (mid q g r) := by
  have h0 : (alignArgs p q).run (pin g r) = normalized q g r := by cases q <;> rfl
  have h1 : (wide p).run ((crossAdd p).run ((crosses p q).run (normalized q g r))) =
      wideDone q g r := by
    have hcross : (crosses p q).run (normalized q g r) =
        let a := (argA q r).toBitVec
        let b := (argB q r).toBitVec
        let x := (b >>> 32) * loZ a
        let y := (a >>> 32) * loZ b
        { normalized q g r with
          rax := loZ a
          rbx := loZ b * loZ a
          rdx := y
          rcx := x
          r15 := g.r15 - (Int32.ofInt q.bound).toBitVec.signExtend 64 } := by
      simp only [crosses, regsCode, RegInsn.run_cons, RegInsn.run_nil, iMov64rr, iMov32rr, iImul64rr,
        iAlu64ri, iShift64imm, RegInsn.set1, Gprs.set, Gprs.get, rax, rbx, rcx, rdx,
        rsi, r9, r15, evalX64Shift, evalX64Alu]
      rfl
    rw [hcross]
    rfl
  simp only [kernel, Code.thenDo, h0, h1]
  have h2 : ∀ z : Shape, (lowPay p z).run (wideDone q g r) =
      let w := wideDone q g r
      let v := dFlag (argA q r) (argB q r)
      match z with
      | .ptr .. => { w with r15 := w.r15 + v }
      | _ => { w with r15 := w.r15 + v, rcx := v } := by
    intro z
    have eq (w : Gprs) (v : BitVec 64) :
        ({ w with r15 := w.r15 + (0#64 + v), rcx := 0#64 + v } : Gprs) =
        { w with r15 := w.r15 + v, rcx := v } := by rw [BitVec.zero_add]
    cases z with
    | ptr _ _ => rfl
    | regs _ _ | spill => exact eq (wideDone q g r) (dFlag (argA q r) (argB q r))
  rw [h2]
  cases q with
  | ptr b t => cases t <;> rfl
  | regs _ w => cases w <;> rfl
  | spill => rfl

def result (q : Shape) (g : Gprs) (r : Regs) : Gprs :=
  let a := argA q r
  let b := argB q r
  let z := route q r
  { pin g (z.result.regs r) with
    rax := (Multi3.low a b).toBitVec
    rdx := (Multi3.high a (argAH q r) b (argBH q r)).toBitVec
    rcx := match q with
      | .ptr .. => r.r1.toBitVec
      | _ => flag (carryL a b)
    r15 := g.r15 - BitVec.ofNat 64 (debit q a b) }

private def complete (q : Shape) (g : Gprs) (r : Regs) : Gprs :=
  let a := argA q r
  let b := argB q r
  let ah := argAH q r
  let bh := argBH q r
  { g with
    rsi := a.toBitVec
    r8 := ah.toBitVec
    rdi := r.r1.toBitVec
    r9 := (b * ah).toBitVec
    r10 := (bh * a + b * ah).toBitVec
    rax := (Multi3.low a b).toBitVec
    rbx := (Multi3.high a 0 b 0).toBitVec
    rdx := (Multi3.high a ah b bh).toBitVec
    rcx := flag (carryL a b)
    r15 := g.r15 - (Int32.ofInt q.bound).toBitVec.signExtend 64 +
      flag (carryX a b) + flag (carryL a b) }

private theorem mid_eq (q : Shape) (g : Gprs) (r : Regs) : mid q g r = complete q g r := by
  unfold mid complete
  dsimp only
  rw [cFlag_eq, dFlag_eq, (product_eq _ _).1, (product_eq _ _).2,
    ← high_add (argA q r) (argAH q r) (argB q r) (argBH q r)]
  rfl

private theorem rawHigh (a b : UInt64) :
    Multi3.hi32 b * Multi3.hi32 a +
      (((if carryX a b then 1 else 0) : UInt64) <<< Multi3.sh ||| Multi3.cross a b >>> Multi3.sh) +
      (if carryL a b then 1 else 0) = Multi3.high a 0 b 0 := by
  have h := highLate a 0 b 0
  rwa [UInt64.zero_mul, UInt64.mul_zero, UInt64.add_zero, UInt64.add_zero] at h

private theorem set_rdi {A B : Gprs} (x : BitVec 64) (h : A = { B with rdi := x }) (e : x = B.rdi) : A = B := by
  subst e; exact h

private theorem restored (p : Profile) (q : Shape) (g : Gprs) (r : Regs) :
    (restore p q).run (complete q g r) = result q g r := by
  unfold result debit
  dsimp only
  rw [← pay_eq, ← (path_words q r).1, ← (path_words q r).2]
  have hw := path_words q r
  have hi := rawHigh (argA q r) (argB q r)
  unfold complete
  dsimp only
  rw [← hw.1, ← hw.2, ← hi]
  cases q with
  | regs b w =>
    cases w
    · rfl
    · exact set_rdi (r.r1.toBitVec >>> 32) rfl (hiZ_eq r.r1)
  | ptr b t => cases t <;> rfl
  | spill => rfl

theorem kernel_result (p : Profile) (q : Shape) (g : Gprs) (r : Regs) :
    (kernel p q).run (pin g r) = result q g r := by
  rw [to_mid, mid_eq, restored]

theorem kernel_exec (p : Profile) (q : Shape) (s : State) (g : Gprs) (r : Regs)
    (ht : s.cpu.rflags.tf = false) (hr : s.cpu.gpr = pin g r)
    (hb : BytesAt p.feat s s.cpu.rip (kernel p q).bytes) :
    ExecSteps p (kernel p q).count s (fun u =>
      StateAt s u (s.cpu.rip.add (kernel p q).bytes.length) (result q g r)) := by
  have e := (kernel p q).exec s ht hb
  rw [hr, kernel_result] at e
  exact e

#trjitt_verify_axioms kernel_exec

/-! ## Store sequences. The host checks that the stack is writable and separate
    from code. No write is required to preserve the registers of a callee frame. -/
open Trjitt.Emit.MemAndCallSim

abbrev Write := Addr × BitVec 64

def commitWords : List Write → ZellicX86.Memory → ZellicX86.Memory
  | [], m => m
  | (a,x) :: xs, m => commitWords xs (writeBytes m a (toBytesLE x 8))

inductive Block (p : Profile) where
  | done
  | put (disp : Int32) (src : X64Reg) (rest : Block p)
  | math (code : Code p) (rest : Block p)

namespace Block
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

def bytes : Block prof → List Byte
  | .done => []
  | .put d r xs => mov64mr rbp d r ++ xs.bytes
  | .math c xs => c.bytes ++ xs.bytes

def count : Block prof → Nat
  | .done => 0
  | .put _ _ xs => 1 + xs.count
  | .math c xs => c.count + xs.count

def finish : Block prof → Gprs → Gprs
  | .done, g => g
  | .put _ _ xs, g => xs.finish g
  | .math c xs, g => xs.finish (c.run g)

def writes : Block prof → Gprs → List Write
  | .done, _ => []
  | .put d r xs, g => (g.rbp + d.toBitVec.signExtend 64, g.get r) :: xs.writes g
  | .math c xs, g => xs.writes (c.run g)

structure Ready (p : Profile) (s : State) (bs : List Byte) (ws : List Write) : Prop where
  tf : s.cpu.rflags.tf = false
  ac : s.cpu.rflags.ac = false
  priv : X86PrivNoAlias s.proc.mm.mem
  code : BytesAt p.feat s s.cpu.rip bs
  writable : ∀ w ∈ ws, X86SpanPerm p.feat s ⟨w.1, 8⟩ .write
  separate : ∀ w ∈ ws, ∀ i, i < bs.length → ∀ k, k < 8 →
    s.cpu.rip.add i ≠ w.1.add k

private theorem Ready.tail {s t : State} {bs cs : List Byte} {ws : List Write} {g : Gprs}
    (h : Ready prof s (bs ++ cs) ws) (e : StateAt s t (s.cpu.rip.add bs.length) g) :
    Ready prof t cs ws := by
  refine ⟨e.tf_false, e.ac_eq.trans h.ac, by rw [e.proc_eq]; exact h.priv,
    by rw [e.rip_eq]; exact e.bytesAt h.code.append_right, ?_, ?_⟩
  · intro w hw i hi
    rw [e.proc_eq, e.pkru_eq]
    exact h.writable w hw i hi
  · intro w hw i hi k hk
    rw [e.rip_eq, addr_add_add]
    exact h.separate w hw _ (by rw [List.length_append]; omega) _ hk

private theorem Ready.write {s : State} {bs : List Byte} {ws : List Write} {a : Addr} {x : BitVec 64}
    (h : Ready prof s bs ((a,x) :: ws)) :
    Ready prof (s.withMem (writeBytes s.proc.mm.mem a (toBytesLE x 8))) bs ws := by
  refine ⟨h.tf, h.ac, x86_writeBytes_preserves_noAlias _ _ _ h.priv, ?_, ?_, ?_⟩
  · intro i hi
    have hc := h.code i hi
    refine ⟨hc.1, ?_, ?_⟩
    · dsimp only [State.withMem]
      rw [x86_writeBytes_preserves_check _ _ _ _ _ _ _ h.priv]
      exact hc.2.1
    · dsimp only [State.withMem]
      rw [x86_readByte_writeBytes_other _ _ _ _ h.priv]
      · exact hc.2.2
      · intro k hk
        exact h.separate _ (List.mem_cons_self ..) i hi k (by simpa [toBytesLE] using hk)
  · exact fun w hw => (h.writable w (List.mem_cons_of_mem _ hw)).of_writeBytes _ _ h.priv
  · exact fun w hw => h.separate w (List.mem_cons_of_mem _ hw)

private theorem subrun {s t u : State} {bs cs : List Byte} {ws : List Write} {g g' : Gprs}
    (e : StateAt s t (s.cpu.rip.add bs.length) g)
    (f : StateAt (t.withMem (commitWords ws t.proc.mm.mem)) u (t.cpu.rip.add cs.length) g') :
    StateAt (s.withMem (commitWords ws s.proc.mm.mem)) u (s.cpu.rip.add (bs ++ cs).length) g' := by
  refine ⟨?_, f.pkru_eq.trans e.pkru_eq, ?_, f.tf_false, f.gprs_eq, f.vec_eq.trans e.vec_eq,
    f.thread_eq.trans e.thread_eq, f.acdf_eq.trans e.acdf_eq⟩
  · rw [f.proc_eq]
    dsimp only [State.withMem]
    rw [e.proc_eq]
  · rw [f.rip_eq, e.rip_eq, addr_add_add, List.length_append]

theorem exec (xs : Block prof) (s : State) (g : Gprs) (hg : s.cpu.gpr = g)
    (h : Ready prof s xs.bytes (xs.writes g)) :
    ExecSteps prof xs.count s (fun u =>
      StateAt (s.withMem (commitWords (xs.writes g) s.proc.mm.mem)) u
        (s.cpu.rip.add xs.bytes.length) (xs.finish g)) := by
  induction xs generalizing s g with
  | done =>
    subst g
    exact ExecSteps.zero (stateAt_refl s h.tf)
  | math c xs ih =>
    rw [bytes, writes] at h
    rw [count, bytes, writes, finish]
    refine ExecSteps.trans (c.exec s h.tf h.code.append_left) ?_
    intro t e
    rw [hg] at e
    exact (ih t _ e.gprs_eq (h.tail e)).mono fun _ f => subrun e f
  | put d r xs ih =>
    rw [bytes, writes] at h
    rw [count, bytes, writes, finish, commitWords]
    let a := g.rbp + d.toBitVec.signExtend 64
    let s' := s.withMem (writeBytes s.proc.mm.mem a (toBytesLE (g.get r) 8))
    have step : ExecSteps prof 1 s (fun t =>
        StateAt s' t (s.cpu.rip.add (mov64mr rbp d r).length) g) := by
      refine (step_mov64mr_df prof s rbp d r ⟨a, 8⟩ 0 h.tf h.ac
        (h.writable (a, g.get r) (List.mem_cons_self ..)) (Nat.le_refl 8)
        ((congrArg (fun u : Gprs => u.get rbp + d.toBitVec.signExtend 64) hg).trans
          (addr_add_zero a).symm) h.code.append_left).mono ?_
      rintro t ⟨hp,hk,hi,ht,ha,hr,hv,hh,hd⟩
      rw [show Addr.add (⟨a, 8⟩ : HostSpan).base 0 = a from addr_add_zero a, hg] at hp
      exact ⟨hp, hk, hi, ht, hr.trans hg, hv, hh, Prod.ext (ha.trans h.ac.symm) hd⟩
    refine ExecSteps.trans (n1 := 1) (n2 := xs.count) step ?_
    intro t e
    have e' : StateAt s' t (s'.cpu.rip.add (mov64mr rbp d r).length) g := e
    have hx : Ready prof t xs.bytes (xs.writes g) := (Ready.write (a := a) (x := g.get r) h).tail e'
    refine (ih t g e.gprs_eq hx).mono ?_
    intro u f
    exact subrun (ws := xs.writes g) (cs := xs.bytes) (bs := mov64mr rbp d r) e' f

end Block

/-- Contiguous 4 KiB frames. The 47-slot path has a private carry spill.
    Its final value is always d, so a single store suffices in private RAM. -/
def stores (p : Profile) (q : Shape) (bias disp : Int32) : Block p :=
  let out := Block.put (bias + disp) rax (.put (bias + disp + 8) rdx (.done : Block p))
  let last := match q with
    | .regs .. => Block.done
    | .ptr .. => out
    | .spill => Block.put (bias + 4088) rcx out
  .put (bias + Int32.ofInt (4096 + q.first.toInt)) (if q.byReg then rsi else r8)
    (.put (bias + Int32.ofInt (4096 + q.second.toInt)) rdi (.math (kernel p q) last))

/-- Explicit host log, independent of the x86 code generator. -/
def log (q : Shape) (bias disp : Int32) (g : Gprs) (r : Regs) : List Write :=
  let dst := fun (d : Int32) => g.rbp + d.toBitVec.signExtend 64
  let z := result q g r
  let out := [(dst (bias+disp), z.rax), (dst (bias+disp+8), z.rdx)]
  (dst (bias + Int32.ofInt (4096 + q.first.toInt)), (argAH q r).toBitVec) ::
    (dst (bias + Int32.ofInt (4096 + q.second.toInt)), r.r1.toBitVec) ::
    match q with
    | .regs .. => []
    | .ptr .. => out
    | .spill => (dst (bias+4088), flag (carryL r.r2 r.r4)) :: out

theorem store_result (p : Profile) (q : Shape) (bias disp : Int32) (g : Gprs) (r : Regs) :
    (stores p q bias disp).finish (pin g r) = result q g r ∧
    (stores p q bias disp).writes (pin g r) = log q bias disp g r := by
  unfold stores
  dsimp only [Block.finish, Block.writes]
  rw [kernel_result]
  cases q <;> simp only [Block.finish, Block.writes, log, Shape.byReg, Bool.false_eq_true,
    ↓reduceIte, Gprs.get, rdi, rsi, r8, rax, rcx, rdx, pin, argAH, argA, argB, result]
  all_goals exact ⟨trivial, trivial⟩

/-- Entire funded path, including host spills, both result stores for the
    pointer ABI, exact CU, all volatile registers and fallthrough RIP. -/
theorem funded_exec (p : Profile) (q : Shape) (bias disp : Int32) (s : State) (g : Gprs) (r : Regs)
    (hr : s.cpu.gpr = pin g r)
    (h : Block.Ready p s (stores p q bias disp).bytes (log q bias disp g r)) :
    ExecSteps p (stores p q bias disp).count s (fun u =>
      StateAt (s.withMem (commitWords (log q bias disp g r) s.proc.mm.mem)) u
        (s.cpu.rip.add (stores p q bias disp).bytes.length) (result q g r)) := by
  have e := store_result p q bias disp g r
  rw [← e.2] at h
  have a := (stores p q bias disp).exec s _ hr h
  rw [e.1, e.2] at a
  exact a

#trjitt_verify_axioms funded_exec

open Trjitt.Tactics.FrameSpec Trjitt.Backend.X64EmitOps

/-- A single direct-call certificate and machine trace. R15 at the splice
    equals the caller's meter less one. The two memories are specified by
    their respective guest and host logs, for the embedding to relate. -/
theorem funded_sequence {f : Nat} {q : Shape} (hd : Decoded p v text v.staticSyscalls)
    (cert : multi3Cert v text f = some q) (sys : SyscallHandler) (s : VmState)
    (hc : Fetch p s.pc (.callImm f)) (ok : CallOk p s f) (sz : s.regs.size = 11)
    (hb : Budget s (q.bound + 1)) (out : GuestMem)
    (a : Profile) (bias disp : Int32) (host : State) (g : Gprs) :
    let t := enterCall p s f
    let r := Regs.ofArray t.regs
    let n := debit q (argA q r) (argB q r)
    let u := leave t n ((route q r).result.regs r) out
    let xs := stores a q bias disp
    let ws := log q bias disp g r
    MemoryOK p.cfg r (route q r).events s.mem out →
    host.cpu.gpr = pin g r → g.r15 = t.cu.toBitVec → Block.Ready a host xs.bytes ws →
    Reaches p sys s (n+1) u ∧ u.cu.toInt = s.cu.toInt - (n+1 : Nat) ∧
    ExecSteps a xs.count host (fun h =>
      StateAt (host.withMem (commitWords ws host.proc.mm.mem)) h
        (host.cpu.rip.add xs.bytes.length) (result q g r) ∧ h.cpu.gpr.r15 = u.cu.toBitVec ∧
        pin h.cpu.gpr (Regs.ofArray u.regs) = h.cpu.gpr) := by
  intro t r n u xs ws hm hg hu hr
  have h := multi3Cert_sound hd cert sys s hc ok sz hb out hm
  refine ⟨h.1, h.2.1, (funded_exec a q bias disp host g r hg hr).mono ?_⟩
  intro h' he
  refine ⟨he, ?_, ?_⟩
  · rw [he.gprs_eq]
    change g.r15 - BitVec.ofNat 64 n = (t.cu - Int64.ofInt (n : Nat)).toBitVec
    rw [hu, Int64.toBitVec_sub, Int64.toBitVec_ofInt, BitVec.ofInt_natCast]
  · rw [he.gprs_eq]
    rfl

#trjitt_verify_axioms funded_sequence


set_option Elab.async false in
set_option maxHeartbeats 2000000 in
/-- The sequence checked by the processor model is the body the emitter appends. -/
theorem bodyBytes_eq (p : Profile) (q : Shape) (bias disp : Int32) :
    bodyBytes q bias disp = (stores p q bias disp).bytes := by
  cases q
  case' ptr b t => cases t
  case' regs b w => cases w
  all_goals dsimp only [bodyBytes, stores, Block.bytes, kernel, alignArgs, crosses, wide, combine,
    restore, cmpAdd, crossAdd, lowPay, Code.thenDo, regsCode, RegInsn.bytes, Shape.byReg, Bool.false_eq_true,
    ↓reduceIte, iMov64rr, iMov32rr, iMov32ri, iAlu64rr, iAlu64ri, iImul64rr, iShift64imm, iMul64,
    RegInsn.set1, RegInsn.set2]
  all_goals simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append, ← List.append_assoc]

#trjitt_verify_axioms bodyBytes_eq

end Native

/-! ## Packed steps, including the optimized shift and conditional-set macros -/

open Trjitt.Ir
open Trjitt.Backend.X64BlockRun (Took GPath)
variable {ir : PackedIrProg} {s : VmState} {k : Nat} {r R : Regs} {c u : Cursor}
  {m out : GuestMem}


/-- The backend ABI allows extra entries after r10. Preserve that tail verbatim. -/
def withTail (R : Regs) (s : VmState) : Array UInt64 :=
  R.arr ++ s.regs.extract 11 s.regs.size

theorem withTail_get (R : Regs) (s : VmState) {i : Nat} (h : i < 11) :
    (withTail R s)[i]! = R.get i := by
  have hi : i < R.arr.size := h
  rw [withTail, ← Regs.arr_get, getElem!_pos _ _ (by rw [Array.size_append]; omega),
    Array.getElem_append_left hi, getElem!_pos R.arr i hi]

private theorem withTail_set (R : Regs) (s : VmState) {i : Nat} (x : UInt64) (hi : i < 11) :
    (withTail R s).set! i x = withTail (R.set i x) s := by
  rw [withTail, withTail, ← Regs.arr_set, Array.set!_eq_setIfInBounds, Array.set!_eq_setIfInBounds,
    Array.setIfInBounds_append_left (show i < R.arr.size from hi)]

private theorem withTail_init (s : VmState) (hs : 11 ≤ s.regs.size) :
    withTail (Regs.ofArray s.regs) s = s.regs := by
  have h : (Regs.ofArray s.regs).arr = s.regs.extract 0 11 := by
    have sz : (s.regs.extract 0 11).size = 11 := by simp [hs]
    rw [← Regs.ofArray_arr sz]
    congr 1
    unfold Regs.ofArray
    congr 1 <;> rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), Array.getElem_extract] <;> rfl
  rw [withTail, h, Array.extract_append_extract, Nat.max_eq_right hs]
  simp

def backToCaller (s : VmState) (k : Nat) (R : Regs) (m : GuestMem) : VmState :=
  let u := leave s k R m
  { u with regs := u.regs ++ s.regs.extract 11 s.regs.size }

private def pst (s : VmState) (pc k : Nat) (R : Regs) (m : GuestMem) :=
  { St s pc k R m with regs := withTail R s }

private def inRegs : Insn → Prop
  | .alu64Reg _ d a | .jcc64Reg _ d a _ | .ldx _ d a _ | .stx _ d a _ =>
    d.toNat < 11 ∧ a.toNat < 11
  | .alu64Imm _ d _ => d.toNat < 11
  | _ => False

private theorem scalar_ok {op : IrOpView} {i : Insn} (h : scalar op = some i)
    (ho : op.operandOk ir.version ir.numSlots c.pc = true) : inRegs i := by
  have ht : (10 : UInt8).toNat = 10 := rfl
  unfold scalar at h
  split at h <;> cases h <;>
    simp only [inRegs, IrOpView.operandOk, wregOk, rregOk, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, decide_eq_true_eq, ht] at ho ⊢ <;> try omega
  rcases ho with h | ⟨hd, _⟩
  · omega
  · rw [hd.1, ht]; decide

private abbrev packed (s : VmState) (pc k : Nat) (R : Regs) (m : GuestMem) :=
  PackedIrState.clearWins (pst s pc k R m)

private theorem hot (hl : ¬(s.cu - Int64.ofInt k) ≤ 0) (hp : c.pc < ir.numSlots) :
    stepPackedIr ir sys (packed s c.pc k R m) =
    stepOpView ir sys (ir.getSlot c.pc) (packed s c.pc k R m) false := by
  simp only [stepPackedIr, packed, PackedIrState.clearWins, pst, St, hl, Nat.not_le.mpr hp,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem scalar_eq {op : IrOpView} {i : Insn} (h : scalar op = some i)
    (vm : VmState) :
    stepOpView ir sys op (.clearWins vm) false =
      stepOpView ir sys (IrOpView.ofInsn i) (.clearWins vm) false := by
  unfold scalar at h
  split at h <;> cases h <;> first | rfl | skip
  simp only [stepOpView, IrOpView.ofInsn, PackedIrState.getWin, PackedIrState.clearWins,
    ite_self, execFastWinStore, GuestMem.storeWithCfg, IrOpView.slotSpan]
  cases ir.cfg.enableStackFrameGaps <;> rfl

private theorem scalar_sound {op : IrOpView} {i : Insn}
    (ho : op.operandOk ir.version ir.numSlots c.pc = true)
    (hs : scalar op = some i) (h : advance c i = some u)
    (ha : Agrees r c R) (he : Effects ir.cfg r c.todo m out) :
    ∃ R' m', stepOpView ir sys op (packed s c.pc k R m) false =
      .cont (packed s u.pc (k+1) R' m') ∧ Agrees r u R' ∧ Effects ir.cfg r u.todo m' out := by
  have hr := scalar_ok hs ho
  rw [scalar_eq hs]
  have hag := ha
  unfold Agrees at hag
  unfold advance at h
  split at h <;> simp only [inRegs] at hr
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨_, m, ?_, put_ok ha _ z _, he⟩
    simp (disch := omega) only [packed, PackedIrState.clearWins, pst, St, stepOpView, IrOpView.ofInsn,
      VmState.getReg, withTail_get, hag, compute_ok ir.version false r hz, PackedIrState.setReg,
      VmState.setReg, withTail_set, tick, IrOpView.slotSpan, Bool.false_and]
    rfl
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨_, m, ?_, put_ok ha _ z _, he⟩
    have hu := compute_ok ir.version true r hz
    rw [E.val] at hu
    simp (disch := omega) only [packed, PackedIrState.clearWins, pst, St, stepOpView, IrOpView.ofInsn,
      VmState.getReg, withTail_get, hag, hu, PackedIrState.setReg, VmState.setReg, withTail_set,
      tick, IrOpView.slotSpan, Bool.false_and]
    rfl
  · split at h
    · rename_i b off val es ht
      split at h
      · rename_i eq
        cases h
        rw [ht, Effects] at he
        refine ⟨_, m, ?_, put_ok ha _ val _, he.2⟩
        have hw := he.1
        unfold ea at hw
        simp (disch := omega) only [packed, PackedIrState.clearWins, pst, St, stepOpView, IrOpView.ofInsn, VmState.getReg,
          withTail_get, hag, eq.1, eq.2, sextInt64, hw, PackedIrState.setReg, VmState.setReg,
          withTail_set, tick, IrOpView.slotSpan, Bool.false_and]
        rfl
      · cases h
    · cases h
  · split at h
    · rename_i b off val es ht
      split at h
      · rename_i eq
        cases h
        rw [ht, Effects] at he
        obtain ⟨m', hw, hr⟩ := he
        refine ⟨R, m', ?_, ha, hr⟩
        unfold ea at hw
        simp (disch := omega) only [packed, PackedIrState.clearWins, pst, St, stepOpView, IrOpView.ofInsn, VmState.getReg,
          withTail_get, hag, eq.1, eq.2.1, eq.2.2, sextInt64, hw, tick, IrOpView.slotSpan, Bool.false_and]
      · cases h
    · cases h
  · split at h
    · rename_i x y t es ht
      split at h
      · rename_i eq
        cases h
        rw [ht, Effects] at he
        refine ⟨R, m, ?_, ha, he.2⟩
        simp (disch := omega) only [packed, PackedIrState.clearWins, pst, St, stepOpView, IrOpView.ofInsn, VmState.getReg,
          withTail_get, hag, cond_ok r eq, he.1, tick, IrOpView.slotSpan, Bool.false_and]
      · cases h
    · cases h
  · cases h

private theorem macro_took {cost : Nat} {d : Reg} {x : UInt64} {ooc : Nat → Nat}
    (hd : d.toNat < 11) (hc : 1 < cost) (hb : (cost : Int) ≤ (s.cu - Int64.ofInt k).toInt)
    (hs : let st := packed s c.pc k R m
          stepPackedIr ir sys st = stepMacroCond st cost ooc
            ({ st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt cost } }.setReg d x (c.pc+3))) :
    Took ir sys cost (packed s c.pc k R m) (packed s (c.pc+3) (k+cost) (R.set d.toNat x) m) := by
  refine .inr ⟨fun j => { (pst s c.pc k R m) with cu := (s.cu - Int64.ofInt k) - Int64.ofInt j, pc := ooc j }, ?_, hc⟩
  dsimp only at hs
  rw [hs, stepMacroCond]
  dsimp only
  change (cost : Int) ≤ (packed s c.pc k R m).vm.cu.toInt at hb
  rw [show Nat.max 1 cost = cost from Nat.max_eq_right (by omega), ite_eq_right (Int.not_lt.mpr hb),
    ite_eq_right (Nat.not_le.mpr hc)]
  dsimp only [packed, PackedIrState.clearWins, pst, St, PackedIrState.setReg, VmState.setReg, PackedIrState.invalidateWin]
  rw [← withTail_set _ _ _ hd, ← sub_ofInt s.cu k cost]

private theorem zext_val (a : E) (r : Regs) : zext32 (a.val r) = (shr (shl a)).val r := by
  simp only [shr, shl, E.val, evalAlu64, Option.getD_some, show ((32 : UInt64) &&& 63) = 32 by decide]
  apply UInt64.toNat_inj.mp
  rw [zext32, UInt64.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod (a.val r).toNat 32).trans (Multi3.lo32_toNat _).symm

private theorem step_sound {n : Nat} (hpc : c.pc < ir.numSlots)
    (ho : (ir.getSlot c.pc).operandOk ir.version ir.numSlots c.pc = true)
    (h : packedStep c (ir.getSlot c.pc) = some (n,u))
    (hl : ¬(s.cu - Int64.ofInt k) ≤ 0) (hb : (n : Int) ≤ (s.cu - Int64.ofInt k).toInt)
    (ha : Agrees r c R) (he : Effects ir.cfg r c.todo m out) :
    ∃ R' m', Took ir sys n (packed s c.pc k R m) (packed s u.pc (k+n) R' m') ∧
      Agrees r u R' ∧ Effects ir.cfg r u.todo m' out := by
  unfold packedStep at h
  split at h
  · rename_i d a hop
    rw [hop] at ho
    simp only [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk,
      Bool.and_eq_true, decide_eq_true_eq] at ho
    cases h
    refine ⟨_, m, ?_, put_ok ha d (shr (shl (c.file a.toNat))) c.todo, he⟩
    refine macro_took (c := c) (ooc := fun j => c.pc + j) (by omega) (by decide) hb ?_
    dsimp only
    rw [hot hl hpc, hop]
    have hx := (ha a.toNat)
    simp (disch := omega) only [packed, PackedIrState.clearWins, pst, St, stepOpView, stepMacroOp,
      VmState.getReg, withTail_get, hx, zext_val, stepMacroFixed]
    rfl
  · rename_i d a b tag hop
    rw [hop] at ho
    simp only [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk,
      Bool.and_eq_true, decide_eq_true_eq] at ho
    split at h
    · rename_i x y t es ht
      split at h
      · rename_i hv
        cases h
        rw [ht, Effects] at he
        have ⟨htg, hcond⟩ := Bool.and_eq_true_iff.mp hv
        have heval := cond_ok r hcond
        rw [← ha, ← ha, he.1] at heval
        have hsmall := of_decide_eq_true htg
        have tagbits : (tag &&& 0xFF).toUInt8 = tag.toUInt8 ∧
            ((tag >>> 8) &&& 1 == 1) = false ∧ ((tag >>> 16) &&& 1 == 1) = false := by
          have hlt : tag.toNat < 256 := hsmall
          have a0 : tag &&& 0xFF = tag := by
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_and]
            exact (Nat.and_two_pow_sub_one_eq_mod tag.toNat 8).trans (Nat.mod_eq_of_lt hlt)
          have a1 : tag >>> 8 = 0 := by
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
            exact Nat.div_eq_of_lt hlt
          have a2 : tag >>> 16 = 0 := by
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
            exact Nat.div_eq_of_lt (show tag.toNat < 65536 by omega)
          rw [a0, a1, a2]
          exact ⟨rfl,rfl,rfl⟩
        refine ⟨_, m, ?_, put_ok ha d (bit t) es, he.2⟩
        cases t <;> refine macro_took (c := c) (ooc := fun j => c.pc + j) (by omega) (by decide) hb ?_ <;>
          dsimp only <;> rw [hot hl hpc, hop] <;>
          simp (disch := omega) only [packed, PackedIrState.clearWins, pst, St, stepOpView, stepMacroOp, VmState.getReg,
            withTail_get, tagbits.1, tagbits.2.1, tagbits.2.2, Bool.false_eq_true, ↓reduceIte, heval] <;> rfl
      · cases h
    · cases h
  · obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    obtain ⟨i, hi, hu⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨R',m',hs,ha',he'⟩ := scalar_sound (s := s) (k := k) (sys := sys) ho hi hu ha he
    exact ⟨R',m',.inl ⟨(hot hl hpc).trans hs,rfl⟩,ha',he'⟩

set_option maxHeartbeats 600000 in
private theorem packedWalk_sound (hwf : OperandWf ir) (hf : 0 < s.frames.size) {z : Result} :
    ∀ {fuel n k : Nat} {c : Cursor} {R : Regs} {m : GuestMem}, packedWalk ir z fuel n c = true →
      Budget s (k + n + 1) → Agrees r c R → Effects ir.cfg r c.todo m out →
      GPath ir sys (n + 1) (packed s c.pc k R m) (.clearWins (backToCaller s (k+n+1) (z.regs r) out)) := by
  intro fuel
  induction fuel with
  | zero => intro n k c R m h; cases h
  | succ fuel ih =>
    intro n k c R m h hb ha he
    rw [packedWalk] at h
    split at h
    · cases h
    rename_i hlt
    have hp : c.pc < ir.numSlots := by omega
    have hl := live hb (k := k) (by omega)
    split at h
    · subst n
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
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
      unfold backToCaller
      rw [Nat.add_zero, ← eq]
      refine GPath.step (c := 1) (.inl ⟨?_,rfl⟩) (.refl _)
      rw [hot hl hp, hx]
      simp (disch := decide) only [packed, PackedIrState.clearWins, pst, St, stepOpView, ite_eq_left hf, leave, tick,
        VmState.setReg, withTail_set, Bool.false_and]
      unfold withTail
      rfl
    · split at h
      · rename_i j u hs
        obtain ⟨hj, hw⟩ := Bool.and_eq_true_iff.mp h
        have hj' := of_decide_eq_true hj
        have hcu := spent hb (k := k) (by omega)
        obtain ⟨R',m',hstep,ha',he'⟩ := step_sound (sys := sys) hp (hwf c.pc hp) hs hl
          (by unfold Budget at hb; omega) ha he
        have hh : k+j+(n-j)+1 = k+n+1 := by omega
        have hh' := ih (k := k+j) hw (hh.symm ▸ hb) ha' he'
        rw [hh] at hh'
        rw [show n+1 = n-j+1+j by omega]
        exact .step hstep hh'
      · cases h

/-- For every continuation, packed execution reaches the same result tuple and memory
    as the raw call, and charges the path-specific amount, including the callee exit. -/
theorem packedCert_sound {f : Nat} {q : Shape} (hwf : OperandWf ir) (cert : packedCert ir f q = true)
    (sys : SyscallHandler) (s : VmState) (hp : s.pc = f) (hf : 0 < s.frames.size)
    (sz : 11 ≤ s.regs.size) (hb : Budget s q.bound) (out : GuestMem)
    (hm : let r := Regs.ofArray s.regs
          MemoryOK ir.cfg r (route q r).events s.mem out) :
    let r := Regs.ofArray s.regs
    let n := debit q (argA q r) (argB q r)
    GPath ir sys n (.clearWins s) (.clearWins (backToCaller s n ((route q r).result.regs r) out)) := by
  intro r n
  have hn : 41 ≤ n ∧ n ≤ q.bound := charge_bounds _ _ _
  have h : ∀ c d, packedPath ir f q c d = true := by
    simp only [packedCert, Bool.and_eq_true] at cert
    intro c d
    cases c <;> cases d
    · exact cert.1.1.1
    · exact cert.1.1.2
    · exact cert.1.2
    · exact cert.2
  have hw : packedWalk ir (route q r).result q.bound (n-1) ⟨f, E.reg, (route q r).events⟩ = true :=
    h _ _
  have hw' := packedWalk_sound (sys := sys) (s := s) (k := 0) (R := r) (m := s.mem) (r := r) hwf hf hw
    (by unfold Budget at hb ⊢; omega) (fun _ => rfl) (effects_of_tests (tests_ok q r) hm)
  have e : packed s f 0 r s.mem = PackedIrState.clearWins s := by
    simp [packed, pst, St, r, withTail_init s sz, ← hp]
  change GPath ir sys (n-1+1) (packed s f 0 r s.mem) (.clearWins (backToCaller s (0+(n-1)+1) _ out)) at hw'
  rw [e, Nat.zero_add, Nat.sub_add_cancel (by omega : 1 ≤ n)] at hw'
  exact hw'

#trjitt_verify_axioms packedCert_sound

end Trjitt.Backend.X64FundedMulti3
