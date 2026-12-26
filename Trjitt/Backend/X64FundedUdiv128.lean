-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Emit.X64Step
import Trjitt.Decompile.Udiv128Code
import Trjitt.Ir.DeadStoreAndCopyDce

/-!
# Funded direct calls to unsigned 128-bit division

The argument guard is the one for unsigned DIV with RDX:RAX as dividend.
The body charge comes from the checked cost expression. These builtins
estimate quotient limbs and correct them. Counting set quotient bits
does not determine their cost.

The usual arithmetic postcondition intentionally forgets volatile registers
and private writes. Here we also compile a finite expression for those
effects. A product of two interpretations of the same certificate ties
every scratch byte and register to the very same run as the arithmetic.
-/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedUdiv128
open Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile
open Trjitt.Decompile.MemFrame Trjitt.Decompile.Summary Trjitt.Decompile.Udiv128

/-- Both words produced by hardware. The guest wrapper returns just the quotient. -/
structure DivResult where
  quot : UInt64
  rem : UInt64

def divq (lo hi d : UInt64) : DivResult :=
  ⟨lowW (nat2 lo hi / d.toNat), lowW (nat2 lo hi % d.toNat)⟩

theorem divq_exact (lo hi d : UInt64) (h : hi < d) :
    d ≠ 0 ∧ nat2 lo hi / d.toNat < 2^64 ∧
    (divq lo hi d).quot.toNat = nat2 lo hi / d.toNat ∧
    (divq lo hi d).rem.toNat = nat2 lo hi % d.toNat ∧
    (divq lo hi d).rem < d ∧
    nat2 lo hi = d.toNat * (divq lo hi d).quot.toNat + (divq lo hi d).rem.toNat := by
  have h₁ := UInt64.lt_iff_toNat_lt.mp h
  have hd : 0 < d.toNat := by omega
  have hq : nat2 lo hi / d.toNat < 2^64 := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    have := lo.toNat_lt
    unfold nat2
    omega
  have hr := Nat.mod_lt (nat2 lo hi) hd
  have hr' := Nat.lt_trans hr d.toNat_lt
  simp only [divq, lowW_toNat, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hr']
  exact ⟨by intro he; subst d; exact absurd hd (by decide), hq, trivial, trivial, UInt64.lt_iff_toNat_lt.mpr (by
    rw [lowW_toNat, Nat.mod_eq_of_lt hr']; exact hr), (Nat.div_add_mod _ _).symm⟩

def fits (s : Spec) (r : Regs) : Bool :=
  s.arg r 3 == 0 && s.arg r 1 < s.arg r 2

def result (s : Spec) (r : Regs) : DivResult :=
  divq (s.arg r 0) (s.arg r 1) (s.arg r 2)

theorem result_words {s : Spec} {r : Regs} (hk : s.kind = .div) (h : fits s r) :
    s.ok r ∧ s.words r = [(result s r).quot, 0] := by
  simp only [fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hd : nat2 (s.arg r 2) (s.arg r 3) = (s.arg r 2).toNat := by simp [h.1, nat2]
  have hq := (divq_exact (s.arg r 0) _ _ h.2).2.1
  refine ⟨fun _ => by rw [hd]; have := UInt64.lt_iff_toNat_lt.mp h.2; omega, ?_⟩
  simp only [Spec.words, hk, Kind.words, hd, highW, Nat.div_eq_of_lt hq]
  rfl

/-! ## A finite expression for all effects inside the call

Each node binds a value, selects a branch or evaluates a scoped subexpression.
No VM frames, instruction fetches, program counters, fuel or meter tests occur
in evaluation. The compiler can share both arms' common suffix by (layer, PC).
An arbitrary value at an exhausted layer is safe only because the proof below
shows the expression reaches a return before exhausting the layers. -/

inductive Effects where
  | done
  | assign (d : Nat) (value : Regs → UInt64) (next : Effects)
  | read (d : Nat) (addr : Regs → UInt64) (width : MemWidth) (next : Effects)
  | write (addr value : Regs → UInt64) (next : Effects)
  | choose (test : Regs → Bool) (yes no : Effects)
  | scope (sp : Regs → UInt64) (inner next : Effects)

abbrev Values := Regs × GuestMem

def Effects.eval (cfg : AgaveConfig) (r : Regs) (m : GuestMem) : Effects → Values
  | .done => (r, m)
  | .assign d v k => k.eval cfg (r.set d (v r)) m
  | .read d a w k => k.eval cfg (r.set d ((m.loadWithCfg cfg w (a r)).getD 0)) m
  | .write a v k => k.eval cfg r ((m.storeWithCfg cfg .b8 (a r) (v r)).getD m)
  | .choose c t f => if c r then t.eval cfg r m else f.eval cfg r m
  | .scope sp b k =>
    let x := b.eval cfg (r.set 10 (sp r)) m
    k.eval cfg (back x.1 r) x.2

def layer (p : VerifiedProgram) (k : Nat → Effects) (pc : Nat) : Effects :=
  if pc < p.numSlots then
    match p.insns[pc]! with
    | some (.alu64Imm op d i) =>
      .assign d.toNat (fun r => (evalAlu64 p.version op true (r.get d.toNat) (sext32To64 i)).getD 0) (k (pc+1))
    | some (.alu64Reg op d s) =>
      .assign d.toNat (fun r => (evalAlu64 p.version op false (r.get d.toNat) (r.get s.toNat)).getD 0) (k (pc+1))
    | some (.lddw d v) => .assign d.toNat (fun _ => v) (k (pc+2))
    | some (.ldx w d s o) => .read d.toNat (fun r => ea (r.get s.toNat) o) w (k (pc+1))
    | some (.stx .b8 d s o) => .write (fun r => ea (r.get d.toNat) o) (fun r => r.get s.toNat) (k (pc+1))
    | some (.ja o) => k (jumpTargetPc pc o)
    | some (.jcc64Imm c d o i) =>
      .choose (fun r => evalJcc64 c (r.get d.toNat) (sext32To64 i)) (k (jumpTargetPc pc o)) (k (pc+1))
    | some (.jcc64Reg c d s o) =>
      .choose (fun r => evalJcc64 c (r.get d.toNat) (r.get s.toNat)) (k (jumpTargetPc pc o)) (k (pc+1))
    | some (.callImm f) => .scope (fun r => r.get 10 + bump p) (k f) (k (pc+1))
    | _ => .done
  else .done

/-- Materialize the map before returning a successor function. A curried
definition returning a function can rebuild the map at every lookup. -/
private structure Level where
  entries : Std.HashMap Nat Effects
  fallback : Nat → Effects

private def Level.atPc (l : Level) (pc : Nat) : Effects :=
  match l.entries[pc]? with | some v => v | none => l.fallback pc

/-- Sharing is a compilation optimization. Missing a PC only loses sharing. -/
private def memo (pcs : List Nat) (f : Nat → Effects) : Level :=
  let t := pcs.foldl (fun (a : Std.HashMap Nat Effects) i => a.insert i (f i)) {}
  ⟨t, f⟩

private theorem memo_eq (pcs : List Nat) (f : Nat → Effects) : (memo pcs f).atPc = f := by
  have inv : ∀ (l : List Nat) (a : Std.HashMap Nat Effects),
      (∀ i v, a[i]? = some v → v = f i) →
      ∀ i v, (l.foldl (fun t j => t.insert j (f j)) a)[i]? = some v → v = f i := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons j l ih =>
      intro a h
      apply ih
      intro i v hv
      rw [Std.HashMap.getElem?_insert] at hv
      split at hv
      · rename_i he; cases hv; rw [beq_iff_eq.mp he]
      · exact h i v hv
  funext i
  unfold Level.atPc memo
  dsimp only
  split
  · exact inv pcs {} (by simp) i _ (by assumption)
  · rfl

private def layers (p : VerifiedProgram) (pcs : List Nat) : Nat → Level
  | 0 => ⟨{}, fun _ => .done⟩
  | n+1 => memo pcs (layer p (layers p pcs n).atPc)

private def levels (p : VerifiedProgram) (pcs : List Nat) (n : Nat) : Nat → Effects :=
  (layers p pcs n).atPc

private theorem levels_succ (p : VerifiedProgram) (pcs : List Nat) (n : Nat) :
    levels p pcs (n+1) = layer p (levels p pcs n) := by
  unfold levels
  rw [layers, memo_eq]

variable {p : VerifiedProgram} {pcs : List Nat} {sys : SyscallHandler}

/-- Once a suffix has a value, prefixing a segment preserves it given
enough layers. This form composes across joins and nested calls. -/
private def Gives (p : VerifiedProgram) (pcs : List Nat) (pc : Nat) (r : Regs) (m : GuestMem)
    (k : Nat) (v : Values) : Prop :=
  ∀ j, k ≤ j → (levels p pcs j pc).eval p.cfg r m = v

private def Segment (p : VerifiedProgram) (pcs : List Nat) (pc : Nat) (r : Regs) (m : GuestMem)
    (n target : Nat) (r' : Regs) (m' : GuestMem) : Prop :=
  ∀ k v, Gives p pcs target r' m' k v → Gives p pcs pc r m (k+n) v

private theorem finish {pc : Nat} (h : Fetch p pc .exit) (r : Regs) (m : GuestMem) :
    Gives p pcs pc r m 1 (r,m) := by
  rintro (_|j) hj
  · omega
  · rw [levels_succ, layer, ite_eq_left h.1, h.2]; rfl

private theorem single {pc pc' : Nat} {r r' : Regs} {m m' : GuestMem}
    (h : ∀ j, (layer p (levels p pcs j) pc).eval p.cfg r m =
      (levels p pcs j pc').eval p.cfg r' m') : Segment p pcs pc r m 1 pc' r' m' := by
  rintro k v hk (_|j) hj
  · omega
  · rw [levels_succ, h]
    exact hk j (by omega)

private theorem nested {pc f n t : Nat} {r r' : Regs} {m m' : GuestMem}
    (h : Fetch p pc (.callImm f)) (hx : Fetch p t .exit)
    (b : Segment p pcs f (r.set 10 (r.get 10 + bump p)) m n t r' m') :
    Segment p pcs pc r m (n+2) (pc+1) (back r' r) m' := by
  rintro k v hk (_|j) hj
  · omega
  · have hb := b 1 _ (finish hx _ _) j (by omega)
    rw [levels_succ, layer, ite_eq_left h.1, h.2]
    simp only [Effects.eval, hb]
    exact hk j (by omega)

/-- The ordinary VM and the expression are interpreted in lockstep, including
the private writes hidden by the standard frame postcondition. -/
private def product (p : VerifiedProgram) (sys : SyscallHandler) (pcs : List Nat) : World p :=
  { vm p sys with
    Go := fun s i r m n j t u => (vm p sys).Go s i r m n j t u ∧ Segment p pcs i r m n j t u
    refl := ⟨(vm p sys).refl, fun _ _ h => h⟩
    trans := fun a b => ⟨(vm p sys).trans a.1 b.1, by
      intro k v hv j hj
      exact a.2 _ _ (b.2 k v hv) j (by omega)⟩
    aluI := fun hf hv => ⟨(vm p sys).aluI hf hv, single fun _ => by
      rw [layer, ite_eq_left hf.1, hf.2]; simp only [Effects.eval, hv, Option.getD_some]⟩
    aluR := fun hf hv => ⟨(vm p sys).aluR hf hv, single fun _ => by
      rw [layer, ite_eq_left hf.1, hf.2]; simp only [Effects.eval, hv, Option.getD_some]⟩
    lddw := fun hf => ⟨(vm p sys).lddw hf, single fun _ => by
      rw [layer, ite_eq_left hf.1, hf.2]; rfl⟩
    ldx := fun hf hv => ⟨(vm p sys).ldx hf hv, single fun _ => by
      rw [layer, ite_eq_left hf.1, hf.2]; simp only [Effects.eval]; rw [show GuestMem.loadWithCfg .. = _ from hv]; rfl⟩
    stx := fun hf hv => ⟨(vm p sys).stx hf hv, single fun _ => by
      rw [layer, ite_eq_left hf.1, hf.2]; simp only [Effects.eval]; rw [show GuestMem.storeWithCfg .. = _ from hv]; rfl⟩
    ja := fun hf => ⟨(vm p sys).ja hf, single fun _ => by rw [layer, ite_eq_left hf.1, hf.2]⟩
    jccI := fun hf hs => ⟨(vm p sys).jccI hf hs, single fun _ => by
      rw [layer, ite_eq_left hf.1, hf.2]; simp only [Effects.eval]; split <;> rfl⟩
    jccR := fun hf => ⟨(vm p sys).jccR hf, single fun _ => by
      rw [layer, ite_eq_left hf.1, hf.2]; simp only [Effects.eval]; split <;> rfl⟩
    call := fun hf ht hi hr hx b => ⟨(vm p sys).call hf ht hi hr hx b.1, nested hf hx b.2⟩ }


/-- Shared suffixes for the wrapper, the division and the arithmetic helpers. -/
def compileEffects (p : VerifiedProgram) (f bound : Nat) : Effects :=
  let pcs := (needs p f).flatMap fun t => (dfs p reach {} ({}, none) t).1.toList
  levels p pcs bound f

/-! ## A loop-free charge expression

The input to a native lowering is a sum of constants and conditional
costs. A binding names the next five quotient-estimate temporaries.
There are no backedges. All entry paths to the next estimate can share
the same suffix. Terms include CLZ, shifts, multiply-high and comparison.
-/
inductive Charge where
  | zero
  | add (constant : Nat) (bits : Bits) (rest : Charge)
  | select (condition : T) (yes no : Charge)
  | bind (vars : Roles) (rest : Charge)

def Charge.eval (ρ : Nat → UInt64) : Charge → Nat
  | .zero => 0
  | .add k b rest => k + b.val ρ + rest.eval ρ
  | .select c a b => if c.den ρ != 0 then a.eval ρ else b.eval ρ
  | .bind r rest => rest.eval (r.env ρ)

private def lower (again : Roles → Charge) (start : Roles → Nat → Bits → Way → Charge) :
    Way → Charge
  | .done => .zero
  | .back r => again r
  | .fork c ka wa a kb wb b =>
    .select c (.add ka wa (lower again start a)) (.add kb wb (lower again start b))
  | .loop r k w body => start r k w body

private theorem lower_eq (again : Roles → Charge) (start : Roles → Nat → Bits → Way → Charge)
    (ρ : Nat → UInt64) (w : Way) :
    (lower again start w).eval ρ =
      w.eval (fun r => (again r).eval ρ) (fun r k b a => (start r k b a).eval ρ) ρ := by
  induction w <;> simp_all only [lower, Charge.eval, Way.eval]

private def expand (k : Nat) (w : Bits) (body : Way) : Nat → Charge
  | 0 => .zero
  | n+1 =>
    let tail := expand k w body n
    .add k w (lower (fun r => .bind r tail) (fun _ _ _ _ => .zero) body)

private theorem expand_eq (k : Nat) (w : Bits) (body : Way) (n : Nat) (ρ : Nat → UInt64) :
    (expand k w body n).eval ρ = passes k w body n ρ := by
  induction n generalizing ρ with
  | zero => rfl
  | succ n ih => simp only [expand, Charge.eval, lower_eq, ih, passes]

def charge (c : Cost) : Charge :=
  .add c.k c.w (lower (fun _ => .zero)
    (fun r k w body => .bind r (expand k w body 3)) c.way)

theorem charge_eq (c : Cost) (ρ : Nat → UInt64) :
    (charge c).eval ρ = c.steps ρ := by
  simp only [charge, Charge.eval, lower_eq, expand_eq, Cost.steps, Cost.eval]
  rfl

#trjitt_verify_axioms charge_eq

/-- Body debit, after charging the direct call. The certified expression
contains at most three evaluations of its loop body (see Udiv128.loops). -/
def debit (s : Spec) (r : Regs) : Nat :=
  (charge s.cost).eval (operands (s.arg r 0) (s.arg r 1) (s.arg r 2) 0)

theorem debit_eq {s : Spec} {r : Regs} (h : fits s r) : debit s r = s.steps r := by
  simp only [fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rw [debit, charge_eq, Spec.steps, h.1]

/-- A backend can use the compact host representation of the cost. -/
theorem words_debit {s : Spec} {r : Regs} {ws : Array UInt64}
    (hw : codeOf s.cost = some ws) (h : fits s r) :
    (decode ws).map (fun c => c.steps (operands (s.arg r 0) (s.arg r 1) (s.arg r 2) 0)) =
      some (s.steps r) := by
  rw [codeOf_sound hw, ← debit_eq h, debit, charge_eq]; rfl

/-- Replace the quotient at its ABI destination with the DIV result.
The rest, including temporary stack words, comes from the effects expression. -/
def install (cfg : AgaveConfig) (reg : Bool) (ptr q : UInt64) (x : Values) : Values :=
  if reg then ((x.1.set 0 q).set 1 0, x.2)
  else
    let m := (x.2.storeWithCfg cfg .b8 ptr q).getD x.2
    (x.1, (m.storeWithCfg cfg .b8 (ptr + 8) 0).getD m)

private theorem install_eq {s : Spec} {st : VmState} {r : Regs} {m : GuestMem} {q : UInt64}
    (hk : s.kind = .div)
    (hp : Pre (vm p sys) s.depth s.len st ((regs st).get 10) ((regs st).get 1) st.mem)
    (ho : Post (vm p sys) s [q, 0] (regs st) st.mem r m) :
    install p.cfg s.regs ((regs st).get 1) q (r,m) = (r,m) := by
  unfold install
  split
  · rename_i hr
    have he := ho.inRegs hr
    simp only [List.cons.injEq] at he
    rw [he.1, he.2.1]
    rfl
  · rename_i hr
    have hfalse := Bool.eq_false_iff.mpr hr
    have hl : s.len = 16 := by rw [Spec.len, hfalse, hk]; rfl
    have ident : ∀ i x, [q, (0 : UInt64)][i]? = some x → 8*i+8 ≤ 16 →
        m.storeWithCfg p.cfg .b8 ((regs st).get 1 + UInt64.ofNat (8*i)) x = some m := by
      intro i x h hx
      apply DeadStoreAndCopyDce.guestMem_storeWithCfg_b8_eq_self_of_writable_load
      · apply (vm p sys).store_some
        exact ho.frame.ok _ (hp.out _ (by omega) (by omega))
      · exact ho.inMem hfalse _ _ h
    have a := ident 0 q rfl (by decide)
    have b := ident 1 0 rfl (by decide)
    simp only [Nat.mul_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at a
    change m.storeWithCfg p.cfg .b8 ((regs st).get 1 + 8) 0 = some m at b
    simp only [a, b, Option.getD_some]

def returnedState (cfg : AgaveConfig) (s : Spec) (fx : Effects) (st : VmState) : VmState :=
  let r := regs st
  let x := install cfg s.regs (r.get 1) (result s r).quot (fx.eval cfg r st.mem)
  leave st (debit s r) x.1 x.2

/-- The chosen state itself, with all registers and the entire memory,
continues the reference execution for any remaining fuel. -/
structure Exact (p : VerifiedProgram) (sys : SyscallHandler) (s : Spec) (st t : VmState) : Prop where
  bounded : debit s (regs st) ≤ s.bound
  run : Reaches p sys st (debit s (regs st)) t
  returned : Returned st t
  balance : t.cu = st.cu - Int64.ofInt (debit s (regs st))
  size : t.regs.size = 11
  output : Post (vm p sys) s [(result s (regs st)).quot, 0] (regs st) st.mem (regs t) t.mem

theorem funded {s : Spec} {st : VmState} {f : Nat}
    (hc : certifyAt p f = some s) (hk : s.kind = .div)
    (he : st.pc = f) (hf : 0 < st.frames.size) (hs : st.regs.size = 11)
    (hp : Pre (vm p sys) s.depth s.len st ((regs st).get 10) ((regs st).get 1) st.mem)
    (h : fits s (regs st)) (hb : Budget st s.bound) :
    Exact p sys s st (returnedState p.cfg s (compileEffects p f s.bound) st) := by
  subst f
  obtain ⟨hok, hw⟩ := result_words hk h
  let pcs := (needs p st.pc).flatMap fun t => (dfs p reach {} ({}, none) t).1.toList
  have pre : Pre (product p sys pcs) s.depth s.len st ((regs st).get 10) ((regs st).get 1) st.mem :=
    ⟨hp.low, hp.high, hp.frames, hp.room, hp.fits, hp.out, hp.apart⟩
  obtain ⟨n, t, r, m, hn, hle, hgo, hx, hpost⟩ :=
    certifyAt_sound (product p sys pcs) hc st (regs st) st.mem pre hok
  rw [hw] at hpost
  have post : Post (vm p sys) s [(result s (regs st)).quot, 0] (regs st) st.mem r m :=
    ⟨⟨hpost.frame.loads, hpost.frame.ok, hpost.frame.own⟩, hpost.inRegs, hpost.inMem⟩
  have fx : (compileEffects p st.pc s.bound).eval p.cfg (regs st) st.mem = ((r,m) : Values) :=
    hgo.2 1 _ (finish hx _ _) s.bound (by omega)
  have e : debit s (regs st) = n+1 := (debit_eq h).trans hn.symm
  unfold returnedState
  dsimp only
  rw [fx, install_eq hk hp post]
  refine ⟨by omega, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, post.of_leave⟩
  rw [e]
  exact return_at hf hs hb hle hgo.1 hx

#trjitt_verify_axioms divq_exact
#trjitt_verify_axioms words_debit
#trjitt_verify_axioms funded


/-! ## The direct call and the source lift -/

/-- Match on the original relocated text, even if a later pass has
rewritten the packed slots. Reuse the verified program when available. -/
def recognize (ir : PackedIrProg) (f : Nat) : Option (VerifiedProgram × Spec) :=
  if ir.rawText.size / 8 + 1 < 2^32 then
    match verifyProgramWithConfig ir.version ir.rawText ir.entryPc ir.cfg with
    | .ok p =>
      match certifyAt p f with
      | some s => if s.kind = .div then some (p,s) else none
      | none => none
    | .error _ => none
  else none

theorem recognize_sound {ir : PackedIrProg} {f : Nat} {s : Spec}
    (h : recognize ir f = some (p,s)) :
    verifyProgramWithConfig ir.version ir.rawText ir.entryPc ir.cfg = .ok p ∧
    ir.rawText.size / 8 + 1 < 2^32 ∧ certifyAt p f = some s ∧ s.kind = .div := by
  unfold recognize at h
  split at h
  · rename_i hsz
    split at h
    · rename_i q hv
      split at h
      · rename_i a ha
        split at h
        · rename_i hk; cases h; exact ⟨hv, hsz, ha, hk⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- Identity of a relocated wrapper and its four helpers. Compare keys by
full equality. Every reachable physical slot contributes, including high
words of LDDW. Only the immediate of an internal call changes, to the
callee's kind. A repeated or unresolved kind declines the fast path. -/
def templateKey (p : VerifiedProgram) (raw : ByteArray) (f : Nat) : Option ByteArray := do
  guard (raw.size = 8 * p.numSlots ∧ p.numSlots < 2^32)
  let fs := needs p f
  guard (fs.length = 5)
  let l := scanOf p fs
  let mut key := ByteArray.empty
  for k in [Kind.div, .divmod, .mul, .shl, .shr] do
    let [(base, s)] := l.filter (fun x => x.2.kind = k) | none
    guard (k ≠ .div ∨ base = f)
    let seen := (dfs p reach {} ({}, none) base).1.toList.mergeSort
    guard (seen.length ≤ reach)
    key := pushWord (pushWord key s.kind.code) seen.length.toUInt64
    for pc in seen do
      let some i := (p.insns[pc]?).join | none
      guard (base ≤ pc ∧ pc + i.slots ≤ p.numSlots)
      key := pushWord key (pc - base).toUInt64
      let w := Sbpf.readU64LE raw (8*pc)
      if let .callImm t := i then
        let some callee := l.lookup t | none
        key := pushWord key ((w &&& (0xffffffff : UInt64)) ||| (callee.kind.code <<< (32 : UInt64)))
      else
        key := pushWord key w
        if i.slots = 2 then key := pushWord key (Sbpf.readU64LE raw (8*(pc+1)))
  return key

/-- The signed meter comparison is at a block boundary where the direct
call is already charged. An unrepresentable debt cannot pass this test. -/
theorem paid {c : VmState} {f : Nat} {r15 : Int64} {bound : Nat}
    (he : r15.toInt = c.cu.toInt - 1) (hb : (bound : Int) ≤ r15.toInt) :
    ¬c.cu ≤ 0 ∧ Budget (enterCall p c f) bound := by
  have ht := c.cu.toInt_lt
  have hlo := r15.le_toInt
  have hhi := r15.toInt_lt
  constructor
  · rw [Int64.le_iff_toInt_le]
    change ¬ c.cu.toInt ≤ (0 : Int)
    omega
  · change (bound : Int) ≤ (c.cu - 1).toInt
    rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl, ← he,
      Int.bmod_eq_of_le (by omega) (by omega)]
    exact hb

#trjitt_verify_axioms paid

/-- The caller has already paid one unit on the native branch. Restoring
the initial debit on the guest side accounts for precisely that one call. -/
theorem direct {ir : PackedIrProg} {s : Spec} {c : VmState} {f : Nat}
    (hc : recognize ir f = some (p,s)) (hi : Fetch p c.pc (.callImm f))
    (hok : CallOk p c f) (hl : ¬c.cu ≤ 0)
    (hs : (enterCall p c f).regs.size = 11)
    (hp : Pre (vm p sys) s.depth s.len (enterCall p c f)
      ((regs (enterCall p c f)).get 10) ((regs (enterCall p c f)).get 1) c.mem)
    (h : fits s (regs (enterCall p c f))) (hb : Budget (enterCall p c f) s.bound) :
    let e := enterCall p c f
    let t := returnedState p.cfg s (compileEffects p f s.bound) e
    let n := debit s (regs e) + 1
    let src := liftVerifiedProgramWithRaw p ir.rawText
    Exact p sys s e t ∧ t.pc = c.pc + 1 ∧ t.frames = c.frames ∧ Reaches p sys c n t ∧
    ∀ fuel, packedSemantics.runFuel src sys (fuel + n) c = packedSemantics.runFuel src sys fuel t := by
  obtain ⟨hv, hsz, hcert, hk⟩ := recognize_sound hc
  have hf : 0 < (enterCall p c f).frames.size := by simp [enterCall]
  have hx := funded hcert hk rfl hf hs hp h hb
  have hr := Reaches.cons (step_call hi hl hok) hx.run
  refine ⟨hx, ?_, ?_, hr, fun fuel => ?_⟩
  · rw [hx.returned.pc]; simp [enterCall]
  · rw [hx.returned.frames]; simp [enterCall]
  · rw [verifyProgramWithConfig_liftWithRaw_eq_sbpf _ _ _ _ _ hv hsz,
        verifyProgramWithConfig_liftWithRaw_eq_sbpf _ _ _ _ _ hv hsz]
    exact hr fuel

#trjitt_verify_axioms direct

/-! ## Actual x86 instruction, including the nonzero-high case -/
section Hardware
open ZellicX86 ZellicX86.Decode Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

/-- After moving lo into RAX and hi into RDX, the register ABI divides
by R8 and the pointer ABI by R9. -/
def divisorReg (reg : Bool) : X64Reg := if reg then r8 else r9

theorem div_bytes (reg : Bool) :
    div64 (divisorReg reg) = [0x49#8, 0xf7#8, if reg then 0xf0#8 else 0xf1#8] := by
  cases reg <;> decide

private theorem joined (lo hi : UInt64) :
    ((hi.toBitVec ++ lo.toBitVec).setWidth (2 * 64)).toNat = nat2 lo hi := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt lo.toBitVec.isLt, Nat.add_comm]
  exact Nat.mod_eq_of_lt (nat2_lt lo hi)

/-- One instruction in ZellicX86. The high-word comparison both rules out
a zero divisor and proves that the full quotient fits. -/
theorem hardware (prof : Profile) (x : State) (reg : Bool) (lo hi d : UInt64)
    (htf : x.cpu.rflags.tf = false)
    (ha : x.cpu.gpr.get rax = lo.toBitVec) (hh : x.cpu.gpr.get rdx = hi.toBitVec)
    (hd : x.cpu.gpr.get (divisorReg reg) = d.toBitVec) (h : hi < d)
    (hc : BytesAt prof.feat x x.cpu.rip (div64 (divisorReg reg))) :
    ExecSteps prof 1 x (fun y =>
      StateAt x y (x.cpu.rip.add 3)
        ((x.cpu.gpr.set rax (divq lo hi d).quot.toBitVec).set rdx (divq lo hi d).rem.toBitVec)) := by
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_div64 prof.feat f _) ?_
  have hn : d.toBitVec ≠ 0 := fun hz => (divq_exact lo hi d h).1 (UInt64.toBitVec_inj.mp hz)
  have hb : ¬ 2 ^ 64 ≤ nat2 lo hi / d.toBitVec.toNat :=
    Nat.not_le.mpr (divq_exact lo hi d h).2.1
  trjitt_x86_req
  simp only [show (⟨0, by omega⟩ : ZellicX86.Reg) = rax from rfl,
             show (⟨2, by omega⟩ : ZellicX86.Reg) = rdx from rfl,
             setWidth_64_self, ha, hh, hd, hn, ↓reduceIte, joined, hb]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  simp only [show (0 : ZellicX86.Reg) = rax from rfl, show (2 : ZellicX86.Reg) = rdx from rfl,
             show (⟨0, by omega⟩ : ZellicX86.Reg) = rax from rfl,
             show (⟨2, by omega⟩ : ZellicX86.Reg) = rdx from rfl,
             setWidth_64_self, ha, hh, hd, joined]
  rfl

#trjitt_verify_axioms div_bytes
#trjitt_verify_axioms hardware
end Hardware

end Trjitt.Backend.X64FundedUdiv128
