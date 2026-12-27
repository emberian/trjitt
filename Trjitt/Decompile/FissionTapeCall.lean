import Trjitt.Decompile.FissionTapeVars

/-!
# Callees the tape re-runs

The tape names a function of the program by its entry and re-runs it on the values of its registers
and of the cells it reads (`replay`). When the checker has followed the function's code (`calleeOk`),
the call in the program does what the re-run does: same result, same cells, same units, and nothing
else of the caller's memory changes (`callee_sound`).
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn Shape rgnData setRgn)
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## Code that does not return -/

theorem rstep_inv {P : Prog} {c : CallSpec} {iv : Array UInt64} {r : RSt} {o : RSt ⊕ RSt} (h : rstep P c iv r = some o) :
    r.pc < P.p.numSlots ∧ ∃ i, P.p.insns[r.pc]! = some i ∧ rexec P c iv r i = some o := by
  unfold rstep at h
  split at h
  · cases h
  · rename_i hlt
    split at h
    · cases h
    · rename_i i hi; exact ⟨Nat.lt_of_not_le hlt, i, hi, h⟩

/-- Where a run that entered `m` at depth `n` is. -/
def Inside (m : Std.HashSet Nat) (n : Nat) (r : RSt) : Prop :=
  (r.frames.size = n ∧ m.contains r.pc = true) ∨ (n < r.frames.size ∧ m.contains r.frames[n]!.returnPc = true)

theorem rexec_flow {P : Prog} {c : CallSpec} {iv : Array UInt64} {r r' : RSt} {i : Insn} (h : rexec P c iv r i = some (.inl r')) :
    (r'.frames = r.frames ∧ ∃ l, flowOf r.pc i = some l ∧ r'.pc ∈ l) ∨
    (∃ f, r'.frames = r.frames.push f ∧ f.returnPc = r.pc + 1 ∧ flowOf r.pc i = some [r.pc + 1]) ∨
    (0 < r.frames.size ∧ r'.frames = r.frames.pop ∧ r'.pc = r.frames.back!.returnPc ∧ flowOf r.pc i = none) := by
  have store : ∀ {va w v t}, rstore P c r va w v = some t → t.frames = r.frames := fun {va w v t} h => by
    unfold rstore at h
    split at h
    · cases h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h
  cases i with
  | callImm tgt =>
    simp only [rexec] at h
    split at h
    · cases h
    · cases h
      exact .inr (.inl ⟨_, rfl, rfl, rfl⟩)
  | exit =>
    simp only [rexec] at h
    split at h
    · rename_i hf
      cases h
      exact .inr (.inr ⟨hf, rfl, rfl, rfl⟩)
    · split at h <;> cases h
  | callSyscall _ => cases h
  | callReg _ => cases h
  | stx w d r2 off =>
    simp only [rexec, Option.map_eq_some_iff, Sum.inl.injEq] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact .inl ⟨(by have := store ht; exact this), _, rfl, by simp [RSt.go]⟩
  | stImm w d off imm =>
    simp only [rexec, Option.map_eq_some_iff, Sum.inl.injEq] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact .inl ⟨(by have := store ht; exact this), _, rfl, by simp [RSt.go]⟩
  | endian _ _ => cases h; exact .inl ⟨rfl, _, rfl, by simp [RSt.go]⟩
  | lddw _ _ => cases h; exact .inl ⟨rfl, _, rfl, by simp [RSt.go]⟩
  | ja _ => cases h; exact .inl ⟨rfl, _, rfl, by simp [RSt.go]⟩
  | jcc64Imm _ _ _ _ => simp only [rexec] at h; split at h <;> cases h; exact .inl ⟨rfl, _, rfl, by simp only [RSt.go]; split <;> simp⟩
  | jcc64Reg _ _ _ _ => cases h; exact .inl ⟨rfl, _, rfl, by simp only [RSt.go]; split <;> simp⟩
  | jcc32Imm _ _ _ _ => cases h; exact .inl ⟨rfl, _, rfl, by simp only [RSt.go]; split <;> simp⟩
  | jcc32Reg _ _ _ _ => cases h; exact .inl ⟨rfl, _, rfl, by simp only [RSt.go]; split <;> simp⟩
  | _ =>
    simp only [rexec, Option.map_eq_some_iff, Sum.inl.injEq] at h
    obtain ⟨t, -, rfl⟩ := h
    exact .inl ⟨rfl, _, rfl, by simp [RSt.go]⟩

theorem noReturn_spec {p : VerifiedProgram} {pc : Nat} (h : noReturn p pc = true) :
    ∃ m : Std.HashSet Nat, m.contains pc = true ∧ ∀ k, m.contains k = true → ∃ l, flow p k = some l ∧ ∀ q ∈ l, m.contains q = true := by
  unfold noReturn at h
  generalize reachPcs p 4000 [pc] (({} : Std.HashSet Nat).insert pc) = m at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨m, h.1, fun k hk => ?_⟩
  have := h.2 k (by simpa using hk)
  split at this
  · cases this
  · rename_i l hl
    exact ⟨l, hl, fun q hq => by simpa using (List.all_eq_true.mp this) q hq⟩

theorem inside_step {P : Prog} {c : CallSpec} {iv : Array UInt64} {m : Std.HashSet Nat}
    (hm : ∀ k, m.contains k = true → ∃ l, flow P.p k = some l ∧ ∀ q ∈ l, m.contains q = true) {n : Nat} {r : RSt} (h : Inside m n r) :
    (∀ t, rstep P c iv r ≠ some (.inr t)) ∧ ∀ r', rstep P c iv r = some (.inl r') → Inside m n r' := by
  constructor
  · intro t ht
    obtain ⟨hlt, i, hi, hx⟩ := rstep_inv ht
    cases i <;> simp only [rexec, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, Option.some.injEq] at hx
    · split at hx <;> cases hx
    · split at hx <;> cases hx
    · split at hx
      · cases hx
      · rename_i hf
        rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
        · obtain ⟨l, hl, -⟩ := hm _ h2
          unfold flow at hl
          rw [if_neg (by omega)] at hl
          simp only [hi, flowOf] at hl
          cases hl
        · omega
  · intro r' hr
    obtain ⟨hlt, i, hi, hx⟩ := rstep_inv hr
    have hflow : flow P.p r.pc = flowOf r.pc i := by
      unfold flow
      rw [if_neg (by omega)]
      simp only [hi]
    rcases rexec_flow hx with ⟨e1, l, e2, e3⟩ | ⟨f, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨l', hl, hq⟩ := hm _ h2
        rw [hflow, e2] at hl
        cases hl
        exact .inl ⟨by rw [e1]; exact h1, hq _ e3⟩
      · exact .inr (by rw [e1]; exact ⟨h1, h2⟩)
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨l', hl, hq⟩ := hm _ h2
        rw [hflow, e3] at hl
        cases hl
        refine .inr ⟨by rw [e1]; simp; omega, ?_⟩
        rw [e1, Sym.push_get!, if_neg (by omega), if_pos h1.symm, e2]
        exact hq _ (by simp)
      · refine .inr ⟨by rw [e1]; simp; omega, ?_⟩
        rw [e1, Sym.push_get!, if_pos h1]
        exact h2
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨l', hl, -⟩ := hm _ h2
        rw [hflow, e3] at hl
        cases hl
      · by_cases hn : r.frames.size = n + 1
        · refine .inl ⟨by rw [e1]; simp [hn], ?_⟩
          rw [e2]
          have : r.frames.back! = r.frames[n]! := by simp [Array.back!, hn]
          rw [this]
          exact h2
        · refine .inr ⟨by rw [e1]; simp; omega, ?_⟩
          rw [e1, Sym.pop_get! _ _ (by omega)]
          exact h2

theorem inside_run {P : Prog} {c : CallSpec} {iv : Array UInt64} {m : Std.HashSet Nat}
    (hm : ∀ k, m.contains k = true → ∃ l, flow P.p k = some l ∧ ∀ q ∈ l, m.contains q = true) {n : Nat} : ∀ (fuel k : Nat) (r : RSt),
    Inside m n r → rrun P c iv fuel k r = none := by
  intro fuel
  induction fuel with
  | zero => intro k r _; rfl
  | succ fuel ih =>
    intro k r h
    obtain ⟨h1, h2⟩ := inside_step (c := c) (iv := iv) hm h
    unfold rrun
    split
    · rfl
    · rename_i t ht; exact absurd ht (h1 t)
    · rename_i t ht; exact ih _ _ (h2 t ht)

/-- A run that is where nothing returns comes to nothing. -/
theorem noReturn_run {P : Prog} {c : CallSpec} {iv : Array UInt64} {r : RSt} (h : noReturn P.p r.pc = true) (fuel k : Nat) :
    rrun P c iv fuel k r = none := by
  obtain ⟨m, h1, h2⟩ := noReturn_spec h
  exact inside_run h2 fuel k r (.inl ⟨rfl, h1⟩)

/-! ## The callee's frames -/

theorem stackVa_inj {cfg : AgaveConfig} {a b : Nat} (h : stackVa cfg a = stackVa cfg b) : a = b := by
  unfold stackVa at h
  split at h
  · generalize cfg.stackFrameSize = f at h
    rcases Nat.eq_zero_or_pos f with rfl | hf
    · simpa using h
    · have ha := Nat.div_add_mod a f
      have hb := Nat.div_add_mod b f
      have ma := Nat.mod_lt a hf
      have mb := Nat.mod_lt b hf
      have e : a / f * 2 * f + a % f = b / f * 2 * f + b % f := by omega
      have d := congrArg (· / f) e
      simp only [Nat.mul_comm _ f, Nat.mul_add_div hf, Nat.div_eq_of_lt ma, Nat.div_eq_of_lt mb, Nat.add_zero] at d
      have q : a / f = b / f := by omega
      rw [q] at ha e
      have : a % f = b % f := by omega
      rw [this] at ha
      exact ha.symm.trans hb
  · omega

theorem ownRead_spec {own : Std.HashMap Nat UInt8} : ∀ (n a : Nat) (l : List UInt8), ownRead own a n = some l →
    l.length = n ∧ ∀ i, i < n → own[a + i]? = some (l.getD i 0) := by
  intro n
  induction n with
  | zero => intro a l h; cases h; exact ⟨rfl, fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    intro a l h
    simp only [ownRead] at h
    split at h
    · rename_i b l' h1 h2
      cases h
      obtain ⟨g1, g2⟩ := ih _ _ h2
      refine ⟨by simp [g1], fun i hi => ?_⟩
      cases i with
      | zero => simpa using h1
      | succ i => have := g2 i (by omega); rw [show a + (i + 1) = a + 1 + i by omega, this]; rfl
    · cases h

theorem ownRead_of {own : Std.HashMap Nat UInt8} : ∀ (n a : Nat) (b : Nat → UInt8), (∀ i, i < n → own[a + i]? = some (b i)) →
    ∃ l, ownRead own a n = some l ∧ l.length = n ∧ ∀ i, i < n → l.getD i 0 = b i := by
  intro n
  induction n with
  | zero => intro a b _; exact ⟨[], rfl, rfl, fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    intro a b h
    obtain ⟨l, h1, h2, h3⟩ := ih (a + 1) (fun i => b (i + 1)) fun i hi => by
      have := h (i + 1) (by omega); rwa [show a + (i + 1) = a + 1 + i by omega] at this
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    refine ⟨b 0 :: l, by simp only [ownRead, h0, h1], by simp [h2], fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i => exact h3 i (by omega)

theorem ownWrite_get {own : Std.HashMap Nat UInt8} {a : Nat} {v : UInt64} : ∀ (n k : Nat),
    (ownWrite own a v n)[k]? = if a ≤ k ∧ k < a + n then some (byteOf v (k - a)) else own[k]? := by
  intro n
  induction n with
  | zero => intro k; rw [if_neg (by omega)]; rfl
  | succ n ih =>
    intro k
    rw [ownWrite, Std.HashMap.getElem?_insert, ih]
    by_cases e : a + n = k
    · subst e
      rw [if_pos (by simp), if_pos (by omega)]
      congr 2
      omega
    · rw [if_neg (by simpa using e)]
      by_cases h : a ≤ k ∧ k < a + n
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]

theorem leWord_is {l : List UInt8} {n : Nat} (hn : n ≤ 8) (hl : l.length = n) : WordIs (leWord l) (fun i => l.getD i 0) n := by
  intro i hi
  unfold leWord
  rw [readM_is _ _ _ i hi, if_pos (show i < MemWidth.b8.bytes.toNat from hi)]
  simp only [Nat.zero_add]
  split
  · rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem cellIdx_spec {l : Array (UInt64 × MemWidth)} {va : UInt64} {w : MemWidth} {i : Nat} (h : cellIdx l va w = some i) :
    i < l.size ∧ l[i]! = (va, w) := by
  unfold cellIdx at h
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩

/-! ## The re-run and the program -/

def AVIs (a : AV) (x y : UInt64) : Prop :=
  match a with
  | .undef => True
  | .defd => y = x
  | .const v => x = v ∧ y = v

theorem AVIs.eq {a : AV} {x y : UInt64} (h : AVIs a x y) (hu : a ≠ .undef) : y = x := by
  cases a with
  | undef => exact absurd rfl hu
  | defd => exact h
  | const v => exact h.2.trans h.1.symm

/-- The place `q` is among `S`, where no more is known of it than `q` says. -/
def Within (S : Stand → Prop) (q : Stand) : Prop := ∃ B, S (q.1, q.2.1, B) ∧ q.2.2.le B = true

theorem AVIs.weaken {a b : AV} {x y : UInt64} (h : AVIs a x y) (hle : a.le b = true) : AVIs b x y := by
  unfold AV.le at hle
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hle
  rcases hle with (rfl | rfl) | ⟨rfl, hu⟩
  · trivial
  · exact h
  · exact h.eq hu

theorem leAll_spec {α : Type} {le : α → α → Bool} : ∀ {l m : List α}, leAll le l m = true → l.length = m.length ∧
    ∀ i d, i < l.length → le (l.getD i d) (m.getD i d) = true
  | [], [], _ => ⟨rfl, fun _ _ h => by simp at h⟩
  | a :: l, b :: m, h => by
    simp only [leAll, Bool.and_eq_true] at h
    obtain ⟨e, g⟩ := leAll_spec h.2
    refine ⟨by simp [e], fun i d hi => ?_⟩
    cases i with
    | zero => exact h.1
    | succ i => simpa using g i d (by simpa using hi)
  | [], _ :: _, h => by simp [leAll] at h
  | _ :: _, [], h => by simp [leAll] at h

/-- Where a cell of the caller is. -/
def CellIn (C : CalleeEnv) (q : UInt64 × MemWidth) (r : Rgn) (o : Nat) : Prop := cellAt C q = some (r, o)

/-- What the call was made from: the machine `sm`, just before, with all that was checked. -/
structure CallOk (C : CalleeEnv) (S : Stand → Prop) (iv : Array UInt64) (sm : VmState) (f0 : CallFrame) : Prop where
  fok : FOk C.F
  shape : Shaped C.F sm.mem
  depth : sm.frames.size = C.depth
  closed : ∀ d pc A, S (d, pc, A) → ∃ l, succs C d pc A = some l ∧ ∀ q ∈ l, Within S q
  outs : ∀ i, i < C.spec.outs.size → ∃ r o, cellAt C C.spec.outs[i]! = some (r, o) ∧
    Sym.loadRegion C.F.cx C.spec.outs[i]!.1 C.spec.outs[i]!.2.bytes = some (r, o) ∧
    Sym.storeRegion C.F.cx C.spec.outs[i]!.1 C.spec.outs[i]!.2.bytes = some (r, o) ∧ (r = .stack → o + C.spec.outs[i]!.2.bytes.toNat ≤ C.own)
  ins : ∀ i, i < C.spec.ins.size → ∃ r o, cellAt C (C.spec.ins[i]!.1, C.spec.ins[i]!.2.1) = some (r, o) ∧
    Sym.loadRegion C.F.cx C.spec.ins[i]!.1 C.spec.ins[i]!.2.1.bytes = some (r, o) ∧ (r = .stack → o + C.spec.ins[i]!.2.1.bytes.toNat ≤ C.own) ∧
    WordIs (iv.getD i 0) (fun j => bytesOf sm.mem r (o + j)) C.spec.ins[i]!.2.1.bytes.toNat
  apart : ∀ i j, i < C.spec.outs.size → j < C.spec.outs.size → i ≠ j → cellsApart C C.spec.outs[i]! C.spec.outs[j]! = true
  inout : ∀ i j, i < C.spec.ins.size → j < C.spec.outs.size →
    (C.spec.ins[i]!.1, C.spec.ins[i]!.2.1) = C.spec.outs[j]! ∨ cellsApart C (C.spec.ins[i]!.1, C.spec.ins[i]!.2.1) C.spec.outs[j]! = true
  known : ∀ i v, C.ins.getD i (.v 0) = .k v → iv.getD i 0 = v

/-- A frame of the re-run, its counterpart in the program, and what is known of both. -/
structure FrameOk (q : Ret) (f g : CallFrame) : Prop where
  ret : g.returnPc = f.returnPc
  pc : f.returnPc = q.pc
  r6 : AVIs q.r6 f.savedR6 g.savedR6
  r7 : AVIs q.r7 f.savedR7 g.savedR7
  r8 : AVIs q.r8 f.savedR8 g.savedR8
  r9 : AVIs q.r9 f.savedR9 g.savedR9
  r10 : AVIs q.r10 f.savedR10 g.savedR10

theorem FrameOk.weaken {p q : Ret} {f g : CallFrame} (h : FrameOk p f g) (hle : p.le q = true) : FrameOk q f g := by
  unfold Ret.le at hle
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
  obtain ⟨⟨⟨⟨⟨e, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hle
  exact ⟨h.ret, h.pc.trans e, h.r6.weaken h6, h.r7.weaken h7, h.r8.weaken h8, h.r9.weaken h9, h.r10.weaken h10⟩

structure CRel (C : CalleeEnv) (S : Stand → Prop) (iv : Array UInt64) (sm : VmState) (f0 : CallFrame) (A : Abs) (r : RSt) (s : VmState) : Prop where
  pc : s.pc = r.pc
  rn : r.regs.size = 11
  sn : s.regs.size = 11
  an : A.r.length = 11
  regs : ∀ i, i < 11 → AVIs (A.r.getD i .undef) r.regs[i]! s.regs[i]!
  stand : Within S (r.frames.size, r.pc, A)
  nframes : s.frames.size = C.depth + 1 + r.frames.size
  outer : ∀ i, i < C.depth → s.frames[i]! = sm.frames[i]!
  mine : s.frames[C.depth]! = f0
  calls : A.k.length = r.frames.size
  frames : ∀ k, k < r.frames.size → FrameOk (A.k.getD (r.frames.size - 1 - k) default) r.frames[k]! s.frames[C.depth + 1 + k]!
  shape : Shaped C.F s.mem
  consts : ∀ q ∈ A.c, q.1.toNat + 8 ≤ 0x300000000 ∧ ∃ l, ownRead r.own q.1.toNat 8 = some l ∧ leWord l = q.2
  own : ∀ n b, r.own[n]? = some b → ∃ o, n = stackVa C.F.P.p.cfg o ∧ C.own ≤ o ∧ bytesOf s.mem .stack o = b ∧ o < C.F.f.stack
  outn : r.out.size = C.spec.outs.size
  outs : ∀ i v, i < C.spec.outs.size → r.out[i]! = some v → ∀ g o, cellAt C C.spec.outs[i]! = some (g, o) →
    WordIs v (fun j => bytesOf s.mem g (o + j)) C.spec.outs[i]!.2.bytes.toNat
  same : ∀ g j, (g = .stack ∧ C.own ≤ j) ∨ (∃ i o, i < C.spec.outs.size ∧ r.out[i]! ≠ none ∧ cellAt C C.spec.outs[i]! = some (g, o) ∧ o ≤ j ∧
      j < o + C.spec.outs[i]!.2.bytes.toNat) ∨ bytesOf s.mem g j = bytesOf sm.mem g j
  rd : s.returnData = sm.returnData ∧ s.returnProgramId = sm.returnProgramId

section
variable {C : CalleeEnv} {S : Stand → Prop} {iv : Array UInt64} {sm : VmState} {f0 : CallFrame} {A : Abs} {r : RSt} {s : VmState}

/-- The two runs, with what `S` says of where they are. -/
theorem CRel.within (h : CRel C S iv sm f0 A r s) : ∃ B, S (r.frames.size, r.pc, B) ∧ CRel C S iv sm f0 B r s := by
  obtain ⟨B, hB, hle⟩ := h.stand
  have hle' : A.le B = true := hle
  unfold Abs.le at hle'
  simp only [Bool.and_eq_true, List.all_eq_true] at hle'
  obtain ⟨⟨hr, hk⟩, hc⟩ := hle'
  obtain ⟨r1, r2⟩ := leAll_spec hr
  obtain ⟨k1, k2⟩ := leAll_spec hk
  have refl : B.le B = true := by
    have av : ∀ a : AV, a.le a = true := fun a => by simp [AV.le]
    have rt : ∀ q : Ret, q.le q = true := fun q => by simp [Ret.le, av]
    have ls : ∀ {α : Type} {le : α → α → Bool}, (∀ a, le a a = true) → ∀ l, leAll le l l = true := fun {α le} g l => by
      induction l with
      | nil => rfl
      | cons a l ih => simp [leAll, g, ih]
    simp [Abs.le, ls av, ls rt]
  exact ⟨B, hB, { h with
    an := r1 ▸ h.an
    regs := fun i hi => (h.regs i hi).weaken (r2 i _ (by rw [h.an]; exact hi))
    stand := ⟨B, hB, refl⟩
    calls := k1 ▸ h.calls
    frames := fun k hk => (h.frames k hk).weaken (k2 _ _ (by rw [h.calls]; omega))
    consts := fun q hq => h.consts q (by simpa using hc q hq) }⟩

theorem CRel.reg (h : CRel C S iv sm f0 A r s) (x : Reg) : AVIs (A.reg x) (r.reg x) (s.getReg x) := by
  unfold Abs.reg RSt.reg VmState.getReg
  by_cases hx : x.toNat < 11
  · exact h.regs _ hx
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.an]; omega)]; trivial

theorem list_set_getD (l : List AV) (i j : Nat) (x : AV) (h : j < l.length) : (l.set i x).getD j .undef = if i = j then x else l.getD j .undef := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : i = j
  · subst e; simp [h]
  · simp [e]

/-- A step that sets one register. -/
theorem CRel.set (h : CRel C S iv sm f0 A r s) (x : Reg) {a : AV} {v u : UInt64} (hv : AVIs a v u) {pc : Nat}
    (hs : Within S (r.frames.size, pc, A.set x a)) :
    CRel C S iv sm f0 (A.set x a) ((r.set x v).go pc) { s with cu := s.cu - 1, regs := s.regs.set! x.toNat u, pc := pc } where
  pc := rfl
  rn := by simp [RSt.go, RSt.set, h.rn]
  sn := by simp [h.sn]
  an := by simp [Abs.set, h.an]
  regs := fun i hi => by
    simp only [Abs.set, RSt.go, RSt.set]
    rw [list_set_getD _ _ _ _ (by rw [h.an]; exact hi), set!_get! _ _ _ _ (by rw [h.rn]; exact hi), set!_get! _ _ _ _ (by rw [h.sn]; exact hi)]
    split
    · exact hv
    · exact h.regs i hi
  stand := hs
  nframes := h.nframes
  outer := h.outer
  mine := h.mine
  frames := h.frames
  calls := h.calls
  shape := h.shape
  consts := h.consts
  own := h.own
  outn := h.outn
  outs := h.outs
  same := h.same
  rd := h.rd

theorem CRel.jump (h : CRel C S iv sm f0 A r s) {pc : Nat} (hs : Within S (r.frames.size, pc, A)) :
    CRel C S iv sm f0 A (r.go pc) { s with cu := s.cu - 1, pc := pc } :=
  { h with pc := rfl, stand := hs }

theorem cellIdx_none {l : Array (UInt64 × MemWidth)} {va : UInt64} {w : MemWidth} (h : cellIdx l va w = none) {i : Nat} (hi : i < l.size) :
    l[i]! ≠ (va, w) := by
  unfold cellIdx at h
  have := List.find?_eq_none.mp h i (List.mem_range.mpr hi)
  simpa using this

theorem cellsApart_spec {p q : UInt64 × MemWidth} (h : cellsApart C p q = true) {g g' : Rgn} {o o' : Nat} (hp : cellAt C p = some (g, o))
    (hq : cellAt C q = some (g', o')) : g ≠ g' ∨ o + p.2.bytes.toNat ≤ o' ∨ o' + q.2.bytes.toNat ≤ o := by
  unfold cellsApart at h
  rw [hp, hq] at h
  exact of_decide_eq_true h

/-- An input the callee has not overwritten holds what it held. -/
theorem CRel.in_bytes (hC : CallOk C S iv sm f0) (h : CRel C S iv sm f0 A r s) {i : Nat} (hi : i < C.spec.ins.size)
    (hn : ∀ k, k < C.spec.outs.size → C.spec.outs[k]! = (C.spec.ins[i]!.1, C.spec.ins[i]!.2.1) → r.out[k]! = none) {g : Rgn} {o : Nat}
    (hg : cellAt C (C.spec.ins[i]!.1, C.spec.ins[i]!.2.1) = some (g, o)) (hst : g = .stack → o + C.spec.ins[i]!.2.1.bytes.toNat ≤ C.own)
    {j : Nat} (hj : j < C.spec.ins[i]!.2.1.bytes.toNat) : bytesOf s.mem g (o + j) = bytesOf sm.mem g (o + j) := by
  rcases h.same g (o + j) with ⟨e, h1⟩ | ⟨k, o', hk, hw, hc, h1, h2⟩ | e
  · have := hst e; omega
  · rcases hC.inout i k hi hk with e | e
    · exact absurd (hn k hk e.symm) hw
    · rcases cellsApart_spec e hg hc with q | q | q
      · exact absurd rfl q
      · (try simp only at q); omega
      · (try simp only at q); omega
  · exact e

theorem ownAt_spec {va : UInt64} {w : MemWidth} {o : Nat} (h : ownAt C va w = some o) :
    Sym.loadRegion C.F.cx va w.bytes = some (.stack, o) ∧ Sym.storeRegion C.F.cx va w.bytes = some (.stack, o) ∧ C.own ≤ o ∧
      ∀ i, i < w.bytes.toNat → va.toNat + i = stackVa C.F.P.p.cfg (o + i) := by
  unfold ownAt at h
  split at h
  · rename_i o1 o2 h1 h2
    split at h
    · rename_i hc
      cases h
      obtain ⟨rfl, h3, h4⟩ := hc
      exact ⟨h1, h2, h3, fun i hi => by simpa using List.all_eq_true.mp h4 i (List.mem_range.mpr hi)⟩
    · cases h
  · cases h

/-- Bytes that lie one after the other for the guest, each at a place of the stack that a store found, are one piece
of the stack, which a load finds. -/
theorem ownAt_of (hF : FOk C.F) {va : UInt64} {w : MemWidth} (h : ∀ i, i < w.bytes.toNat → ∃ o, va.toNat + i = stackVa C.F.P.p.cfg o ∧ C.own ≤ o ∧ o < C.F.f.stack) :
    (ownAt C va w).isSome = true := by
  have hw := (width_pos w).1
  have hcfg := cfg_eq hF
  have hst : C.F.cx.stack = ⟨0x200000000, C.F.f.stack⟩ := by rw [hF.cx]; rfl
  obtain ⟨o0, e0, l0, s0⟩ := h 0 hw
  rw [Nat.add_zero] at e0
  -- where byte `i` is
  have each : ∀ i, i < w.bytes.toNat → va.toNat + i = stackVa C.F.P.p.cfg (o0 + i) ∧ o0 + i < C.F.f.stack ∧
      (C.F.P.p.cfg.enableStackFrameGaps = true → 0 < C.F.P.p.cfg.stackFrameSize → o0 % C.F.P.p.cfg.stackFrameSize + i < C.F.P.p.cfg.stackFrameSize) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨by rw [Nat.add_zero, Nat.add_zero]; exact e0, s0, fun _ hf => by rw [Nat.add_zero]; exact Nat.mod_lt _ hf⟩
    | succ i ih =>
      intro hi
      obtain ⟨a1, a2, a3⟩ := ih (by omega)
      obtain ⟨o, b1, -, b3⟩ := h (i + 1) hi
      by_cases hg : C.F.P.p.cfg.enableStackFrameGaps = true ∧ 0 < C.F.P.p.cfg.stackFrameSize
      · have a3 := a3 hg.1 hg.2
        obtain ⟨hg1, hf⟩ := hg
        unfold stackVa at a1 b1 e0 ⊢
        simp only [hg1, if_true] at a1 b1 e0 ⊢
        generalize C.F.P.p.cfg.stackFrameSize = f at *
        have q0 := Nat.div_add_mod o0 f
        have m1 := Nat.mod_lt o hf
        have q1 := Nat.div_add_mod o f
        have hin : o0 % f + (i + 1) < f := by
          rcases Nat.lt_or_ge (o0 % f + (i + 1)) f with g | g
          · exact g
          · exfalso
            have e : o / f * 2 * f + o % f = (o0 / f * 2 + 1) * f := by rw [Nat.add_mul, Nat.one_mul]; omega
            have d := congrArg (· / f) e
            simp only [Nat.mul_div_cancel _ hf] at d
            rw [Nat.mul_comm, Nat.mul_add_div hf, Nat.div_eq_of_lt m1] at d
            omega
        have dv : (o0 + (i + 1)) / f = o0 / f := by
          rw [← q0, Nat.add_assoc, Nat.mul_add_div hf, Nat.div_eq_of_lt hin, Nat.mul_add_div hf, Nat.div_eq_of_lt (Nat.mod_lt o0 hf)]
        have md : (o0 + (i + 1)) % f = o0 % f + (i + 1) := by
          have := Nat.div_add_mod (o0 + (i + 1)) f
          rw [dv] at this
          omega
        have eo : va.toNat + (i + 1) = 0x200000000 + ((o0 + (i + 1)) / f * 2 * f + (o0 + (i + 1)) % f) := by rw [dv, md]; omega
        refine ⟨eo, ?_, fun _ _ => hin⟩
        have : o = o0 + (i + 1) := stackVa_inj (cfg := { textVaddr := 0, maxCallDepth := 0, stackFrameSize := f, enableStackFrameGaps := true }) (by
          unfold stackVa; simp only [if_true]; omega)
        omega
      · have lin : ∀ x, stackVa C.F.P.p.cfg x = 0x200000000 + x := fun x => by
          unfold stackVa
          split
          · rename_i g1
            have : C.F.P.p.cfg.stackFrameSize = 0 := Nat.eq_zero_of_not_pos fun q => hg ⟨g1, q⟩
            rw [this]; simp
          · rfl
        rw [lin] at a1 b1 ⊢
        exact ⟨by omega, by omega, fun g1 g2 => absurd ⟨g1, g2⟩ hg⟩
  obtain ⟨z1, z2, z3⟩ := each (w.bytes.toNat - 1) (by omega)
  have hva : (0x200000000 : UInt64).toNat ≤ va.toNat := by
    rw [e0]; unfold stackVa; show 0x200000000 ≤ _; exact Nat.le_add_right _ _
  have hge : va ≥ 0x200000000 := UInt64.le_iff_toNat_le.mpr hva
  have hsub : (va - 0x200000000).toNat = va.toNat - 0x200000000 := UInt64.toNat_sub_of_le _ _ hge
  have hfit : o0 + w.bytes.toNat ≤ C.F.f.stack := by omega
  have both : Sym.loadRegion C.F.cx va w.bytes = some (.stack, o0) ∧ Sym.storeRegion C.F.cx va w.bytes = some (.stack, o0) := by
    unfold Sym.loadRegion Sym.storeRegion Sym.readRegion Sym.writeRegion
    rw [hcfg, hst]
    by_cases hg : C.F.P.p.cfg.enableStackFrameGaps = true
    · have hoff : Shape.offsetOfGapped ⟨0x200000000, C.F.f.stack⟩ C.F.P.p.cfg.stackFrameSize va w.bytes = some o0 := by
        unfold Shape.offsetOfGapped
        by_cases hf : C.F.P.p.cfg.stackFrameSize = 0
        · rw [if_pos (by simp [hf])]
          unfold Shape.offsetOf
          dsimp only
          rw [if_pos hge, hsub]
          have : va.toNat - 0x200000000 = o0 := by rw [e0]; unfold stackVa; rw [hf]; simp
          rw [this, if_pos hfit]
        · have hf' : 0 < C.F.P.p.cfg.stackFrameSize := Nat.pos_of_ne_zero hf
          have z3 := z3 hg hf'
          rw [if_neg (by simp [hf])]
          dsimp only
          rw [if_pos hge, hsub]
          have e1 : va.toNat - 0x200000000 = C.F.P.p.cfg.stackFrameSize * (o0 / C.F.P.p.cfg.stackFrameSize * 2) + o0 % C.F.P.p.cfg.stackFrameSize := by
            rw [e0]; unfold stackVa; rw [if_pos hg, Nat.mul_comm (o0 / _ * 2)]; omega
          have m0 := Nat.mod_lt o0 hf'
          rw [e1, Nat.mul_add_div hf', Nat.div_eq_of_lt m0, Nat.add_zero, Nat.mul_add_mod, Nat.mod_mod]
          rw [if_neg (by simp; omega), Nat.mul_div_cancel _ (by decide : 0 < 2), Nat.mul_comm, Nat.div_add_mod, if_pos hfit]
      simp only [hg, Bool.not_true, Bool.false_eq_true, if_false, hoff, and_self]
    · have hg' : C.F.P.p.cfg.enableStackFrameGaps = false := by simpa using hg
      have hoff : Shape.sliceOffset ⟨0x200000000, C.F.f.stack⟩ C.F.P.p.cfg va w.bytes = some o0 := by
        unfold Shape.sliceOffset
        rw [hg']
        simp only [Bool.false_and, Bool.false_eq_true, if_false]
        unfold Shape.offsetOf
        dsimp only
        rw [if_pos hge, hsub]
        have : va.toNat - 0x200000000 = o0 := by rw [e0]; unfold stackVa; rw [hg']; simp
        rw [this, if_pos hfit]
      simp only [hg', Bool.not_false, if_true, hoff, and_self]
  unfold ownAt
  rw [both.1, both.2]
  dsimp only
  rw [if_pos ⟨rfl, l0, List.all_eq_true.mpr fun i hi => by simpa using (each i (List.mem_range.mp hi)).1⟩]
  rfl

theorem lookup_mem' {l : List (UInt64 × UInt64)} {a v : UInt64} (h : l.lookup a = some v) : (a, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons q l ih =>
    obtain ⟨b, u⟩ := q
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      cases h
      have : a = b := by simpa using e
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem CRel.load (hC : CallOk C S iv sm f0) (h : CRel C S iv sm f0 A r s) {va : UInt64} {w : MemWidth} {a : AV} {v : UInt64}
    (ha : absLoad C A va w = some (some a)) (hv : rload C.F.P C.spec iv r va w = some v) :
    ∃ u, s.mem.loadWithCfg C.F.P.p.cfg w va = some u ∧ AVIs a v u := by
  obtain ⟨ρ, σ, hG⟩ := h.shape.rel hC.fok h.sn
  have load : ∀ {g o}, Sym.loadRegion C.F.cx va w.bytes = some (g, o) → s.mem.loadWithCfg C.F.P.p.cfg w va = some (readInput (rgnData s.mem g) w o) :=
    fun hl => by have := (Sym.load_dispatch hG hl).1; rwa [cfg_eq hC.fok] at this
  have hw8 := (width_pos w).2
  unfold absLoad at ha
  unfold rload at hv
  cases hp : ownPlace C.F.P C.spec va w with
  | none => rw [hp] at ha; cases ha
  | some b =>
    rw [hp] at ha hv
    cases b with
    | true =>
      dsimp only at ha hv
      split at ha
      · rename_i ho
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ho
        obtain ⟨h1, -, h3, h4⟩ := ownAt_spec ho
        rw [Option.map_eq_some_iff] at hv
        obtain ⟨l, hl, rfl⟩ := hv
        obtain ⟨g1, g2⟩ := ownRead_spec _ _ _ hl
        have he : readInput (rgnData s.mem .stack) w o = leWord l := by
          refine (readInput_is _ _ _).eq fun i hi => ?_
          rw [leWord_is hw8 g1 i hi]
          split
          · rename_i hiw
            obtain ⟨o', e1, -, e3, -⟩ := h.own _ _ (g2 i hiw)
            rw [h4 i hiw] at e1
            rw [← stackVa_inj e1] at e3
            exact e3.symm
          · rfl
        refine ⟨_, load h1, ?_⟩
        rw [he]
        cases ha
        split
        · rename_i e
          subst e
          split
          · rename_i x hx
            obtain ⟨-, l', q1, q2⟩ := h.consts _ (lookup_mem' hx)
            have hl' : ownRead r.own va.toNat 8 = some l := hl
            rw [hl'] at q1
            cases q1
            exact ⟨q2, q2⟩
          · rfl
        · rfl
      · cases ha
    | false =>
      dsimp only at ha hv
      split at hv
      · rename_i h2
        -- a cell of the caller
        have fromIn : ∀ j, cellIdx (C.spec.ins.map fun q => (q.1, q.2.1)) va w = some j →
            (∀ k, k < C.spec.outs.size → C.spec.outs[k]! = (va, w) → r.out[k]! = none) →
            s.mem.loadWithCfg C.F.P.p.cfg w va = some (iv.getD j 0) := fun j hj hn => by
          obtain ⟨q1, q2⟩ := cellIdx_spec hj
          simp only [Array.size_map] at q1
          have q3 : (C.spec.ins[j]!.1, C.spec.ins[j]!.2.1) = (va, w) := by
            rw [← q2, getElem!_pos (C.spec.ins.map fun q => (q.1, q.2.1)) j (by simpa using q1), Array.getElem_map, getElem!_pos C.spec.ins j q1]
          obtain ⟨g, o, g1, g2, g3, g4⟩ := hC.ins j q1
          have hb := fun i (hi : i < _) => h.in_bytes hC q1 (fun k hk e => hn k hk (e.trans q3)) g1 g3 (j := i) hi
          have e1 : C.spec.ins[j]!.1 = va := congrArg Prod.fst q3
          have e2 : C.spec.ins[j]!.2.1 = w := congrArg Prod.snd q3
          rw [e1, e2] at g2
          rw [e2] at g3 g4 hb
          rw [load g2]
          congr 1
          refine (readInput_is _ _ _).eq fun i hi => ?_
          rw [g4 i hi]
          split
          · rename_i hiw; exact (hb i hiw).symm
          · rfl
        split at hv
        · rename_i i hi
          obtain ⟨q1, q2⟩ := cellIdx_spec hi
          have ha' : a = .defd := by
            rw [if_neg (by rw [hi]; simp)] at ha
            cases ha; rfl
          subst ha'
          have hoe : r.out.getD i none = r.out[i]! := by
            rw [getElem!_pos _ _ (by rw [h.outn]; exact q1), Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [h.outn]; exact q1)]; rfl
          rw [hoe] at hv
          split at hv
          · rename_i x hx
            cases hv
            obtain ⟨g, o, g1, g2, -, -⟩ := hC.outs i q1
            have := h.outs i v q1 hx g o g1
            rw [q2] at g2 this
            exact ⟨_, load g2, (readInput_is _ _ _).eq this⟩
          · rename_i hx
            rw [Option.map_eq_some_iff] at hv
            obtain ⟨j, hj, rfl⟩ := hv
            refine ⟨_, fromIn j hj fun k hk e => ?_, rfl⟩
            by_cases hki : k = i
            · subst hki; exact hx
            · have := hC.apart k i hk q1 hki
              rw [e, q2] at this
              obtain ⟨g, o, g1, -, -, -⟩ := hC.outs i q1
              rw [q2] at g1
              have := cellsApart_spec this g1 g1
              have hwp := (width_pos w).1
              rcases this with q | q | q
              · exact absurd rfl q
              · (try simp only at q); omega
              · (try simp only at q); omega
        · rename_i hno
          rw [Option.map_eq_some_iff] at hv
          obtain ⟨j, hj, rfl⟩ := hv
          have hl := fromIn j hj fun k hk e => absurd e (cellIdx_none hno hk)
          rw [if_pos ⟨h2, hno⟩, hj] at ha
          cases ha
          refine ⟨_, hl, ?_⟩
          split
          · rename_i x hx; have := hC.known j x hx; exact ⟨this, this⟩
          · rfl
      · rename_i h2
        have ha' : a = .defd := by
          rw [if_neg (fun q => h2 q.1)] at ha
          cases ha; rfl
        subst ha'
        change (if roBase C.F.P ≤ va ∧ (va - roBase C.F.P).toNat + w.bytes.toNat ≤ C.F.P.ro.size then
          some (readInput C.F.P.ro w (va - roBase C.F.P).toNat) else none) = some v at hv
        split at hv
        · rename_i hc
          cases hv
          have hlt : va.toNat < 0x200000000 := by
            have : ¬ (0x200000000 : UInt64).toNat ≤ va.toNat := fun q => h2 (UInt64.le_iff_toNat_le.mpr q)
            change ¬ 8589934592 ≤ _ at this
            omega
          refine ⟨_, load (region_ro hC.fok w hc.1 hc.2 hlt), ?_⟩
          rw [show rgnData s.mem .rodata = C.F.P.ro from h.shape.ro]
          rfl
        · cases hv

theorem roomOk_spec (h : roomOk C = true) : C.F.f.stack ≤ 2 ^ 30 ∧ C.own + 65536 ≤ C.F.f.stack ∧ C.spec.ownLo.toNat = stackVa C.F.P.p.cfg C.own ∧
    (C.F.P.p.cfg.enableStackFrameGaps = false ∨ (0 < C.F.P.p.cfg.stackFrameSize ∧ C.own % C.F.P.p.cfg.stackFrameSize = 0)) := by
  unfold roomOk at h
  simpa [and_assoc] using h

/-- With room for them on the stack, all the callee's own places are found by the machine. -/
theorem ownAt_any (hF : FOk C.F) (hr : roomOk C = true) {va : UInt64} {w : MemWidth} (hp : ownPlace C.F.P C.spec va w = some true) :
    (ownAt C va w).isSome = true ∧ va.toNat + 8 ≤ 0x300000000 := by
  obtain ⟨r1, r2, r3, r4⟩ := roomOk_spec hr
  have hw := width_pos w
  unfold ownPlace at hp
  split at hp
  · rename_i hc
    obtain ⟨c1, -⟩ := hc
    split at hp
    · rename_i hc
      obtain ⟨c2, c3⟩ := hc
      rw [UInt64.toNat_sub_of_le _ _ c1] at c2
      have c1 := UInt64.le_iff_toNat_le.mp c1
      unfold stackVa at r3
      by_cases hg : C.F.P.p.cfg.enableStackFrameGaps = true
      · rw [if_pos hg] at r3
        obtain ⟨f0, f1⟩ := r4.resolve_left (by rw [hg]; decide)
        obtain ⟨d1, d2⟩ := c3.resolve_left (by rw [hg]; decide)
        have at' : ∀ o, stackVa C.F.P.p.cfg o = 0x200000000 + (o / C.F.P.p.cfg.stackFrameSize * 2 * C.F.P.p.cfg.stackFrameSize + o % C.F.P.p.cfg.stackFrameSize) :=
          fun o => by unfold stackVa; rw [if_pos hg]
        generalize C.F.P.p.cfg.stackFrameSize = f at *
        have m0 : C.own = C.own / f * f := by have := Nat.div_add_mod C.own f; rw [f1, Nat.mul_comm] at this; omega
        rw [f1, Nat.mul_assoc, Nat.mul_comm 2 f, ← Nat.mul_assoc] at r3
        generalize C.own / f = m at *
        have hx := Nat.div_add_mod (va.toNat - 0x200000000) f
        have hxl := Nat.mod_lt (va.toNat - 0x200000000) f0
        generalize (va.toNat - 0x200000000) % f = x at *
        obtain ⟨k, hk⟩ : ∃ k, (va.toNat - 0x200000000) / f = 2 * k := ⟨(va.toNat - 0x200000000) / f / 2, by omega⟩
        rw [hk, Nat.mul_comm f, Nat.mul_assoc] at hx
        have mk : m * f ≤ k * f := by
          rcases Nat.lt_or_ge k m with g | g
          · have := Nat.mul_le_mul_right f (show k + 1 ≤ m from g)
            rw [Nat.add_mul, Nat.one_mul] at this
            omega
          · exact Nat.mul_le_mul_right f g
        refine ⟨ownAt_of hF fun i hi => ⟨k * f + (x + i), ?_, by omega, by omega⟩, by omega⟩
        rw [at', Nat.mul_comm k f, Nat.mul_add_div f0, Nat.div_eq_of_lt (by omega : x + i < f), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : x + i < f),
          Nat.add_zero, Nat.mul_assoc, Nat.mul_comm k, Nat.mul_assoc, Nat.mul_comm f k]
        omega
      · rw [if_neg hg] at r3
        refine ⟨ownAt_of hF fun i hi => ⟨va.toNat - 0x200000000 + i, ?_, by omega, by omega⟩, by omega⟩
        unfold stackVa
        rw [if_neg hg]
        omega
    · cases hp
  · cases hp

/-- A load the re-run answers at an address that is not known, the program answers the same. -/
theorem CRel.loadAny (hC : CallOk C S iv sm f0) (h : CRel C S iv sm f0 A r s) {va : UInt64} {w : MemWidth} {v : UInt64}
    (hv : rload C.F.P C.spec iv r va w = some v) : s.mem.loadWithCfg C.F.P.p.cfg w va = some v := by
  have h' : CRel C S iv sm f0 A r s := h
  have hs : ∃ a, absLoad C A va w = some (some a) := by
    unfold absLoad
    have hv0 := hv
    unfold rload at hv0
    cases hp : ownPlace C.F.P C.spec va w with
    | none => rw [hp] at hv0; cases hv0
    | some b =>
      rw [hp] at hv0
      cases b with
      | true =>
        dsimp only at hv0 ⊢
        rw [Option.map_eq_some_iff] at hv0
        obtain ⟨l, hl, -⟩ := hv0
        obtain ⟨-, g2⟩ := ownRead_spec _ _ _ hl
        rw [if_pos (ownAt_of hC.fok fun i hi => by obtain ⟨o, e1, e2, -, e4⟩ := h.own _ _ (g2 i hi); exact ⟨o, e1, e2, e4⟩)]
        exact ⟨_, rfl⟩
      | false =>
        dsimp only at hv0 ⊢
        split
        · rename_i hc
          rw [if_pos hc.1, hc.2] at hv0
          dsimp only at hv0
          rw [Option.map_eq_some_iff] at hv0
          obtain ⟨j, hj, -⟩ := hv0
          rw [hj]
          exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := hs
  obtain ⟨u, k1, k2⟩ := h.load hC ha hv
  rw [k1]
  cases a with
  | undef => exact absurd ha (by
      unfold absLoad
      split
      · simp
      · split
        · split
          · split <;> simp
          · simp
        · simp
      · split
        · split
          · simp
          · split <;> simp
        · simp)
  | defd => rw [show u = v from k2]
  | const x => rw [k2.1, k2.2]

theorem overlaps_false {va vb : UInt64} {n : Nat} (h : overlaps va n vb = false) : vb.toNat + 8 ≤ va.toNat ∨ va.toNat + n ≤ vb.toNat := by
  unfold overlaps at h
  simp only [decide_eq_false_iff_not] at h
  omega

theorem CRel.storeOut (hC : CallOk C S iv sm f0) (h : CRel C S iv sm f0 A r s) {i : Nat} (q1 : i < C.spec.outs.size) {w : MemWidth}
    (q2 : C.spec.outs[i]!.2 = w) {g : Rgn} {o : Nat} (g1 : cellAt C C.spec.outs[i]! = some (g, o))
    (g4 : g = .stack → o + w.bytes.toNat ≤ C.own) {m' : GuestMem} (e2 : Shaped C.F m') {u x : UInt64}
    (e3 : ∀ g' j, bytesOf m' g' j = if g' = g ∧ o ≤ j ∧ j < o + w.bytes.toNat then byteOf u (j - o) else bytesOf s.mem g' j)
    (hx : WordIs x (byteOf u) w.bytes.toNat) {pc : Nat} (hs : Within S (r.frames.size, pc, A)) :
    CRel C S iv sm f0 A (({ r with out := r.out.set! i (some x) } : RSt).go pc) { s with cu := s.cu - 1, mem := m', pc := pc } := by
  have outget : ∀ k, k < C.spec.outs.size → (r.out.set! i (some x))[k]! = if i = k then some x else r.out[k]! := fun k hk => by
    simp only [getElem!_def, Array.set!, Array.getElem?_setIfInBounds]
    by_cases e : i = k
    · subst e; simp [h.outn, q1]
    · simp [e]
  have far : ∀ k, k < C.spec.outs.size → k ≠ i → ∀ g' o', cellAt C C.spec.outs[k]! = some (g', o') →
      g' ≠ g ∨ o' + C.spec.outs[k]!.2.bytes.toNat ≤ o ∨ o + w.bytes.toNat ≤ o' := fun k hk hki g' o' hg' => by
    have := cellsApart_spec (hC.apart k i hk q1 hki) hg' g1
    rwa [q2] at this
  exact {
    pc := rfl, rn := h.rn, sn := h.sn, an := h.an, regs := h.regs, stand := hs, nframes := h.nframes, outer := h.outer, rd := h.rd
    mine := h.mine, frames := h.frames, calls := h.calls, shape := e2, consts := h.consts
    outn := by simp [RSt.go, h.outn]
    own := fun n b hb => by
      obtain ⟨o', k1, k2, k3, k4⟩ := h.own n b hb
      refine ⟨o', k1, k2, ?_, k4⟩
      show bytesOf m' _ _ = _
      rw [e3, if_neg]
      · exact k3
      · rintro ⟨e, j1, j2⟩
        have := g4 e.symm
        omega
    outs := fun k y hk hy g' o' hg' => by
      have hy : (r.out.set! i (some x))[k]! = some y := hy
      rw [outget k hk] at hy
      show WordIs y (fun j => bytesOf m' g' (o' + j)) _
      by_cases e : i = k
      · subst e
        rw [if_pos rfl] at hy
        cases hy
        rw [g1] at hg'
        cases hg'
        rw [q2]
        intro j hj
        rw [hx j hj]
        split
        · rename_i hjw
          dsimp only
          rw [e3, if_pos ⟨rfl, by omega, by omega⟩]
          congr 1
          omega
        · rfl
      · rw [if_neg e] at hy
        have := h.outs k y hk hy g' o' hg'
        have hf := far k hk (fun q => e q.symm) g' o' hg'
        intro j hj
        rw [this j hj]
        split
        · rename_i hjw
          dsimp only
          rw [e3, if_neg]
          rintro ⟨e, j1, j2⟩
          rcases hf with q | q | q
          · exact q e
          · omega
          · omega
        · rfl
    same := fun g' j => by
      show _ ∨ (∃ k o', k < C.spec.outs.size ∧ (r.out.set! i (some x))[k]! ≠ none ∧ _) ∨ bytesOf m' g' j = _
      rw [e3]
      split
      · rename_i hc
        refine .inr (.inl ⟨i, o, q1, ?_, by rw [hc.1]; exact g1, hc.2.1, by rw [q2]; exact hc.2.2⟩)
        rw [outget i q1, if_pos rfl]
        simp
      · rcases h.same g' j with k | ⟨k, o', k1, k2, k3⟩ | k
        · exact .inl k
        · refine .inr (.inl ⟨k, o', k1, ?_, k3⟩)
          rw [outget k k1]
          split
          · simp
          · exact k2
        · exact .inr (.inr k) }

theorem CRel.store (hC : CallOk C S iv sm f0) (h : CRel C S iv sm f0 A r s) {va : UInt64} {w : MemWidth} {a : AV} {v u : UInt64} {A' : Abs}
    {r' : RSt} (ha : absStore C A va w a = some (some A')) (hv : rstore C.F.P C.spec r va w v = some r') (hvu : AVIs a v u) (hu : a ≠ .undef)
    {pc : Nat} (hs : Within S (r.frames.size, pc, A')) :
    ∃ m', s.mem.storeWithCfg C.F.P.p.cfg w va u = some m' ∧
      CRel C S iv sm f0 A' (r'.go pc) { s with cu := s.cu - 1, mem := m', pc := pc } := by
  obtain rfl : u = v := hvu.eq hu
  obtain ⟨ρ, σ, hG⟩ := h.shape.rel hC.fok h.sn
  have hw := width_pos w
  have stored : ∀ {g o}, Sym.storeRegion C.F.cx va w.bytes = some (g, o) →
      ∃ m', s.mem.storeWithCfg C.F.P.p.cfg w va u = some m' ∧ Shaped C.F m' ∧
        (∀ g' j, bytesOf m' g' j = if g' = g ∧ o ≤ j ∧ j < o + w.bytes.toNat then byteOf u (j - o) else bytesOf s.mem g' j) ∧
        o + w.bytes.toNat ≤ Rgn.size C.F g := fun {g o} hl => by
    obtain ⟨hro, hst, hfit⟩ := Sym.store_dispatch hG (v := u) hl
    rw [cfg_eq hC.fok] at hst
    rw [shape_size hC.fok] at hfit
    have hne := rgn_ne_ext hfit hw.1
    have hsz : (rgnData s.mem g).size = Rgn.size C.F g := by
      cases g with
      | stack => exact h.shape.stackN
      | heap => exact h.shape.heapN
      | input => exact h.shape.inputN
      | rodata => exact absurd rfl hro
      | ext i => exact absurd rfl (hne i)
    refine ⟨_, hst, h.shape.set hne hro (by simp [writeBytesLE_size]), fun g' j => ?_, hfit⟩
    rw [bytesOf_set hne hro]
    by_cases e : g' = g
    · subst e
      simp only [if_true, true_and]
      rw [Sym.writeBytesLE_get! _ _ _ _ _ (by rw [hsz]; exact hfit)]
      split
      · exact selByte_eq _ _ (by omega)
      · rfl
    · simp [e]
  unfold absStore at ha
  unfold rstore at hv
  cases hp : ownPlace C.F.P C.spec va w with
  | none => rw [hp] at ha; cases ha
  | some b =>
    rw [hp] at ha hv
    cases b with
    | true =>
      dsimp only at ha hv
      cases hv
      split at ha
      · rename_i hc
        obtain ⟨ho, hva⟩ := hc
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ho
        obtain ⟨-, h2, h3, h4⟩ := ownAt_spec ho
        obtain ⟨m', e1, e2, e3, e4⟩ := stored h2
        cases ha
        refine ⟨m', e1, ?_⟩
        exact {
          pc := rfl, rn := h.rn, sn := h.sn, an := h.an, regs := h.regs, stand := hs, nframes := h.nframes, outer := h.outer, rd := h.rd
          mine := h.mine, frames := h.frames, calls := h.calls, shape := e2, outn := h.outn
          consts := by
            have old : ∀ q ∈ A.c.filter (fun q => !overlaps va w.bytes.toNat q.1), q.1.toNat + 8 ≤ 0x300000000 ∧
                ∃ l, ownRead (ownWrite r.own va.toNat u w.bytes.toNat) q.1.toNat 8 = some l ∧ leWord l = q.2 := fun q hq => by
              rw [List.mem_filter] at hq
              obtain ⟨g1, l, g2, g3⟩ := h.consts q hq.1
              have hov := overlaps_false (by simpa using hq.2)
              obtain ⟨g4, g5⟩ := ownRead_spec _ _ _ g2
              obtain ⟨l', k1, k2, k3⟩ := ownRead_of (own := ownWrite r.own va.toNat u w.bytes.toNat) 8 q.1.toNat (fun i => l.getD i 0) fun i hi => by
                rw [ownWrite_get, if_neg (by omega)]; exact g5 i hi
              refine ⟨g1, l', k1, ?_⟩
              rw [← g3]
              exact (leWord_is (Nat.le_refl 8) k2).eq fun i hi => by rw [leWord_is (Nat.le_refl 8) g4 i hi, if_pos hi, if_pos hi]; exact (k3 i hi).symm
            intro q hq
            simp only at hq
            split at hq
            · rename_i x _
              split at hq
              · rcases List.mem_cons.mp hq with rfl | hq
                · obtain ⟨l', k1, k2, k3⟩ := ownRead_of (own := ownWrite r.own va.toNat u 8) 8 va.toNat (byteOf u) fun i hi => by
                    rw [ownWrite_get, if_pos (by omega)]; congr 2; omega
                  refine ⟨hva, l', k1, ?_⟩
                  have hx : u = x := hvu.2
                  rw [← hx]
                  exact word_ext fun i hi => by rw [leWord_is (Nat.le_refl 8) k2 i hi, if_pos hi]; exact k3 i hi
                · exact old q hq
              · exact old q hq
            · exact old q hq
          own := fun n b hb => by
            simp only [RSt.go] at hb
            rw [ownWrite_get] at hb
            split at hb
            · rename_i hn
              cases hb
              have := h4 (n - va.toNat) (by omega)
              have e4 : o + w.bytes.toNat ≤ C.F.f.stack := e4
              refine ⟨o + (n - va.toNat), by omega, by omega, ?_, by omega⟩
              show bytesOf m' _ _ = _
              rw [e3, if_pos ⟨rfl, by omega, by omega⟩]
              congr 1
              omega
            · rename_i hn
              obtain ⟨o', k1, k2, k3, k4⟩ := h.own n b hb
              refine ⟨o', k1, k2, ?_, k4⟩
              show bytesOf m' _ _ = _
              rw [e3, if_neg]
              · exact k3
              · rintro ⟨-, j1, j2⟩
                have := h4 (o' - o) (by omega)
                rw [show o + (o' - o) = o' by omega, ← k1] at this
                omega
          outs := fun i x hi hx g o' hg => by
            have := h.outs i x hi hx g o' hg
            obtain ⟨g1, o1, k1, -, -, k4⟩ := hC.outs i hi
            rw [hg] at k1
            cases k1
            intro j hj
            rw [this j hj]
            split
            · rename_i hjw
              show _ = bytesOf m' _ _
              rw [e3, if_neg]
              rintro ⟨e, j1, j2⟩
              have := k4 e
              omega
            · rfl
          same := fun g j => by
            show _ ∨ _ ∨ bytesOf m' g j = _
            rw [e3]
            split
            · rename_i hc; exact .inl ⟨hc.1, by omega⟩
            · exact h.same g j }
      · cases ha
    | false =>
      dsimp only at ha hv
      cases ha
      split at hv
      · rename_i i hi
        cases hv
        obtain ⟨q1, q2⟩ := cellIdx_spec hi
        obtain ⟨g, o, g1, -, g3, g4⟩ := hC.outs i q1
        rw [q2] at g3 g4
        obtain ⟨m', e1, e2, e3, e4⟩ := stored g3
        refine ⟨m', e1, h.storeOut hC q1 (by rw [q2]) g1 g4 e2 e3 (fun j hj => ?_) hs⟩
        rw [readM_is _ _ _ j hj]
        simp only [Nat.zero_add]
      · cases hv

/-! ## One instruction of the callee -/

theorem Within.recall {q : Nat × Nat} {A : Abs} (h : Within S (q.1, q.2, { A with c := [] })) (c : List (UInt64 × UInt64)) : Within S (q.1, q.2, { A with c := c }) := by
  obtain ⟨B, hB, hle⟩ := h
  refine ⟨B, hB, ?_⟩
  unfold Abs.le at hle ⊢
  simp only [Bool.and_eq_true] at hle ⊢
  refine ⟨hle.1, List.all_eq_true.mpr fun e he => ?_⟩
  have := List.all_eq_true.mp hle.2 e he
  simp at this

/-- A store at an address that is not known, where every place of the callee is one of the machine's. -/
theorem CRel.storeAny (hC : CallOk C S iv sm f0) (h : CRel C S iv sm f0 A r s) (hr : roomOk C = true) {va : UInt64} {w : MemWidth} {v : UInt64}
    {r' : RSt} (hv : rstore C.F.P C.spec r va w v = some r') {pc : Nat} (hs : Within S (r.frames.size, pc, { A with c := [] })) :
    ∃ m' A', s.mem.storeWithCfg C.F.P.p.cfg w va v = some m' ∧ CRel C S iv sm f0 A' (r'.go pc) { s with cu := s.cu - 1, mem := m', pc := pc } := by
  have : ∃ c, absStore C A va w .defd = some (some { A with c := c }) := by
    unfold absStore
    unfold rstore at hv
    cases hp : ownPlace C.F.P C.spec va w with
    | none => rw [hp] at hv; cases hv
    | some b =>
      cases b with
      | true =>
        dsimp only
        rw [if_pos (ownAt_any hC.fok hr hp)]
        exact ⟨_, rfl⟩
      | false => exact ⟨A.c, rfl⟩
  obtain ⟨c, ha⟩ := this
  obtain ⟨m', k1, k2⟩ := h.store hC ha hv (show AVIs .defd v v from rfl) (by simp) (Within.recall (q := (r.frames.size, pc)) hs c)
  exact ⟨m', _, k1, k2⟩

theorem absAlu_sound {ver : Version} {w32 imm : Bool} {op : AluOp} {a b c : AV} {x x' y y' v : UInt64}
    (h : absAlu ver w32 imm op a b = some (some c)) (ha : AVIs a x x') (hb : AVIs b y y')
    (hv : (if w32 then evalAlu32 ver op imm x y else evalAlu64 ver op imm x y) = some v) :
    ∃ u, (if w32 then evalAlu32 ver op imm x' y' else evalAlu64 ver op imm x' y') = some u ∧ AVIs c v u := by
  unfold absAlu at h
  split at h
  · split at h
    · rename_i hf
      cases h
      obtain ⟨u, hu⟩ := neverFaults_sound (ver := ver) (imm := imm) (x := x') (y := y') hf
      exact ⟨u, hu, trivial⟩
    · cases h
  · rename_i hbu
    rw [not_or] at hbu
    obtain ⟨hbu, hau⟩ := hbu
    obtain rfl := hb.eq hbu
    split at h
    · rename_i hm
      obtain ⟨rfl, rfl⟩ := hm
      cases h
      simp only [Bool.false_eq_true, if_false, evalAlu64, Option.some.injEq] at hv ⊢
      subst hv
      exact ⟨_, rfl, hb⟩
    · rename_i hm
      have same : (if w32 then evalAlu32 ver op imm x' y' else evalAlu64 ver op imm x' y') = some v := by
        by_cases hmov : op = .mov
        · subst hmov
          have hw : w32 = true := by
            cases w32
            · exact absurd ⟨rfl, rfl⟩ hm
            · rfl
          subst hw
          exact hv
        · have : a ≠ .undef := fun e => hau ⟨hmov, e⟩
          rw [ha.eq this]
          exact hv
      refine ⟨v, same, ?_⟩
      split at h
      · rename_i p q
        obtain ⟨rfl, rfl⟩ := ha
        obtain ⟨rfl, -⟩ := hb
        rw [hv] at h
        cases h
        exact ⟨rfl, rfl⟩
      · cases h; rfl

theorem goOn_some {d pc : Nat} {x : Reg} {a : Option (Option AV)} {l : List Stand} (h : goOn d pc A x a = some l) :
    a = some none ∨ ∃ v, a = some (some v) ∧ l = [(d, pc, A.set x v)] := by
  unfold goOn at h
  split at h
  · cases h
  · exact .inl rfl
  · cases h; exact .inr ⟨_, rfl, rfl⟩

theorem absAlu_none {ver : Version} {w32 imm : Bool} {op : AluOp} {a b : AV} {x x' y y' v : UInt64}
    (h : absAlu ver w32 imm op a b = some none) (ha : AVIs a x x') (hb : AVIs b y y') :
    (if w32 then evalAlu32 ver op imm x y else evalAlu64 ver op imm x y) ≠ some v := by
  intro hv
  unfold absAlu at h
  split at h
  · split at h <;> cases h
  · split at h
    · cases h
    · split at h
      · obtain ⟨rfl, rfl⟩ := ha
        obtain ⟨rfl, -⟩ := hb
        rw [hv] at h
        cases h
      · cases h

theorem absBr_sound {d pc : Nat} {w32 : Bool} {c : JmpCond} {a b : AV} {off : Int16} {l : List Stand} {x x' y y' : UInt64}
    (h : absBr d pc A w32 c a b off = some l) (ha : AVIs a x x') (hb : AVIs b y y') :
    (if w32 then evalJcc32 c x' y' else evalJcc64 c x' y') = (if w32 then evalJcc32 c x y else evalJcc64 c x y) ∧
      (d, (if (if w32 then evalJcc32 c x y else evalJcc64 c x y) then jumpTargetPc pc off else pc + 1), A) ∈ l := by
  unfold absBr at h
  split at h
  · cases h
  · cases h
  · cases h
    obtain ⟨rfl, rfl⟩ := ha
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨rfl, by simp⟩
  · rename_i hu1 hu2 _
    cases h
    have ea : x' = x := ha.eq fun e => hu1 e
    have eb : y' = y := hb.eq fun e => hu2 e
    subst ea; subst eb
    refine ⟨rfl, ?_⟩
    generalize (if w32 then evalJcc32 c x' y' else evalJcc64 c x' y') = t
    cases t <;> simp

theorem CRel.call (hC : CallOk C S iv sm f0) (h : CRel C S iv sm f0 A r s) {sys : SyscallHandler} (hpos : ¬ s.cu ≤ 0) {r' : RSt} {tgt : Nat}
    (hlt : s.pc < C.F.P.p.numSlots) (hi : C.F.P.p.insns[s.pc]! = some (.callImm tgt)) (hx : rexec C.F.P C.spec iv r (.callImm tgt) = some (.inl r'))
    {l : List Stand} (hl : succsOf C r.frames.size r.pc A (.callImm tgt) = some l) (hS : ∀ q ∈ l, Within S q)
    (hn : noReturn C.F.P.p r.pc = false) (hn' : noReturn C.F.P.p r'.pc = false) :
    ∃ A' s', stepInsn C.F.P.p sys s = .cont s' ∧ CRel C S iv sm f0 A' r' s' ∧ s'.cu = s.cu - 1 := by
  simp only [rexec] at hx
  split at hx
  · cases hx
  · rename_i hc
    simp only [not_or] at hc
    obtain ⟨c1, c2, -⟩ := hc
    cases hx
    simp only at hn'
    simp only [succsOf, hn, hn', Bool.or_false, Bool.false_eq_true, if_false] at hl
    have h10 := h.reg 10
    split at hl
    · rename_i f hf
      rw [hf] at h10
      obtain ⟨e1, e2⟩ := h10
      split at hl
      · rename_i hd
        cases hl
        have s1 := hS _ List.mem_cons_self
        have R : ∀ x : Reg, x.toNat < 11 → AVIs (A.reg x) (r.reg x) (s.getReg x) := fun x _ => h.reg x
        let bump := callFrameBump C.F.P.p.version C.F.P.p.cfg
        refine ⟨A.enter (f + bump) (r.pc + 1), { s with
          cu := s.cu - 1, regs := s.regs.set! 10 (s.getReg 10 + bump), pc := tgt
          frames := s.frames.push ⟨s.getReg 6, s.getReg 7, s.getReg 8, s.getReg 9, s.getReg 10, s.pc + 1⟩ }, ?_, ?_, rfl⟩
        · rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hlt), hi]
          have g1 : ¬ (decide (tgt ≥ C.F.P.p.numSlots) || C.F.P.p.insns[tgt]!.isNone) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; exact ⟨c1, c2⟩
          have g2 : ¬ s.frames.size + 1 ≥ C.F.P.p.cfg.maxCallDepth := by rw [h.nframes]; omega
          simp only [g1, if_false, g2]
          rfl
        · exact {
            pc := rfl
            rd := h.rd
            rn := by simp [RSt.set, h.rn]
            sn := by simp [h.sn]
            an := rfl
            regs := fun i hi' => by
              show AVIs ((Abs.enter A (f + bump) (r.pc + 1)).r.getD i .undef) (r.regs.set! 10 (r.reg 10 + bump))[i]! (s.regs.set! 10 (s.getReg 10 + bump))[i]!
              rw [set!_get! _ _ _ _ (by rw [h.rn]; exact hi'), set!_get! _ _ _ _ (by rw [h.sn]; exact hi')]
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · trivial
              · exact h.reg 1
              · exact h.reg 2
              · exact h.reg 3
              · exact h.reg 4
              · exact h.reg 5
              · trivial
              · trivial
              · trivial
              · trivial
              · exact ⟨by simp [e1], by simp [e2]⟩
            stand := by
              show Within S ((r.frames.push _).size, tgt, _)
              rw [Array.size_push]
              exact s1
            nframes := by simp [h.nframes]; omega
            outer := fun i hi' => by
              show (s.frames.push _)[i]! = _
              rw [Sym.push_get!, if_pos (by rw [h.nframes]; omega)]
              exact h.outer i hi'
            mine := by
              show (s.frames.push _)[C.depth]! = _
              rw [Sym.push_get!, if_pos (by rw [h.nframes]; omega)]
              exact h.mine
            calls := by show (_ :: A.k).length = (r.frames.push _).size; simp [h.calls]
            frames := fun k hk => by
              have hk : k < r.frames.size + 1 := by simpa using hk
              show FrameOk ((_ :: A.k).getD ((r.frames.push _).size - 1 - k) default) (r.frames.push _)[k]! (s.frames.push _)[C.depth + 1 + k]!
              rw [Sym.push_get!, Sym.push_get!, h.nframes, Array.size_push]
              by_cases e : k < r.frames.size
              · rw [if_pos e, if_pos (by omega), show r.frames.size + 1 - 1 - k = (r.frames.size - 1 - k) + 1 by omega, List.getD_cons_succ]; exact h.frames k e
              · obtain rfl : k = r.frames.size := by omega
                rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos (by omega), show r.frames.size + 1 - 1 - r.frames.size = 0 by omega, List.getD_cons_zero]
                exact ⟨by rw [h.pc], rfl, h.reg 6, h.reg 7, h.reg 8, h.reg 9, h.reg 10⟩
            shape := h.shape, consts := h.consts, own := h.own, outn := h.outn, outs := h.outs, same := h.same }
      · cases hl
    · cases hl

theorem retRegs_get {α : Type} [Inhabited α] (rs : Array α) (a b c d e : α) (h : rs.size = 11) {i : Nat} (hi : i < 11) :
    (retRegs rs a b c d e)[i]! = if i = 6 then a else if i = 7 then b else if i = 8 then c else if i = 9 then d else if i = 10 then e else rs[i]! := by
  unfold retRegs
  simp only [getElem!_def, Array.set!, Array.getElem?_setIfInBounds, Array.size_setIfInBounds, h]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem retRegs_vals {α : Type} [Inhabited α] (rs : Array α) (a b c d e : α) (h : rs.size = 11) :
    (retRegs rs a b c d e)[0]! = rs[0]! ∧ (retRegs rs a b c d e)[6]! = a ∧ (retRegs rs a b c d e)[7]! = b ∧
      (retRegs rs a b c d e)[8]! = c ∧ (retRegs rs a b c d e)[9]! = d ∧ (retRegs rs a b c d e)[10]! = e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [retRegs_get rs a b c d e h (by omega)] <;> simp

theorem retRegs_low {α : Type} [Inhabited α] (rs : Array α) (a b c d e : α) (h : rs.size = 11) {i : Nat} (hi : i < 6) : (retRegs rs a b c d e)[i]! = rs[i]! := by
  rw [retRegs_get rs a b c d e h (by omega)]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem CRel.ret (hC : CallOk C S iv sm f0) (h : CRel C S iv sm f0 A r s) {sys : SyscallHandler} (hpos : ¬ s.cu ≤ 0) {r' : RSt}
    (hlt : s.pc < C.F.P.p.numSlots) (hi : C.F.P.p.insns[s.pc]! = some .exit) (hx : rexec C.F.P C.spec iv r .exit = some (.inl r')) 
    {l : List Stand} (hl : succsOf C r.frames.size r.pc A .exit = some l) (hS : ∀ q ∈ l, Within S q) :
    ∃ A' s', stepInsn C.F.P.p sys s = .cont s' ∧ CRel C S iv sm f0 A' r' s' ∧ s'.cu = s.cu - 1 := by
  simp only [rexec] at hx
  split at hx
  · rename_i hf
    cases hx
    have hfr := h.frames (r.frames.size - 1) (by omega)
    rw [show r.frames.size - 1 - (r.frames.size - 1) = 0 by omega] at hfr
    have hcalls := h.calls
    have hfs := h.frames
    simp only [succsOf] at hl
    generalize hak : A.k = ak at hfr hcalls hfs hl
    cases ak with
    | nil => simp only [List.length_nil] at hcalls; omega
    | cons q ks =>
    rw [List.getD_cons_zero] at hfr
    simp only [Option.some.injEq] at hl
    subst hl
    have hst := hS _ List.mem_cons_self
    have b1 : r.frames.back! = r.frames[r.frames.size - 1]! := by simp [Array.back!]
    have b2 : s.frames.back! = s.frames[C.depth + 1 + (r.frames.size - 1)]! := by
      simp only [Array.back!, h.nframes]; congr 1; omega
    rw [← b1, ← b2] at hfr
    generalize hf1 : r.frames.back! = f at hfr
    generalize hg1 : s.frames.back! = g at hfr
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hfr
    refine ⟨A.back q ks, _, exit_step ⟨hlt, hi⟩ (by rw [h.nframes]; omega) hpos g hg1, ?_, rfl⟩
    exact {
      pc := k1
      rd := h.rd
      rn := by simp [retRegs, h.rn]
      sn := by simp [retRegs, h.sn]
      an := rfl
      regs := fun i hi' => by
        show AVIs _ (retRegs r.regs f.savedR6 f.savedR7 f.savedR8 f.savedR9 f.savedR10)[i]! (retRegs s.regs g.savedR6 g.savedR7 g.savedR8 g.savedR9 g.savedR10)[i]!
        rw [retRegs_get _ _ _ _ _ _ h.rn hi', retRegs_get _ _ _ _ _ _ h.sn hi']
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h.reg 0
        · exact h.reg 1
        · exact h.reg 2
        · exact h.reg 3
        · exact h.reg 4
        · exact h.reg 5
        · exact k3
        · exact k4
        · exact k5
        · exact k6
        · exact k7
      stand := by
        show Within S ((r.frames.pop).size, f.returnPc, _)
        rw [Array.size_pop, k2]
        exact hst
      nframes := by simp [h.nframes]; omega
      outer := fun i hi' => by
        show (s.frames.pop)[i]! = _
        rw [Sym.pop_get! _ _ (by rw [h.nframes]; omega)]
        exact h.outer i hi'
      mine := by
        show (s.frames.pop)[C.depth]! = _
        rw [Sym.pop_get! _ _ (by rw [h.nframes]; omega)]
        exact h.mine
      calls := by show ks.length = (r.frames.pop).size; rw [Array.size_pop]; simp only [List.length_cons] at hcalls; omega
      frames := fun k hk => by
        have hk : k < r.frames.size - 1 := by simpa using hk
        show FrameOk (ks.getD ((r.frames.pop).size - 1 - k) default) (r.frames.pop)[k]! (s.frames.pop)[C.depth + 1 + k]!
        rw [Sym.pop_get! _ _ hk, Sym.pop_get! _ _ (by rw [h.nframes]; omega)]
        have := hfs k (by omega)
        rw [Array.size_pop]
        rwa [show r.frames.size - 1 - k = (r.frames.size - 1 - 1 - k) + 1 by omega, List.getD_cons_succ] at this
      shape := h.shape
      consts := fun e he => h.consts e (List.mem_filter.mp he).1
      own := h.own, outn := h.outn, outs := h.outs, same := h.same }
  · split at hx <;> cases hx

theorem CRel.step (hC : CallOk C S iv sm f0) (h : CRel C S iv sm f0 A r s) {sys : SyscallHandler} (hpos : ¬ s.cu ≤ 0)
    {r' : RSt} (hr : rstep C.F.P C.spec iv r = some (.inl r')) (hn : noReturn C.F.P.p r.pc = false)
    (hn' : noReturn C.F.P.p r'.pc = false) :
    ∃ A' s', stepInsn C.F.P.p sys s = .cont s' ∧ CRel C S iv sm f0 A' r' s' ∧ s'.cu = s.cu - 1 := by
  obtain ⟨hlt, i, hi, hx⟩ := rstep_inv hr
  obtain ⟨A, hA, h⟩ := h.within
  obtain ⟨l, hl, hS⟩ := hC.closed _ _ _ hA
  have hl : succsOf C r.frames.size r.pc A i = some l := by
    unfold succs at hl
    rw [if_neg (by omega)] at hl
    simpa only [hi] using hl
  have hlt' : s.pc < C.F.P.p.numSlots := by rw [h.pc]; exact hlt
  have hi' : C.F.P.p.insns[s.pc]! = some i := by rw [h.pc]; exact hi
  have gr : ∀ x : Reg, ({ s with cu := s.cu - 1 } : VmState).getReg x = s.getReg x := fun _ => rfl
  -- instructions that compute
  have aluCase : ∀ (w32 imm : Bool) (op : AluOp) (d : Reg) (b : AV) (y y' : UInt64), AVIs b y y' →
      goOn r.frames.size (r.pc + 1) A d (absAlu C.F.P.p.version w32 imm op (A.reg d) b) = some l →
      (if w32 then evalAlu32 C.F.P.p.version op imm (r.reg d) y else evalAlu64 C.F.P.p.version op imm (r.reg d) y).map
        (fun v => (Sum.inl ((r.set d v).go (r.pc + 1)) : RSt ⊕ RSt)) = some (.inl r') →
      (∀ u, (if w32 then evalAlu32 C.F.P.p.version op imm (s.getReg d) y' else evalAlu64 C.F.P.p.version op imm (s.getReg d) y') = some u →
        stepInsn C.F.P.p sys s = .cont { s with cu := s.cu - 1, regs := s.regs.set! d.toNat u, pc := r.pc + 1 }) →
      ∃ A' s', stepInsn C.F.P.p sys s = .cont s' ∧ CRel C S iv sm f0 A' r' s' ∧ s'.cu = s.cu - 1 := by
    intro w32 imm op d b y y' hb hg hm hstep
    simp only [Option.map_eq_some_iff, Sum.inl.injEq] at hm
    obtain ⟨v, hv, rfl⟩ := hm
    rcases goOn_some hg with e | ⟨a, e, rfl⟩
    · exact absurd hv (absAlu_none e (h.reg d) hb)
    · obtain ⟨u, hu, hau⟩ := absAlu_sound e (h.reg d) hb hv
      exact ⟨_, _, hstep u hu, h.set d hau (hS _ (by simp)), rfl⟩
  have brCase : ∀ (w32 : Bool) (c : JmpCond) (a b : AV) (x x' y y' : UInt64) (off : Int16), AVIs a x x' → AVIs b y y' →
      absBr r.frames.size r.pc A w32 c a b off = some l →
      r' = r.go (if (if w32 then evalJcc32 c x y else evalJcc64 c x y) then jumpTargetPc r.pc off else r.pc + 1) →
      stepInsn C.F.P.p sys s = .cont { s with cu := s.cu - 1, pc := if (if w32 then evalJcc32 c x' y' else evalJcc64 c x' y') then jumpTargetPc r.pc off else r.pc + 1 } →
      ∃ A' s', stepInsn C.F.P.p sys s = .cont s' ∧ CRel C S iv sm f0 A' r' s' ∧ s'.cu = s.cu - 1 := by
    intro w32 c a b x x' y y' off ha hb hg hr' hstep
    obtain ⟨e, hm⟩ := absBr_sound hg ha hb
    subst hr'
    rw [e] at hstep
    exact ⟨_, _, hstep, h.jump (hS _ hm), rfl⟩
  have stCase : ∀ (w : MemWidth) (d : Reg) (off : Int16) (a : AV) (v v' : UInt64), AVIs a v v' →
      absSt C r.frames.size r.pc A w d off a = some l →
      (rstore C.F.P C.spec r (r.reg d + offU off) w v).map (fun t => (Sum.inl (t.go (r.pc + 1)) : RSt ⊕ RSt)) = some (.inl r') →
      (∀ m', s.mem.storeWithCfg C.F.P.p.cfg w (s.getReg d + offU off) v' = some m' →
        stepInsn C.F.P.p sys s = .cont { s with cu := s.cu - 1, mem := m', pc := r.pc + 1 }) →
      ∃ A' s', stepInsn C.F.P.p sys s = .cont s' ∧ CRel C S iv sm f0 A' r' s' ∧ s'.cu = s.cu - 1 := by
    intro w d off a v v' hav hg hm hstep
    simp only [Option.map_eq_some_iff, Sum.inl.injEq] at hm
    obtain ⟨t, ht, rfl⟩ := hm
    unfold absSt at hg
    have hd := h.reg d
    split at hg
    · rename_i b hb
      rw [hb] at hd
      obtain ⟨e1, e2⟩ := hd
      rw [e1] at ht
      rw [e2] at hstep
      split at hg
      · cases hg
      · rename_i hau
        split at hg
        · cases hg
        · rename_i hab
          -- the re-run stops here
          exfalso
          unfold absStore at hab
          unfold rstore at ht
          split at hab
          · rename_i hp; rw [hp] at ht; cases ht
          · split at hab <;> cases hab
          · cases hab
        · rename_i A' hab
          cases hg
          obtain ⟨m', k1, k2⟩ := h.store hC hab ht hav hau (pc := r.pc + 1) (hS _ (by simp))
          exact ⟨_, _, hstep m' k1, k2, rfl⟩
    · rename_i hb
      rw [hb] at hd
      have e2 : s.getReg d = r.reg d := hd
      split at hg
      · cases hg
      · rename_i hau
        rw [not_or] at hau
        cases hg
        obtain rfl := hav.eq hau.1
        rw [e2] at hstep
        obtain ⟨m', A', k1, k2⟩ := h.storeAny hC (by simpa using hau.2) ht (pc := r.pc + 1) (hS _ (List.mem_singleton.mpr rfl))
        exact ⟨A', _, hstep m' k1, k2, rfl⟩
    · cases hg
  cases i with
  | alu64Imm op d imm =>
    exact aluCase false true op d (.const (sext32To64 imm)) _ _ ⟨rfl, rfl⟩ hl hx fun u hu => by
      rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hlt'), hi']
      simp only [Bool.false_eq_true, if_false] at hu
      simp only [gr, hu]
      rw [← h.pc]
      rfl
  | alu64Reg op d x =>
    exact aluCase false false op d (A.reg x) _ _ (h.reg x) hl hx fun u hu => by
      rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hlt'), hi']
      simp only [Bool.false_eq_true, if_false] at hu
      simp only [gr, hu]
      rw [← h.pc]
      rfl
  | alu32Imm op d imm =>
    exact aluCase true true op d (.const (sext32To64 imm)) _ _ ⟨rfl, rfl⟩ hl hx fun u hu => by
      rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hlt'), hi']
      simp only [if_true] at hu
      simp only [gr, hu]
      rw [← h.pc]
      rfl
  | alu32Reg op d x =>
    exact aluCase true false op d (A.reg x) _ _ (h.reg x) hl hx fun u hu => by
      rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hlt'), hi']
      simp only [if_true] at hu
      simp only [gr, hu]
      rw [← h.pc]
      rfl
  | endian k d =>
    cases hx
    have hd := h.reg d
    have hstep : stepInsn C.F.P.p sys s = .cont { s with cu := s.cu - 1, regs := s.regs.set! d.toNat (evalEndian k (s.getReg d)), pc := r.pc + 1 } := by
      rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hlt'), hi']
      simp only [gr]
      rw [← h.pc]
      rfl
    simp only [succsOf] at hl
    split at hl
    · cases hl
    · rename_i e
      rw [e] at hd
      cases hl
      exact ⟨_, _, hstep, h.set d (a := .defd) (by show evalEndian _ _ = evalEndian _ _; rw [show s.getReg d = r.reg d from hd]) (hS _ (by simp)), rfl⟩
    · rename_i v e
      rw [e] at hd
      cases hl
      exact ⟨_, _, hstep, h.set d (a := .const _) ⟨by rw [hd.1], by rw [hd.2]⟩ (hS _ (by simp)), rfl⟩
  | lddw d v =>
    cases hx
    cases hl
    refine ⟨_, { s with cu := s.cu - 1, regs := s.regs.set! d.toNat v, pc := r.pc + 2 }, ?_, h.set d (a := .const v) ⟨rfl, rfl⟩ (hS _ (by simp)), rfl⟩
    rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hlt'), hi']
    rw [← h.pc]
    rfl
  | ldx w d x off =>
    simp only [rexec, Option.map_eq_some_iff, Sum.inl.injEq] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    simp only [succsOf] at hl
    have hd := h.reg x
    split at hl
    · rename_i b hb
      rw [hb] at hd
      obtain ⟨e1, e2⟩ := hd
      rw [e1] at hv
      rcases goOn_some hl with e | ⟨a, e, rfl⟩
      · exfalso
        unfold absLoad at e
        unfold rload at hv
        split at e
        · rename_i hp; rw [hp] at hv; cases hv
        · split at e <;> cases e
        · rename_i hp
          rw [hp] at hv
          split at e
          · rename_i hc
            split at e
            · rename_i hin
              dsimp only at hv
              rw [if_pos hc.1, hc.2, hin] at hv
              cases hv
            · cases e
          · cases e
      · obtain ⟨u, k1, k2⟩ := h.load hC e hv
        refine ⟨_, _, ?_, h.set d k2 (hS _ (by simp)), rfl⟩
        rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hlt'), hi']
        simp only [gr, e2]
        change (match s.mem.loadWithCfg C.F.P.p.cfg w (b + offU off) with | none => _ | some v => _) = _
        rw [k1]
        rw [← h.pc]
        rfl
    · rename_i hb
      rw [hb] at hd
      have e2 : s.getReg x = r.reg x := hd
      simp only [Option.some.injEq] at hl
      subst hl
      refine ⟨_, _, ?_, h.set d (show AVIs .defd v v from rfl) (hS _ (by simp)), rfl⟩
      rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hlt'), hi']
      simp only [gr, e2]
      change (match s.mem.loadWithCfg C.F.P.p.cfg w (r.reg x + offU off) with | none => _ | some v => _) = _
      rw [h.loadAny hC hv]
      rw [← h.pc]
      rfl
    · cases hl
  | stx w d x off =>
    refine stCase w d off (A.reg x) _ _ (h.reg x) hl hx fun m' hm => ?_
    rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hlt'), hi']
    simp only [gr]
    change (match s.mem.storeWithCfg C.F.P.p.cfg w (s.getReg d + offU off) (s.getReg x) with | none => _ | some v => _) = _
    rw [hm]
    rw [← h.pc]
    rfl
  | stImm w d off imm =>
    refine stCase w d off (.const (sext32To64 imm)) _ _ ⟨rfl, rfl⟩ hl hx fun m' hm => ?_
    rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hlt'), hi']
    simp only [gr]
    change (match s.mem.storeWithCfg C.F.P.p.cfg w (s.getReg d + offU off) (sext32To64 imm) with | none => _ | some v => _) = _
    rw [hm]
    rw [← h.pc]
    rfl
  | ja off =>
    cases hx
    cases hl
    refine ⟨_, { s with cu := s.cu - 1, pc := jumpTargetPc r.pc off }, ?_, h.jump (hS _ (by simp)), rfl⟩
    rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hlt'), hi']
    rw [← h.pc]
  | jcc64Imm c d off imm =>
    have hx : (if evalJcc64 c (r.reg d) (sext32To64 imm) = true ∧ skipsDivision C.F.P.p r.pc c d off imm = true then none
      else some (Sum.inl (r.go (if evalJcc64 c (r.reg d) (sext32To64 imm) then jumpTargetPc r.pc off else r.pc + 1))) : Option (RSt ⊕ RSt)) = some (.inl r') := hx
    have hl : (if skipsDivision C.F.P.p r.pc c d off imm then (match A.reg d with | .undef => none | _ => some [(r.frames.size, r.pc + 1, A)])
      else absBr r.frames.size r.pc A false c (A.reg d) (.const (sext32To64 imm)) off) = some l := hl
    split at hx
    · cases hx
    rename_i htk
    by_cases hsk : skipsDivision C.F.P.p r.pc c d off imm = true
    · -- the re-run did not take it, so the program does not
      rw [if_pos hsk] at hl
      have hu : A.reg d ≠ .undef := fun e => by rw [e] at hl; cases hl
      obtain rfl : [(r.frames.size, r.pc + 1, A)] = l := by split at hl <;> cases hl; rfl
      have hf : evalJcc64 c (r.reg d) (sext32To64 imm) = false := by simpa [hsk] using htk
      rw [hf] at hx
      cases hx
      refine ⟨_, { s with cu := s.cu - 1, pc := r.pc + 1 }, ?_, h.jump (hS _ (by simp)), rfl⟩
      rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hlt'), hi']
      simp only [gr, (h.reg d).eq hu, hf]
      rw [← h.pc]
      rfl
    rw [if_neg hsk] at hl
    refine brCase false c _ _ _ _ _ _ off (h.reg d) (show AVIs (.const (sext32To64 imm)) _ _ from ⟨rfl, rfl⟩) hl (by cases hx; rfl) ?_
    rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hlt'), hi']
    simp only [gr]
    rw [← h.pc]
    rfl
  | jcc64Reg c d x off =>
    refine brCase false c _ _ _ _ _ _ off (h.reg d) (h.reg x) hl (by cases hx; rfl) ?_
    rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hlt'), hi']
    simp only [gr]
    rw [← h.pc]
    rfl
  | jcc32Imm c d off imm =>
    refine brCase true c _ _ _ _ _ _ off (h.reg d) (show AVIs (.const (sext32To64 imm)) _ _ from ⟨rfl, rfl⟩) hl (by cases hx; rfl) ?_
    rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hlt'), hi']
    simp only [gr]
    rw [← h.pc]
    rfl
  | jcc32Reg c d x off =>
    refine brCase true c _ _ _ _ _ _ off (h.reg d) (h.reg x) hl (by cases hx; rfl) ?_
    rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hlt'), hi']
    simp only [gr]
    rw [← h.pc]
    rfl
  | callImm tgt => exact h.call hC hpos hlt' hi' hx hl hS hn hn'
  | exit =>
    exact h.ret hC hpos hlt' hi' hx hl hS
  | callSyscall _ => cases hx
  | callReg _ => cases hx

/-! ## The whole call -/

theorem rrun_some {P : Prog} {c : CallSpec} {fuel k : Nat} {k' : Nat} {t : RSt} (h : rrun P c iv fuel k r = some (k', t)) :
    noReturn P.p r.pc = false := by
  cases hn : noReturn P.p r.pc with
  | false => rfl
  | true => rw [noReturn_run hn] at h; cases h

theorem CRel.run (hC : CallOk C S iv sm f0) {sys : SyscallHandler} : ∀ (fuel k : Nat) (A : Abs) (r : RSt) (s : VmState) (k' : Nat) (t : RSt),
    CRel C S iv sm f0 A r s → rrun C.F.P C.spec iv fuel k r = some (k', t) → (k' : Int) - k ≤ s.cu.toInt →
    k < k' ∧ ∃ A' s', (∀ n, runFuel C.F.P.p sys (k' - k + n) s = runFuel C.F.P.p sys (1 + n) s') ∧ CRel C S iv sm f0 A' t s' ∧
      s'.cu.toInt = s.cu.toInt - (k' - k - 1) ∧ rstep C.F.P C.spec iv t = some (.inr t) := by
  intro fuel
  induction fuel with
  | zero => intro k A r s k' t _ h _; cases h
  | succ fuel ih =>
    intro k A r s k' t h hr hcu
    have hn := rrun_some hr
    unfold rrun at hr
    split at hr
    · cases hr
    · rename_i t' ht
      cases hr
      have : t = r := by
        obtain ⟨-, i, -, hx⟩ := rstep_inv ht
        cases i <;> simp only [rexec, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, Option.some.injEq] at hx
        · split at hx <;> cases hx
        · split at hx <;> cases hx
        · split at hx
          · cases hx
          · split at hx
            · cases hx; rfl
            · cases hx
      subst this
      exact ⟨by omega, A, s, fun n => by rw [show k + 1 - k = 1 by omega], h, by push_cast; omega, ht⟩
    · rename_i r1 hr1
      have hn' := rrun_some hr
      have hlt : k + 1 < k' := by
        by_cases hq : 1 ≤ s.cu.toInt
        · have hpos : ¬ s.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; change ¬ s.cu.toInt ≤ 0; omega
          obtain ⟨A1, s1, -, h1, -⟩ := h.step (sys := sys) hC hpos hr1 hn hn'
          -- the count only grows
          have grow : ∀ (fuel k : Nat) (r : RSt) (k' : Nat) (t : RSt), rrun C.F.P C.spec iv fuel k r = some (k', t) → k < k' := by
            intro fuel
            induction fuel with
            | zero => intro k r k' t h; cases h
            | succ fuel ih =>
              intro k r k' t h
              unfold rrun at h
              split at h
              · cases h
              · cases h; omega
              · have := ih _ _ _ _ h; omega
          exact grow _ _ _ _ _ hr
        · have grow : ∀ (fuel k : Nat) (r : RSt) (k' : Nat) (t : RSt), rrun C.F.P C.spec iv fuel k r = some (k', t) → k < k' := by
            intro fuel
            induction fuel with
            | zero => intro k r k' t h; cases h
            | succ fuel ih =>
              intro k r k' t h
              unfold rrun at h
              split at h
              · cases h
              · cases h; omega
              · have := ih _ _ _ _ h; omega
          exact grow _ _ _ _ _ hr
      have hpos : ¬ s.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; change ¬ s.cu.toInt ≤ 0; omega
      obtain ⟨A1, s1, e1, h1, e2⟩ := h.step (sys := sys) hC hpos hr1 hn hn'
      have hp := Sym.cu_pred hpos
      obtain ⟨g0, A', s', g1, g2, g3, g4⟩ := ih (k + 1) A1 r1 s1 k' t h1 hr (by rw [e2, hp]; push_cast; omega)
      refine ⟨by omega, A', s', fun n => ?_, g2, by rw [g3, e2, hp]; push_cast; omega, g4⟩
      rw [show k' - k + n = (k' - (k + 1) + n) + 1 by omega, runFuel, e1]
      exact g1 n

/-- The funded call returns after `k` units with the replay outputs in the
caller’s cells and the saved registers restored. The result in `r0` agrees
when `C.quiet = false`. For a quiet call the separate return-register list
covers only the requested registers among `r1` through `r5`. Outside the
callee’s stack area and output cells the bytes are unchanged. -/
theorem callee_sound (hC : CallOk C S iv sm f0) {sys : SyscallHandler} {A : Abs} {r : RSt} {s : VmState} (h : CRel C S iv sm f0 A r s)
    {k : Nat} {t : RSt} (hr : rrun C.F.P C.spec iv replayLimit 0 r = some (k, t)) (hcu : (k : Int) ≤ s.cu.toInt) :
    ∃ s', (∀ n, runFuel C.F.P.p sys (k + n) s = runFuel C.F.P.p sys n s') ∧ s'.cu.toInt = s.cu.toInt - k ∧
      s'.pc = f0.returnPc ∧ (s'.returnData = sm.returnData ∧ s'.returnProgramId = sm.returnProgramId) ∧ s'.frames.size = C.depth ∧ (∀ i, i < C.depth → s'.frames[i]! = sm.frames[i]!) ∧
      s'.regs.size = 11 ∧ (C.quiet = false → s'.regs[0]! = t.regs[0]!) ∧ s'.regs[6]! = f0.savedR6 ∧ s'.regs[7]! = f0.savedR7 ∧ s'.regs[8]! = f0.savedR8 ∧
      s'.regs[9]! = f0.savedR9 ∧ s'.regs[10]! = f0.savedR10 ∧ Shaped C.F s'.mem ∧ t.out.size = C.spec.outs.size ∧
      (∀ i, i < C.spec.outs.size → ∃ v, t.out[i]! = some v ∧ ∀ g o, cellAt C C.spec.outs[i]! = some (g, o) →
        WordIs v (fun j => bytesOf s'.mem g (o + j)) C.spec.outs[i]!.2.bytes.toNat) ∧
      (∀ g j, (g = .stack ∧ C.own ≤ j) ∨ (∃ i o, i < C.spec.outs.size ∧ cellAt C C.spec.outs[i]! = some (g, o) ∧ o ≤ j ∧
        j < o + C.spec.outs[i]!.2.bytes.toNat) ∨ bytesOf s'.mem g j = bytesOf sm.mem g j) ∧
      ∀ r ∈ C.spec.rets, r.toNat < 6 → s'.regs[r.toNat]! = t.regs[r.toNat]! := by
  obtain ⟨hk, A', s1, g1, g2, g3, g4⟩ := CRel.run (sys := sys) hC _ _ _ _ _ _ _ h hr (by simpa using hcu)
  obtain ⟨A', hA', g2⟩ := g2.within
  simp only [Nat.sub_zero, Int.sub_zero, Int.natCast_zero] at g1 g3
  obtain ⟨hlt, i, hi, hx⟩ := rstep_inv g4
  have hpos : ¬ s1.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; change ¬ s1.cu.toInt ≤ 0; omega
  cases i <;> simp only [rexec, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, Option.some.injEq] at hx
  · split at hx <;> cases hx
  · split at hx <;> cases hx
  · split at hx
    · cases hx
    · rename_i hf
      split at hx
      · rename_i hall
        have hf0 : t.frames.size = 0 := by omega
        have hgives : ¬ ((A'.reg 0 = .undef ∧ C.quiet = false) ∨ (C.spec.rets.any fun r => decide (A'.reg r = .undef)) = true) := fun e => by
          obtain ⟨l, hl, -⟩ := hC.closed _ _ _ hA'
          unfold succs at hl
          rw [if_neg (by omega)] at hl
          have hk : A'.k = [] := List.eq_nil_of_length_eq_zero (by rw [g2.calls, hf0])
          simp only [hi, succsOf, hk] at hl
          rw [if_pos e] at hl
          cases hl
        have h0 : C.quiet = false → A'.reg 0 ≠ .undef := fun hq e => hgives (.inl ⟨e, hq⟩)
        have h1 : ∀ r ∈ C.spec.rets, A'.reg r ≠ .undef := fun r hr e => hgives (.inr (List.any_eq_true.mpr ⟨r, hr, by simpa using e⟩))
        have hsz : s1.frames.size = C.depth + 1 := by rw [g2.nframes, hf0]
        have hback : s1.frames.back! = f0 := by
          have : s1.frames.back! = s1.frames[C.depth]! := by simp [Array.back!, hsz]
          rw [this]; exact g2.mine
        have hstep := exit_step (F := C.F) (sys := sys) ⟨by rw [g2.pc]; exact hlt, by rw [g2.pc]; exact hi⟩ (by omega) hpos f0 hback
        have e0 := fun hq => (g2.regs 0 (by omega)).eq (h0 hq)
        obtain ⟨v0, v6, v7, v8, v9, v10⟩ := retRegs_vals s1.regs f0.savedR6 f0.savedR7 f0.savedR8 f0.savedR9 f0.savedR10 g2.sn
        have vl := fun i (hi : i < 6) => retRegs_low s1.regs f0.savedR6 f0.savedR7 f0.savedR8 f0.savedR9 f0.savedR10 g2.sn hi
        have vs : (retRegs s1.regs f0.savedR6 f0.savedR7 f0.savedR8 f0.savedR9 f0.savedR10).size = 11 := by simp [retRegs, g2.sn]
        generalize retRegs s1.regs f0.savedR6 f0.savedR7 f0.savedR8 f0.savedR9 f0.savedR10 = R at hstep v0 v6 v7 v8 v9 v10 vs vl
        refine ⟨{ s1 with cu := s1.cu - 1, frames := s1.frames.pop, pc := f0.returnPc, regs := R }, fun n => ?_, ?_, rfl, g2.rd, by show (s1.frames.pop).size = _; rw [Array.size_pop, hsz]; rfl, fun i hi' => ?_, vs, fun hq => v0.trans (e0 hq), v6, v7, v8, v9, v10, g2.shape, g2.outn, fun i hi' => ?_, fun g j => ?_, fun r hr hr6 => ?_⟩
        · rw [g1 n, Nat.add_comm, runFuel, hstep]
        · show (s1.cu - 1).toInt = _
          rw [Sym.cu_pred hpos, g3]; omega
        · show (s1.frames.pop)[i]! = _
          rw [Sym.pop_get! _ _ (by rw [hsz]; omega)]
          exact g2.outer i hi'
        · have hi2 : i < t.out.size := by rw [g2.outn]; exact hi'
          have := Array.all_eq_true.mp hall i hi2
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp this
          have hv' : t.out[i]! = some v := by rw [getElem!_pos t.out i hi2]; exact hv
          exact ⟨v, hv', g2.outs i v hi' hv'⟩
        · rcases g2.same g j with k | ⟨i, o, k1, -, k3⟩ | k
          · exact .inl k
          · exact .inr (.inl ⟨i, o, k1, k3⟩)
          · exact .inr (.inr k)
        · exact (vl _ hr6).trans ((g2.regs _ (by omega)).eq (h1 r hr))
      · cases hx

end

end Trjitt.Decompile.FissionCert
