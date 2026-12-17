import Trjitt.Decompile.MemFrame

/-!
# Function summaries and the call frame rule

A summary of an internal function is a statement about every state that is
at the function's entry inside some call: whatever the caller's frames,
registers and memory, if the summary's precondition holds, the callee runs
a bounded number of instructions and returns into the caller's frame with
the stated postcondition. Call sites then step over the callee by applying
the summary (`Summary.call`) instead of executing its body again.

`Reaches p sys s n t` says that `s` continues for `n` instructions to `t`,
for any fuel left afterwards. The step lemmas here describe one reference
instruction on a state written as `St s pc k R m`: the entry state `s` with
program counter `pc`, `k` instructions charged, registers `R` and memory
`m`. The call frames of `s` are arbitrary and untouched until the final
`exit`, which is what makes one proof hold for every caller.
-/

namespace Trjitt.Decompile.Summary
open Sbpf MemFrame

variable {p : VerifiedProgram} {sys : SyscallHandler}

/-! ## Continuing runs -/

def Reaches (p : VerifiedProgram) (sys : SyscallHandler) (s : VmState) (n : Nat) (t : VmState) :
    Prop :=
  ∀ fuel, runFuel p sys (fuel + n) s = runFuel p sys fuel t

theorem Reaches.refl (s : VmState) : Reaches p sys s 0 s := fun _ => rfl

theorem Reaches.trans {s t u : VmState} {n m : Nat} (h1 : Reaches p sys s n t)
    (h2 : Reaches p sys t m u) : Reaches p sys s (n + m) u := by
  intro fuel
  rw [show fuel + (n + m) = (fuel + m) + n by omega, h1, h2]

theorem Reaches.cons {s t u : VmState} {n : Nat} (h : stepInsn p sys s = .cont t)
    (rest : Reaches p sys t n u) : Reaches p sys s (n + 1) u := by
  intro fuel
  show runFuel p sys (fuel + n + 1) s = _
  rw [runFuel, h]
  exact rest fuel

theorem Reaches.cast {s t : VmState} {n n' : Nat} (h : Reaches p sys s n t) (e : n = n') :
    Reaches p sys s n' t := e ▸ h

/-! ## Compute units -/

/-- The entry state can pay for `N` instructions. -/
def Budget (s : VmState) (N : Nat) : Prop := (N : Int) ≤ s.cu.toInt

theorem ofInt_toInt {k : Nat} (h : (k : Int) < 2 ^ 63) : (Int64.ofInt k).toInt = k := by
  rw [Int64.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> unfold Int64.size <;> omega

theorem live {s : VmState} {N k : Nat} (hb : Budget s N) (hk : k < N) :
    ¬(s.cu - Int64.ofInt k) ≤ 0 := by
  unfold Budget at hb
  have hl := s.cu.toInt_lt
  have hg := s.cu.le_toInt
  have hc := ofInt_toInt (k := k) (by omega)
  rw [Int64.le_iff_toInt_le, Int64.toInt_sub, hc, Int.bmod_eq_of_le (by omega) (by omega)]
  change ¬_ ≤ (0 : Int)
  omega

theorem tick (c : Int64) (k : Nat) : c - Int64.ofInt k - 1 = c - Int64.ofInt (k + 1 : Nat) := by
  rw [Int64.sub_sub, Int.natCast_add, Int64.ofInt_add]
  rfl

theorem sub_ofInt (c : Int64) (a b : Nat) :
    c - Int64.ofInt a - Int64.ofInt b = c - Int64.ofInt (a + b : Nat) := by
  rw [Int64.sub_sub, Int.natCast_add, Int64.ofInt_add]

theorem spent {s : VmState} {N k : Nat} (hb : Budget s N) (hk : k ≤ N) :
    (s.cu - Int64.ofInt k).toInt = s.cu.toInt - k := by
  unfold Budget at hb
  have hl := s.cu.toInt_lt
  have hg := s.cu.le_toInt
  rw [Int64.toInt_sub, ofInt_toInt (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

/-! ## Registers as a record

Updates at known indices of a record reduce to a record again, so a long
straight-line run keeps its register file in normal form. -/

structure Regs where
  r0 : UInt64
  r1 : UInt64
  r2 : UInt64
  r3 : UInt64
  r4 : UInt64
  r5 : UInt64
  r6 : UInt64
  r7 : UInt64
  r8 : UInt64
  r9 : UInt64
  r10 : UInt64

namespace Regs

def arr (R : Regs) : Array UInt64 :=
  #[R.r0, R.r1, R.r2, R.r3, R.r4, R.r5, R.r6, R.r7, R.r8, R.r9, R.r10]

def get (R : Regs) : Nat → UInt64
  | 0 => R.r0 | 1 => R.r1 | 2 => R.r2 | 3 => R.r3 | 4 => R.r4 | 5 => R.r5
  | 6 => R.r6 | 7 => R.r7 | 8 => R.r8 | 9 => R.r9 | 10 => R.r10 | _ => 0

def set (R : Regs) : Nat → UInt64 → Regs
  | 0, v => { R with r0 := v } | 1, v => { R with r1 := v } | 2, v => { R with r2 := v }
  | 3, v => { R with r3 := v } | 4, v => { R with r4 := v } | 5, v => { R with r5 := v }
  | 6, v => { R with r6 := v } | 7, v => { R with r7 := v } | 8, v => { R with r8 := v }
  | 9, v => { R with r9 := v } | 10, v => { R with r10 := v } | _, _ => R

def ofArray (a : Array UInt64) : Regs :=
  ⟨a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!⟩

theorem get_0 (R : Regs) : R.get 0 = R.r0 := rfl
theorem get_1 (R : Regs) : R.get 1 = R.r1 := rfl
theorem get_2 (R : Regs) : R.get 2 = R.r2 := rfl
theorem get_3 (R : Regs) : R.get 3 = R.r3 := rfl
theorem get_4 (R : Regs) : R.get 4 = R.r4 := rfl
theorem get_5 (R : Regs) : R.get 5 = R.r5 := rfl
theorem get_6 (R : Regs) : R.get 6 = R.r6 := rfl
theorem get_7 (R : Regs) : R.get 7 = R.r7 := rfl
theorem get_8 (R : Regs) : R.get 8 = R.r8 := rfl
theorem get_9 (R : Regs) : R.get 9 = R.r9 := rfl
theorem get_10 (R : Regs) : R.get 10 = R.r10 := rfl
theorem set_0 (R : Regs) (v : UInt64) : R.set 0 v = { R with r0 := v } := rfl
theorem set_1 (R : Regs) (v : UInt64) : R.set 1 v = { R with r1 := v } := rfl
theorem set_2 (R : Regs) (v : UInt64) : R.set 2 v = { R with r2 := v } := rfl
theorem set_3 (R : Regs) (v : UInt64) : R.set 3 v = { R with r3 := v } := rfl
theorem set_4 (R : Regs) (v : UInt64) : R.set 4 v = { R with r4 := v } := rfl
theorem set_5 (R : Regs) (v : UInt64) : R.set 5 v = { R with r5 := v } := rfl
theorem set_6 (R : Regs) (v : UInt64) : R.set 6 v = { R with r6 := v } := rfl
theorem set_7 (R : Regs) (v : UInt64) : R.set 7 v = { R with r7 := v } := rfl
theorem set_8 (R : Regs) (v : UInt64) : R.set 8 v = { R with r8 := v } := rfl
theorem set_9 (R : Regs) (v : UInt64) : R.set 9 v = { R with r9 := v } := rfl
theorem set_10 (R : Regs) (v : UInt64) : R.set 10 v = { R with r10 := v } := rfl

theorem arr_get (R : Regs) (i : Nat) : R.arr[i]! = R.get i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | n + 11 =>
    simp only [arr, get]
    rw [getElem!_neg _ _ (by simp)]
    rfl

theorem arr_set (R : Regs) (i : Nat) (v : UInt64) : R.arr.set! i v = (R.set i v).arr := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | n + 11 =>
    simp only [arr, set]
    simp [Array.set!, Array.setIfInBounds]

theorem set_set (R : Regs) (i : Nat) (a b : UInt64) : (R.set i a).set i b = R.set i b := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | n + 11 => rfl

theorem ofArray_arr {a : Array UInt64} (h : a.size = 11) : (ofArray a).arr = a := by
  rcases a with ⟨l⟩
  match l, h with
  | [_, _, _, _, _, _, _, _, _, _, _], _ => rfl

end Regs

/-- Evaluate register reads and writes at literal indices. -/
syntax "regs_norm" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| regs_norm $[$loc]?) => `(tactic| dsimp only [Regs.get_0, Regs.get_1, Regs.get_2, Regs.get_3, Regs.get_4, Regs.get_5, Regs.get_6, Regs.get_7, Regs.get_8, Regs.get_9, Regs.get_10, Regs.set_0, Regs.set_1, Regs.set_2, Regs.set_3, Regs.set_4, Regs.set_5, Regs.set_6, Regs.set_7, Regs.set_8, Regs.set_9, Regs.set_10, UInt8.reduceToNat] $[$loc]?)

/-! ## One instruction inside a callee -/

/-- The entry state `s` at `pc`, `k` instructions later, with registers `R`
and memory `m`. Frames and every other field are those of `s`. -/
def St (s : VmState) (pc k : Nat) (R : Regs) (m : GuestMem) : VmState :=
  { s with pc, cu := s.cu - Int64.ofInt k, regs := R.arr, mem := m }

/-- The effective address of a memory instruction. -/
abbrev ea (x : UInt64) (off : Int16) : UInt64 := x + Int64.toUInt64 (Int64.ofInt off.toInt)

variable {s : VmState} {pc k : Nat} {R : Regs} {m : GuestMem}

local macro "enter" hf:ident hl:ident : tactic =>
  `(tactic| (
    unfold St
    rw [stepInsn, ite_eq_right $hl, ite_eq_right (Nat.not_le.mpr $(hf).1), $(hf).2]
    dsimp only [VmState.getReg, VmState.setReg, Insn.slots]
    try simp only [Regs.arr_get]))

theorem aluI {op : AluOp} {d : Reg} {imm : Int32} {v : UInt64}
    (hf : Fetch p pc (.alu64Imm op d imm)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0)
    (hv : evalAlu64 p.version op true (R.get d.toNat) (sext32To64 imm) = some v) :
    stepInsn p sys (St s pc k R m) = .cont (St s (pc + 1) (k + 1) (R.set d.toNat v) m) := by
  enter hf hl
  rw [hv]
  simp only [tick, Regs.arr_set]

theorem aluR {op : AluOp} {d a : Reg} {v : UInt64}
    (hf : Fetch p pc (.alu64Reg op d a)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0)
    (hv : evalAlu64 p.version op false (R.get d.toNat) (R.get a.toNat) = some v) :
    stepInsn p sys (St s pc k R m) = .cont (St s (pc + 1) (k + 1) (R.set d.toNat v) m) := by
  enter hf hl
  rw [hv]
  simp only [tick, Regs.arr_set]

theorem load {w : MemWidth} {d a : Reg} {off : Int16} {v : UInt64}
    (hf : Fetch p pc (.ldx w d a off)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0)
    (hv : m.loadWithCfg p.cfg w (ea (R.get a.toNat) off) = some v) :
    stepInsn p sys (St s pc k R m) = .cont (St s (pc + 1) (k + 1) (R.set d.toNat v) m) := by
  enter hf hl
  rw [hv]
  simp only [tick, Regs.arr_set]

theorem store {w : MemWidth} {d a : Reg} {off : Int16} {m' : GuestMem}
    (hf : Fetch p pc (.stx w d a off)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0)
    (hv : m.storeWithCfg p.cfg w (ea (R.get d.toNat) off) (R.get a.toNat) = some m') :
    stepInsn p sys (St s pc k R m) = .cont (St s (pc + 1) (k + 1) R m') := by
  enter hf hl
  rw [hv]
  simp only [tick]

theorem branchR {c : JmpCond} {d a : Reg} {off : Int16}
    (hf : Fetch p pc (.jcc64Reg c d a off)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0) :
    stepInsn p sys (St s pc k R m) =
      .cont (St s (if evalJcc64 c (R.get d.toNat) (R.get a.toNat) then jumpTargetPc pc off
        else pc + 1) (k + 1) R m) := by
  enter hf hl
  simp only [tick]

/-- The returning `exit` pops the frame the callee was entered with. -/
def leave (s : VmState) (k : Nat) (R : Regs) (m : GuestMem) : VmState :=
  let fr := s.frames.back!
  { s with pc := fr.returnPc, cu := s.cu - Int64.ofInt k, mem := m, frames := s.frames.pop
           regs := (((((R.set 6 fr.savedR6).set 7 fr.savedR7).set 8 fr.savedR8).set 9
             fr.savedR9).set 10 fr.savedR10).arr }

theorem exit (hf : Fetch p pc .exit) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0)
    (hfr : 0 < s.frames.size) :
    stepInsn p sys (St s pc k R m) = .cont (leave s (k + 1) R m) := by
  enter hf hl
  rw [ite_eq_left hfr]
  simp only [leave, tick, Regs.arr_set]
  rfl

/-! ## Runs with a continuation

`Runs p sys s Q` says that some continuing run from `s` ends in a state
satisfying `Q`, which also sees the run's length. Proofs of straight-line
code apply one step lemma per instruction and leave `Q` for the end, so
values learned along the way (store results, loaded words) stay in scope. -/

def Runs (p : VerifiedProgram) (sys : SyscallHandler) (s : VmState)
    (Q : Nat → VmState → Prop) : Prop :=
  ∃ n t, Reaches p sys s n t ∧ Q n t

theorem Runs.done {Q : Nat → VmState → Prop} (h : Q 0 s) : Runs p sys s Q :=
  ⟨0, s, Reaches.refl s, h⟩

theorem Runs.step {t : VmState} {Q : Nat → VmState → Prop} (h : stepInsn p sys s = .cont t)
    (rest : Runs p sys t (fun n u => Q (n + 1) u)) : Runs p sys s Q := by
  obtain ⟨n, u, hr, hq⟩ := rest
  exact ⟨n + 1, u, Reaches.cons h hr, hq⟩

theorem Runs.seq {t : VmState} {n : Nat} {Q : Nat → VmState → Prop} (h : Reaches p sys s n t)
    (rest : Runs p sys t (fun m u => Q (n + m) u)) : Runs p sys s Q := by
  obtain ⟨m, u, hr, hq⟩ := rest
  exact ⟨n + m, u, h.trans hr, hq⟩

/-- The carry idiom `mov d, 1; jlt a, b, +1; mov d, 0` leaves `d = (a < b)`
after two or three instructions. -/
theorem carry {d a b : Reg} {N : Nat}
    (h1 : Fetch p pc (.alu64Imm .mov d 1)) (h2 : Fetch p (pc + 1) (.jcc64Reg .lt a b 1))
    (h3 : Fetch p (pc + 2) (.alu64Imm .mov d 0)) (hb : Budget s N) (hk : k + 3 ≤ N)
    (ha : (R.set d.toNat 1).get a.toNat = R.get a.toNat)
    (hb' : (R.set d.toNat 1).get b.toNat = R.get b.toNat) :
    Reaches p sys (St s pc k R m) (if R.get a.toNat < R.get b.toNat then 2 else 3)
      (St s (pc + 3) (k + if R.get a.toNat < R.get b.toNat then 2 else 3)
        (R.set d.toNat (if R.get a.toNat < R.get b.toNat then 1 else 0)) m) := by
  have e1 := aluI (sys := sys) (R := R) (m := m) (k := k) (v := 1) h1 (live hb (by omega)) rfl
  have e2 := branchR (sys := sys) (R := R.set d.toNat 1) (m := m) (k := k + 1) h2
    (live hb (by omega))
  rw [ha, hb'] at e2
  by_cases hc : R.get a.toNat < R.get b.toNat
  · have hj : evalJcc64 .lt (R.get a.toNat) (R.get b.toNat) = true := by simp [evalJcc64, hc]
    have ht : jumpTargetPc (pc + 1) 1 = pc + 3 := by
      unfold jumpTargetPc
      rw [show (1 : Int16).toInt = 1 from rfl]
      omega
    rw [hj, ite_eq_left rfl, ht] at e2
    simp only [hc, ite_true]
    exact Reaches.cons e1 (Reaches.cons e2 (Reaches.refl _))
  · have hj : evalJcc64 .lt (R.get a.toNat) (R.get b.toNat) = false := by simp [evalJcc64, hc]
    rw [hj] at e2
    have e3 := aluI (sys := sys) (R := R.set d.toNat 1) (m := m) (k := k + 2) (v := 0) h3
      (live hb (by omega)) rfl
    rw [Regs.set_set] at e3
    simp only [hc, ite_false]
    exact Reaches.cons e1 (Reaches.cons e2 (Reaches.cons e3 (Reaches.refl _)))

/-! ## Calls -/

/-- The state after `callImm f` at `c`: a new frame saving r6 to r10 and the
return PC, and the frame pointer bumped. -/
def enterCall (p : VerifiedProgram) (c : VmState) (f : Nat) : VmState :=
  let fr : CallFrame := ⟨c.getReg 6, c.getReg 7, c.getReg 8, c.getReg 9, c.getReg 10, c.pc + 1⟩
  { c with cu := c.cu - 1, pc := f, frames := c.frames.push fr
           regs := c.regs.set! 10 (c.getReg 10 + callFrameBump p.version p.cfg) }

/-- The call is well-formed: a decoded target and room for one more frame. -/
structure CallOk (p : VerifiedProgram) (c : VmState) (f : Nat) : Prop where
  target : f < p.numSlots ∧ p.insns[f]!.isSome
  depth : c.frames.size + 1 < p.cfg.maxCallDepth

theorem step_call {c : VmState} {f : Nat} (hf : Fetch p c.pc (.callImm f)) (hcu : ¬c.cu ≤ 0)
    (ok : CallOk p c f) : stepInsn p sys c = .cont (enterCall p c f) := by
  rw [stepInsn, ite_eq_right hcu, ite_eq_right (Nat.not_le.mpr hf.1), hf.2]
  dsimp only
  have h1 : ¬(f ≥ p.numSlots || p.insns[f]!.isNone) = true := by
    have := ok.target
    cases hn : p.insns[f]! <;> simp_all
  have h2 : ¬c.frames.size + 1 ≥ p.cfg.maxCallDepth := by have := ok.depth; omega
  rw [ite_eq_right h1, ite_eq_right h2]
  rfl

/-- `t` is the state `s` returned to: the frame `s` was entered with is
popped and r6 to r10 are restored from it. -/
structure Returned (s t : VmState) : Prop where
  frames : t.frames = s.frames.pop
  pc : t.pc = s.frames.back!.returnPc
  r6 : t.getReg 6 = s.frames.back!.savedR6
  r7 : t.getReg 7 = s.frames.back!.savedR7
  r8 : t.getReg 8 = s.frames.back!.savedR8
  r9 : t.getReg 9 = s.frames.back!.savedR9
  r10 : t.getReg 10 = s.frames.back!.savedR10

/-- A summary of the internal function at `entry`: for every state at its
entry inside a call that meets `pre` and can pay for `bound` instructions,
the callee returns after at most `bound` instructions to a state related by
`post`. Nothing is assumed about the caller's frames, registers or memory
beyond `pre`. -/
structure _root_.Trjitt.Decompile.Summary (p : VerifiedProgram) (sys : SyscallHandler) where
  entry : Nat
  pre : VmState → Prop
  post : VmState → VmState → Prop
  bound : Nat
  sound : ∀ s, s.pc = entry → 0 < s.frames.size → pre s → Budget s bound →
    ∃ n t, n ≤ bound ∧ Reaches p sys s n t ∧ Returned s t ∧
      t.cu = s.cu - Int64.ofInt n ∧ post s t

/-- The call rule. A call to a summarized function continues at the next
instruction with the caller's frames and its r6 to r10, after the summary's
instructions plus the call itself. -/
theorem _root_.Trjitt.Decompile.Summary.call (S : Summary p sys) {c : VmState}
    (hf : Fetch p c.pc (.callImm S.entry)) (ok : CallOk p c S.entry)
    (hpre : S.pre (enterCall p c S.entry)) (hb : Budget c (S.bound + 1)) :
    ∃ n t, n ≤ S.bound + 1 ∧ Reaches p sys c n t ∧ t.frames = c.frames ∧ t.pc = c.pc + 1 ∧
      t.getReg 6 = c.getReg 6 ∧ t.getReg 7 = c.getReg 7 ∧ t.getReg 8 = c.getReg 8 ∧
      t.getReg 9 = c.getReg 9 ∧ t.getReg 10 = c.getReg 10 ∧
      t.cu = c.cu - Int64.ofInt n ∧ S.post (enterCall p c S.entry) t := by
  have hcu : ¬c.cu ≤ 0 := by
    have := live (k := 0) hb (by omega)
    simpa using this
  have hb' : Budget (enterCall p c S.entry) S.bound := by
    unfold Budget at hb ⊢
    have := spent (k := 1) hb (by omega)
    simp only [enterCall]
    rw [show c.cu - 1 = c.cu - Int64.ofInt (1 : Nat) from rfl, this]
    push_cast
    omega
  obtain ⟨n, t, hn, hr, ret, hcu', hpost⟩ :=
    S.sound _ rfl (by simp [enterCall]) hpre hb'
  have hfr : (enterCall p c S.entry).frames.back! =
      ⟨c.getReg 6, c.getReg 7, c.getReg 8, c.getReg 9, c.getReg 10, c.pc + 1⟩ := by
    simp [enterCall]
  refine ⟨n + 1, t, by omega, (Reaches.cons (step_call hf hcu ok) hr).cast rfl, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, hpost⟩
  · rw [ret.frames]; simp [enterCall]
  · rw [ret.pc, hfr]
  · rw [ret.r6, hfr]
  · rw [ret.r7, hfr]
  · rw [ret.r8, hfr]
  · rw [ret.r9, hfr]
  · rw [ret.r10, hfr]
  · rw [hcu']
    show c.cu - 1 - Int64.ofInt n = _
    rw [show (1 : Int64) = Int64.ofInt (1 : Nat) from rfl, sub_ofInt, Nat.add_comm]

/-- The carry idiom inside a run: the continuation is proved once for a
free bit `c` that equals the comparison, so later steps never case on it. -/
theorem Runs.carry {d a b : Reg} {N : Nat} {Q : Nat → VmState → Prop}
    (h1 : Fetch p pc (.alu64Imm .mov d 1)) (h2 : Fetch p (pc + 1) (.jcc64Reg .lt a b 1))
    (h3 : Fetch p (pc + 2) (.alu64Imm .mov d 0)) (hb : Budget s N) (hk : k + 3 ≤ N)
    (ha : (R.set d.toNat 1).get a.toNat = R.get a.toNat)
    (hb' : (R.set d.toNat 1).get b.toNat = R.get b.toNat)
    (rest : ∀ c : Bool, c = decide (R.get a.toNat < R.get b.toNat) →
      Runs p sys (St s (pc + 3) (k + if c then 2 else 3) (R.set d.toNat (if c then 1 else 0)) m)
        (fun n u => Q ((if c then 2 else 3) + n) u)) :
    Runs p sys (St s pc k R m) Q := by
  have e := Summary.carry (sys := sys) (m := m) h1 h2 h3 hb hk ha hb'
  have r := rest _ rfl
  simp only [decide_eq_true_eq] at r
  exact Runs.seq e r

/-- A store to a writable slot inside a run, for whatever value the
registers hold: the continuation sees the store's result. -/
theorem Runs.store {w : MemWidth} {d a : Reg} {off : Int16} {Q : Nat → VmState → Prop}
    (hf : Fetch p pc (.stx w d a off)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0)
    (hw : Writable p.cfg m (ea (R.get d.toNat) off) w.bytes)
    (rest : ∀ m', m.storeWithCfg p.cfg w (ea (R.get d.toNat) off) (R.get a.toNat) = some m' →
      Runs p sys (St s (pc + 1) (k + 1) R m') (fun n u => Q (n + 1) u)) :
    Runs p sys (St s pc k R m) Q := by
  obtain ⟨m', h⟩ := store_some (R.get a.toNat) hw
  exact Runs.step (Summary.store hf hl h) (rest m' h)

#trjitt_verify_axioms Reaches.trans
#trjitt_verify_axioms step_call
#trjitt_verify_axioms Summary.call
end Trjitt.Decompile.Summary
