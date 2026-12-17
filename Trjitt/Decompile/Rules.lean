import Trjitt.Decompile.Fetch

/-!
# Composable rules for paths over a contiguous Solana input

A snapshot names exactly the mutable components. The frame supplies the rest
of the machine, including the stack contents and all other memory regions.
Every edge must continue for every syscall handler. The final exit is a
separate rule so a path can also be used as a prefix with arbitrary fuel left.
-/

namespace Trjitt.Decompile
open Sbpf

abbrev base : UInt64 := 0x400000000

structure Snap where
  pc : Nat
  regs : Array UInt64
  data : ByteArray

def Snap.vm (s : Snap) (frame : VmState) (cu : Int64) : VmState :=
  { frame with pc := s.pc, regs := s.regs, cu, frames := #[]
               mem := { frame.mem with input := ⟨base, s.data, true⟩ } }

def StackBelow (f : VmState) : Prop :=
  f.mem.stack.vaddr.toNat + 2 * f.mem.stack.data.size ≤ base.toNat

def Edge (p : VerifiedProgram) (s t : Snap) : Prop :=
  ∀ (sys : SyscallHandler) (f : VmState) (cu : Int64), StackBelow f →
    0 < cu →
    stepInsn p sys (s.vm f cu) = .cont (t.vm f (cu - 1))

def Path (p : VerifiedProgram) (s : Snap) (n : Nat) (t : Snap) : Prop :=
  ∀ (sys : SyscallHandler) (f : VmState) (cu : Int64) (fuel : Nat), StackBelow f →
    (n : Int) ≤ cu.toInt →
    runFuel p sys (fuel + n) (s.vm f cu) =
      runFuel p sys fuel (t.vm f (cu - Int64.ofInt n))

variable {p : VerifiedProgram} {s t u : Snap} {n : Nat}

theorem Path.done (p : VerifiedProgram) (s : Snap) : Path p s 0 s := by
  intro sys f cu fuel _ _
  simp [show Int64.ofInt 0 = 0 from rfl]

private theorem tick {cu : Int64} (h : ((n + 1 : Nat) : Int) ≤ cu.toInt) :
    0 < cu ∧ (n : Int) ≤ (cu - 1).toInt ∧
      cu - 1 - Int64.ofInt n = cu - Int64.ofInt (n + 1 : Nat) := by
  have hl := cu.toInt_lt
  refine ⟨Int64.lt_iff_toInt_lt.mpr (by change (0 : Int) < _; omega), ?_, ?_⟩
  · rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl,
        Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  · rw [Int64.sub_sub, Int64.add_comm, Int.natCast_add, Int64.ofInt_add]
    rfl

theorem Edge.cons (e : Edge p s t) (rest : Path p t n u) : Path p s (n + 1) u := by
  intro sys f cu fuel hf hc
  obtain ⟨hp, hn, he⟩ := tick hc
  rw [← Nat.add_assoc, runFuel, e sys f cu hf hp, ← he]
  exact rest sys f (cu - 1) fuel hf hn

def Returns (p : VerifiedProgram) (s : Snap) (n : Nat) (t : Snap) : Prop :=
  ∀ (sys : SyscallHandler) (f : VmState) (cu : Int64) (fuel : Nat), StackBelow f →
    (n : Int) ≤ cu.toInt →
    runFuel p sys (fuel + n) (s.vm f cu) =
      .halt .ok (t.vm f (cu - Int64.ofInt n))

theorem Path.exit (path : Path p s n t) (h : Fetch p t.pc .exit) :
    Returns p s (n + 1) t := by
  intro sys f cu fuel hf hc
  have hn : (n : Int) ≤ cu.toInt := by omega
  have hlt := cu.toInt_lt
  have hpos : ¬cu - Int64.ofInt n ≤ 0 := by
    have hcast : (Int64.ofInt n).toInt = n := by
      rw [Int64.toInt_ofInt]
      apply Int.bmod_eq_of_le <;> unfold Int64.size <;> omega
    rw [Int64.le_iff_toInt_le, Int64.toInt_sub, hcast, Int.bmod_eq_of_le (by omega) (by omega)]
    change ¬_ ≤ (0 : Int)
    omega
  rw [Nat.add_comm n, ← Nat.add_assoc, path sys f cu (fuel + 1) hf hn, runFuel]
  simp only [stepInsn, Snap.vm, hpos, ↓reduceIte, Nat.not_le.mpr h.1, h.2]
  rw [Int64.sub_sub, Int.natCast_add, Int64.ofInt_add, Int64.add_comm]
  rfl

def Snap.get (s : Snap) (r : Reg) := s.regs[r.toNat]!
def Snap.put (s : Snap) (r : Reg) (v : UInt64) : Snap :=
  { s with pc := s.pc + 1, regs := s.regs.set! r.toNat v }

def Snap.jump (s : Snap) (off : Int16) (taken : Bool) : Snap :=
  { s with pc := if taken then jumpTargetPc s.pc off else s.pc + 1 }

variable {op : AluOp} {d r : Reg} {imm : Int32} {v : UInt64} {c : JmpCond}
  {off : Int16} {taken : Bool} {w : MemWidth} {i : Nat}

private theorem positive {cu : Int64} (h : 0 < cu) : ¬cu ≤ 0 :=
  fun hl => Int.not_le_of_gt (Int64.lt_iff_toInt_lt.mp h) (Int64.le_iff_toInt_le.mp hl)

local macro "fetch_step" h:ident : tactic =>
  `(tactic| (
    intro sys f cu hf hc
    have hcu := positive hc
    dsimp only [Snap.vm]
    rw [stepInsn, ite_eq_right hcu, ite_eq_right (Nat.not_le.mpr $h.1), $h.2]
    dsimp only [VmState.getReg, Insn.slots]
  ))

theorem aluI (h : Fetch p s.pc (.alu64Imm op d imm))
    (hv : evalAlu64 p.version op true (s.get d) (sext32To64 imm) = some v) :
    Edge p s (s.put d v) := by
  fetch_step h
  unfold Snap.get at hv
  rw [hv]
  rfl

theorem aluR (h : Fetch p s.pc (.alu64Reg op d r))
    (hv : evalAlu64 p.version op false (s.get d) (s.get r) = some v) :
    Edge p s (s.put d v) := by
  fetch_step h
  unfold Snap.get at hv
  rw [hv]
  rfl

theorem branchI (h : Fetch p s.pc (.jcc64Imm c d off imm))
    (hb : evalJcc64 c (s.get d) (sext32To64 imm) = taken) :
    Edge p s (s.jump off taken) := by
  fetch_step h
  unfold Snap.get at hb
  rw [hb]
  rfl

theorem branchR (h : Fetch p s.pc (.jcc64Reg c d r off))
    (hb : evalJcc64 c (s.get d) (s.get r) = taken) :
    Edge p s (s.jump off taken) := by
  fetch_step h
  unfold Snap.get at hb
  rw [hb]
  rfl

theorem neutralI (h : Fetch p s.pc (.jcc64Imm c d off imm))
    (same : jumpTargetPc s.pc off = s.pc + 1) :
    Edge p s { s with pc := s.pc + 1 } := by
  have e := branchI (s := s) h rfl
  simpa only [Snap.jump, same, ite_self] using e

theorem neutralR (h : Fetch p s.pc (.jcc64Reg c d r off))
    (same : jumpTargetPc s.pc off = s.pc + 1) :
    Edge p s { s with pc := s.pc + 1 } := by
  have e := branchR (s := s) h rfl
  simpa only [Snap.jump, same, ite_self] using e

def readInput (b : ByteArray) (w : MemWidth) (i : Nat) : UInt64 :=
  match w with
  | .b1 => (b.get! i).toUInt64
  | .b2 => (readU16LE b i).toUInt64
  | .b4 => (readU32LE b i).toUInt64
  | .b8 => readU64LE b i

def addr (s : Snap) (r : Reg) (off : Int16) :=
  s.get r + (Int64.ofInt off.toInt).toUInt64

private theorem translate {f : VmState} (hf : StackBelow f)
    (bound : base.toNat + i < UInt64.size) (fit : i + w.bytes.toNat ≤ s.data.size) :
    f.mem.stack.offsetOf (base + UInt64.ofNat i) w.bytes = none ∧
    (MemRegion.mk base s.data true).offsetOf (base + UInt64.ofNat i) w.bytes = some i := by
  have he := uint64_add_toNat_of_lt base i bound
  have ha : base ≤ base + UInt64.ofNat i := UInt64.le_iff_toNat_le.mpr (by omega)
  have := (memWidth_bytes_pos w).1
  unfold StackBelow at hf
  constructor
  · unfold MemRegion.offsetOf
    split
    · rename_i h
      dsimp only
      rw [uint64_sub_toNat_of_le h, ite_eq_right (by omega)]
    · rfl
  · dsimp only [MemRegion.offsetOf]
    rw [ite_eq_left ha, uint64_sub_toNat_of_le ha, he, Nat.add_sub_cancel_left, ite_eq_left fit]

private theorem beyondStack {f : VmState} (hf : StackBelow f)
    (cfg : AgaveConfig) (bound : base.toNat + i < UInt64.size)
    (plain : f.mem.stack.offsetOf (base + UInt64.ofNat i) w.bytes = none) :
    f.mem.stack.offsetOfGapped cfg.stackFrameSize (base + UInt64.ofNat i) w.bytes = none ∧
    f.mem.stack.isStackGapFault cfg (base + UInt64.ofNat i) w.bytes = false := by
  let a := base + UInt64.ofNat i
  let r := f.mem.stack
  let d := (a - r.vaddr).toNat
  let k := cfg.stackFrameSize
  have ha : r.vaddr ≤ a := by
    rw [UInt64.le_iff_toNat_le]
    unfold a r
    rw [uint64_add_toNat_of_lt _ _ bound]
    unfold StackBelow at hf
    omega
  have hd : 2 * r.data.size ≤ d := by
    unfold d
    rw [uint64_sub_toNat_of_le ha]
    unfold a r
    rw [uint64_add_toNat_of_lt _ _ bound]
    unfold StackBelow at hf
    omega
  change r.offsetOfGapped k a w.bytes = none ∧ r.isStackGapFault cfg a w.bytes = false
  constructor
  · dsimp only [MemRegion.offsetOfGapped]
    split
    · exact plain
    split
    · rfl
    rename_i he
    have even : d / k % 2 = 0 := by
      have : ¬d / k % 2 = 1 := fun h => he (by rw [Bool.or_eq_true]; exact .inl (beq_iff_eq.mpr h))
      omega
    have heq : d / k = 2 * (d / k / 2) := by omega
    have hmul := Nat.div_add_mod d k
    rw [heq, Nat.mul_left_comm, Nat.mul_comm k] at hmul
    have := (memWidth_bytes_pos w).1
    exact ite_eq_right (by change ¬(d / k / 2 * k + d % k + w.bytes.toNat ≤ r.data.size); omega)
  · unfold MemRegion.isStackGapFault
    split
    · rfl
    exact ite_eq_right (Nat.not_lt.mpr hd)

theorem load (h : Fetch p s.pc (.ldx w d r off))
    (ha : addr s r off = base + UInt64.ofNat i) (bound : base.toNat + i < UInt64.size)
    (fit : i + w.bytes.toNat ≤ s.data.size) :
    Edge p s (s.put d (readInput s.data w i)) := by
  intro sys f cu hf hc
  obtain ⟨hs, hi⟩ := translate hf bound fit
  obtain ⟨hg, hn⟩ := beyondStack hf p.cfg bound hs
  have hl : (s.vm f cu).mem.loadWithCfg p.cfg w (addr s r off) = some (readInput s.data w i) := by
    cases cfg : p.cfg.enableStackFrameGaps <;>
      simp only [GuestMem.loadWithCfg, cfg, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, GuestMem.load, Snap.vm, ha, hs, hg, hn, hi] <;> cases w <;> rfl
  have hcu := positive hc
  dsimp only [Snap.vm] at hl ⊢
  rw [stepInsn, ite_eq_right hcu, ite_eq_right (Nat.not_le.mpr h.1), h.2]
  dsimp only [VmState.getReg, Insn.slots]
  unfold addr Snap.get at hl
  rw [hl]
  rfl

theorem store (h : Fetch p s.pc (.stx w d r off))
    (ha : addr s d off = base + UInt64.ofNat i) (bound : base.toNat + i < UInt64.size)
    (fit : i + w.bytes.toNat ≤ s.data.size) :
    Edge p s { s with pc := s.pc + 1, data := writeBytesLE s.data i w (s.get r) } := by
  intro sys f cu hf hc
  obtain ⟨hs, hi⟩ := translate hf bound fit
  obtain ⟨hg, hn⟩ := beyondStack hf p.cfg bound hs
  let m := (s.vm f cu).mem
  have hl : m.storeWithCfg p.cfg w (addr s d off) (s.get r) =
      some { m with input := ⟨base, writeBytesLE s.data i w (s.get r), true⟩ } := by
    cases cfg : p.cfg.enableStackFrameGaps <;>
      simp only [GuestMem.storeWithCfg, cfg, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, GuestMem.store, m, Snap.vm, ha, hs, hg, hn, hi]
  have hcu := positive hc
  dsimp only [m, Snap.vm] at hl ⊢
  rw [stepInsn, ite_eq_right hcu, ite_eq_right (Nat.not_le.mpr h.1), h.2]
  dsimp only [VmState.getReg, Insn.slots]
  unfold addr Snap.get at hl
  rw [hl]
  rfl

theorem storeImm {imm : Int32} (h : Fetch p s.pc (.stImm w d off imm))
    (ha : addr s d off = base + UInt64.ofNat i) (bound : base.toNat + i < UInt64.size)
    (fit : i + w.bytes.toNat ≤ s.data.size) :
    Edge p s { s with pc := s.pc + 1, data := writeBytesLE s.data i w (sext32To64 imm) } := by
  intro sys f cu hf hc
  obtain ⟨hs, hi⟩ := translate hf bound fit
  obtain ⟨hg, hn⟩ := beyondStack hf p.cfg bound hs
  let m := (s.vm f cu).mem
  have hl : m.storeWithCfg p.cfg w (addr s d off) (sext32To64 imm) =
      some { m with input := ⟨base, writeBytesLE s.data i w (sext32To64 imm), true⟩ } := by
    cases cfg : p.cfg.enableStackFrameGaps <;>
      simp only [GuestMem.storeWithCfg, cfg, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, GuestMem.store, m, Snap.vm, ha, hs, hg, hn, hi]
  have hcu := positive hc
  dsimp only [m, Snap.vm] at hl ⊢
  rw [stepInsn, ite_eq_right hcu, ite_eq_right (Nat.not_le.mpr h.1), h.2]
  dsimp only [VmState.getReg, Insn.slots]
  unfold addr Snap.get at hl
  rw [hl]

theorem jump (h : Fetch p s.pc (.ja off)) : Edge p s { s with pc := jumpTargetPc s.pc off } := by
  intro sys f cu hf hc
  have hcu := positive hc
  dsimp only [Snap.vm]
  rw [stepInsn, ite_eq_right hcu, ite_eq_right (Nat.not_le.mpr h.1), h.2]

/-- The two-slot load of a 64-bit immediate. -/
theorem wide (h : Fetch p s.pc (.lddw d v)) :
    Edge p s { s with pc := s.pc + 2, regs := s.regs.set! d.toNat v } := by
  fetch_step h
  rfl

#trjitt_verify_axioms storeImm
#trjitt_verify_axioms wide
#trjitt_verify_axioms Path.exit
end Trjitt.Decompile
