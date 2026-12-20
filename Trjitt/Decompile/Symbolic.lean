import Trjitt.Decompile.Checkpoints
import Trjitt.Decompile.Memory

/-!
# Symbolic cutpoints inside compiled components

A successful transformer returns a proof indexed by the derived register
and byte expressions. Loads check their live inputs. Arithmetic and stores
derive their outputs by the reference equations, without testing the result
against a proposed balance. Calls and joins can use the enclosing graph.
-/
namespace Trjitt.Decompile
open Sbpf

abbrev Registers := Array UInt64

structure Symbolic (p : VerifiedProgram) (sys : SyscallHandler) (origin : StepOutcome)
    (b : ByteArray) (rs : Registers) where
  cursor : Cursor p sys origin
  data : cursor.vm.mem.input.data = b
  regs : cursor.vm.regs = rs

namespace Symbolic
variable {p : VerifiedProgram} {sys : SyscallHandler} {origin : StepOutcome}
  {b : ByteArray} {rs : Registers}

def initial (s : VmState) : Registers :=
  #[s.getReg 0, s.getReg 1, s.getReg 2, s.getReg 3, s.getReg 4, s.getReg 5,
    s.getReg 6, s.getReg 7, s.getReg 8, s.getReg 9, s.getReg 10]

def enter (x : Cursor p sys origin) :
    Except String (Symbolic p sys origin x.vm.mem.input.data (initial x.vm)) :=
  if h : x.vm.regs = initial x.vm then .ok ⟨x, rfl, h⟩ else .error "expected eleven registers"

private def applyRule (x : Symbolic p sys origin b rs) (i : Insn) (out : ByteArray)
    (regs : Registers) (rule : ∀ t, fetched p (some i) sys x.cursor.vm = .cont t →
      t.mem.input.data = out ∧ t.regs = regs) :
    Except String (Symbolic p sys origin out regs) :=
  let v := x.cursor.vm
  if h : p.insns[v.pc]? = some (some i) then
    match hl : x.cursor.left with
    | 0 => .error "short instruction fuel"
    | n+1 =>
      match hs : lower p (some i) sys v with
      | .halt c _ => .error s!"halt {repr c} at PC {v.pc}"
      | .cont t =>
        have hh : fetched p (some i) sys v = .cont t := by rw [← lower_eq]; exact hs
        have he : stepInsn p sys v = .cont t := by
          have hf : p.insns[v.pc]! = some i := by
            obtain ⟨lt, eq⟩ := getElem?_eq_some_iff.mp h
            rw [getElem!_pos p.insns v.pc lt, eq]
          rw [← fetch_eq, hf, hh]
        have link : origin = runFuel p sys n t := by
          rw [x.cursor.link, hl, runFuel, he]
        .ok ⟨⟨n, t, link⟩, (rule t hh).1, (rule t hh).2⟩
  else .error s!"expected {repr i} at PC {v.pc}"

/-- A stack or account read. Only this pre-state load is consulted. -/
def read (x : Symbolic p sys origin b rs) (d r : Reg) (off : Int16) (v : UInt64) :
    Except String (Symbolic p sys origin b (rs.set! d.toNat v)) :=
  let s := x.cursor.vm
  let a := s.getReg r + (Int64.ofInt off.toInt).toUInt64
  if hl : s.mem.loadWithCfg p.cfg .b8 a = some v then
    x.applyRule (.ldx .b8 d r off) _ _ (by
      intro t h
      dsimp only [s, a, VmState.getReg] at hl
      simp only [fetched, VmState.getReg, hl] at h
      split at h; · cases h
      split at h; · cases h
      cases h
      exact ⟨x.data, congrArg (fun a : Registers => a.set! d.toNat v) x.regs⟩)
  else .error s!"unexpected live value at PC {s.pc}"

def alu (x : Symbolic p sys origin b rs) (op : AluOp) (d r : Reg) :
    Except String (Symbolic p sys origin b
      (rs.set! d.toNat ((evalAlu64 p.version op false rs[d.toNat]! rs[r.toNat]!).getD 0))) :=
  x.applyRule (.alu64Reg op d r) _ _ (by
    intro t h
    simp only [fetched, VmState.getReg, x.regs] at h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    rename_i val hv
    cases h
    rw [hv]
    exact ⟨x.data, rfl⟩)

def imm (x : Symbolic p sys origin b rs) (op : AluOp) (d : Reg) (v : Int32) :
    Except String (Symbolic p sys origin b
      (rs.set! d.toNat ((evalAlu64 p.version op true rs[d.toNat]! (sext32To64 v)).getD 0))) :=
  x.applyRule (.alu64Imm op d v) _ _ (by
    intro t h
    simp only [fetched, VmState.getReg, x.regs] at h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    rename_i val hv
    cases h
    rw [hv]
    exact ⟨x.data, rfl⟩)

/-- Branch joins can take either edge. Subsequent fetches constrain the successor. -/
def branch (x : Symbolic p sys origin b rs) : Except String (Symbolic p sys origin b rs) :=
  match p.insns[x.cursor.vm.pc]?.join with
  | some (.jcc64Imm c d off v) =>
    x.applyRule (.jcc64Imm c d off v) _ _ (by
      intro t h
      simp only [fetched] at h
      split at h; · cases h
      split at h; · cases h
      cases h
      exact ⟨x.data, x.regs⟩)
  | some (.jcc64Reg c d r off) =>
    x.applyRule (.jcc64Reg c d r off) _ _ (by
      intro t h
      simp only [fetched] at h
      split at h; · cases h
      split at h; · cases h
      cases h
      exact ⟨x.data, x.regs⟩)
  | _ => .error "expected conditional jump"

/-- Stack lookup precedes input lookup. With frame gaps enabled, a miss
must also clear the guard fault before the input mapping is reachable. -/
def missesStack (cfg : AgaveConfig) (stack : MemRegion) (a : UInt64) : Bool :=
  if cfg.enableStackFrameGaps then
    (stack.offsetOfGapped cfg.stackFrameSize a 8).isNone && !stack.isStackGapFault cfg a 8
  else (stack.offsetOf a 8).isNone

theorem store_input {cfg : AgaveConfig} {m : GuestMem} {a : UInt64} {pos : Nat}
    (hs : missesStack cfg m.stack a) (hi : m.input.offsetOf a 8 = some pos)
    (hw : m.input.writable = true) (v : UInt64) :
    m.storeWithCfg cfg .b8 a v =
      some { m with input := { m.input with data := write64 m.input.data pos v } } := by
  cases hg : cfg.enableStackFrameGaps <;>
    simp [missesStack, hg] at hs
  · simp [GuestMem.storeWithCfg, hg, GuestMem.store, MemWidth.bytes, hs, hi, hw, write64]
  · simp [GuestMem.storeWithCfg, hg, MemWidth.bytes, hs.1, hs.2, hi, hw, write64]

#trjitt_verify_axioms store_input

def write (x : Symbolic p sys origin b rs) (d r : Reg) (off : Int16) (pos : Nat) :
    Except String (Symbolic p sys origin (write64 b pos rs[r.toNat]!) rs) :=
  let s := x.cursor.vm
  let a := s.getReg d + (Int64.ofInt off.toInt).toUInt64
  if h : missesStack p.cfg s.mem.stack a ∧
      s.mem.input.offsetOf a 8 = some pos ∧ s.mem.input.writable = true then
    x.applyRule (.stx .b8 d r off) _ _ (by
      intro t he
      obtain ⟨hs, hi, hw⟩ := h
      dsimp only [s, a, VmState.getReg] at hs hi hw
      simp only [fetched, VmState.getReg, store_input hs hi hw] at he
      split at he; · cases he
      split at he; · cases he
      cases he
      simp only [write64, VmState.getReg, x.regs, x.data, and_self])
  else .error s!"unexpected store target at PC {s.pc}"

#trjitt_verify_axioms read
#trjitt_verify_axioms alu
#trjitt_verify_axioms write
end Symbolic
end Trjitt.Decompile
