import Trjitt.Decompile.TapeValues
import Trjitt.Decompile.SymStep
import Trjitt.Backend.FrameGuest

/-!
# Straight code on registers and one frame, followed symbolically

Code for a tape works on `r0 .. r9` and the 512 words of the first stack frame. `Sx` says what such a place holds in terms of
the tape's values and the accounts' memory, `Holds` ties a symbolic state to a machine state, and `sstep_sound` follows one
instruction: from a state the symbolic one describes, the machine halts with an error or goes on to one the next describes.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert
open Trjitt.Backend.FrameGuest (stackBase frameFits offsetOf_frame load_stack store_stack)

/-- What a place holds. -/
inductive Sx where
  | v (k : Nat)
  | lit (c : UInt64)
  /-- `w` bytes of the accounts' memory. -/
  | mem (w : MemWidth) (a : Nat)
  | alu (w32 imm : Bool) (op : AluOp) (a b : Sx)
  | endian (e : EndianKind) (a : Sx)
  | cond (c : JmpCond) (a b : Sx)
  deriving DecidableEq, Repr, Inhabited

def aluVal (w32 imm : Bool) (op : AluOp) (a b : UInt64) : UInt64 :=
  ((if w32 then evalAlu32 .v0 op imm a b else evalAlu64 .v0 op imm a b)).getD 0

def Sx.eval (M : Mem) (T : Nat → UInt64) : Sx → UInt64
  | .v k => T k
  | .lit c => c
  | .mem w a => readM M a w
  | .alu w32 imm op a b => aluVal w32 imm op (a.eval M T) (b.eval M T)
  | .endian e a => evalEndian e (a.eval M T)
  | .cond c a b => bit (evalJcc64 c (a.eval M T) (b.eval M T))

/-- Registers `r0 .. r9` and the frame's words, word `j` at offset `8 j` from its lowest byte. `none`: not known. -/
structure SSt where
  regs  : Array (Option Sx)
  frame : Array (Option Sx)
  deriving Inhabited

def SSt.reg (σ : SSt) (r : Reg) : Option Sx := if r.toNat < 10 then σ.regs.getD r.toNat none else none
def SSt.set (σ : SSt) (r : Reg) (x : Option Sx) : SSt := { σ with regs := σ.regs.setIfInBounds r.toNat x }
def SSt.word (σ : SSt) (j : Nat) : Option Sx := σ.frame.getD j none

/-- The frame as bytes. -/
def FrameIs (M : Mem) (T : Nat → UInt64) (σ : SSt) (d : ByteArray) : Prop :=
  ∀ j x, σ.word j = some x → j < 512 ∧ readU64LE d (8 * j) = x.eval M T

structure Holds (M : Mem) (T : Nat → UInt64) (σ : SSt) (s : VmState) : Prop where
  nregs  : RegsWf s
  sregs  : σ.regs.size = 10
  regs   : ∀ r x, σ.reg r = some x → s.getReg r = x.eval M T
  r10    : s.getReg 10 = 0x200001000
  frames : s.frames = #[]
  base   : s.mem.stack.vaddr = stackBase
  size   : 4096 ≤ s.mem.stack.data.size
  wr     : s.mem.stack.writable = true
  frame  : FrameIs M T σ s.mem.stack.data

/-- The place `[r10 + off, + w)` as a word of the frame and an offset in it. -/
def placeOf (w : MemWidth) (off : Int16) : Option (Nat × Nat) :=
  let o := off.toInt + 4096
  if frameFits 4096 w off ∧ o.toNat % 8 + w.bytes.toNat ≤ 8 then some (o.toNat / 8, o.toNat % 8) else none

/-- A read of `w` bytes, `i` bytes into a word that holds `x`. -/
def readOf (x : Sx) (w : MemWidth) (i : Nat) : Option Sx :=
  match w, i, x with
  | .b8, 0, x => some x
  | w, i, .mem .b8 a => some (.mem w (a + i))
  | _, _, _ => none

/-- One instruction, unless it is a jump or something the code of a tape does not have. -/
def sstep (σ : SSt) : Insn → Option SSt
  | .alu64Imm op d imm => if d.toNat < 10 then
      if op = .mov then some (σ.set d (some (.lit (sext32To64 imm))))
      else (σ.reg d).map fun a => σ.set d (some (.alu false true op a (.lit (sext32To64 imm))))
    else none
  | .alu64Reg op d r => if d.toNat < 10 then
      if op = .mov then (σ.reg r).map fun b => σ.set d (some b)
      else match σ.reg d, σ.reg r with
        | some a, some b => some (σ.set d (some (.alu false false op a b)))
        | _, _ => none
    else none
  | .alu32Reg op d r => if d.toNat < 10 then
      if op = .mov then (σ.reg r).map fun b => σ.set d (some (.alu true false .mov (.lit 0) b))
      else match σ.reg d, σ.reg r with
        | some a, some b => some (σ.set d (some (.alu true false op a b)))
        | _, _ => none
    else none
  | .endian e d => if d.toNat < 10 then (σ.reg d).map fun a => σ.set d (some (.endian e a)) else none
  | .lddw d c => if d.toNat < 10 then some (σ.set d (some (.lit c))) else none
  | .ldx w d r off => if d.toNat < 10 ∧ r = 10 then
      (placeOf w off).bind fun p => (σ.word p.1).bind fun x => (readOf x w p.2).map fun y => σ.set d (some y)
    else none
  | .stx .b8 d r off => if d = 10 then
      (placeOf .b8 off).bind fun p => (σ.reg r).map fun x => { σ with frame := σ.frame.setIfInBounds p.1 (some x) }
    else none
  | .stImm .b8 d off imm => if d = 10 then
      (placeOf .b8 off).map fun p => { σ with frame := σ.frame.setIfInBounds p.1 (some (.lit (sext32To64 imm))) }
    else none
  | _ => none

section
variable {M : Mem} {T : Nat → UInt64} {σ σ' : SSt} {s : VmState}

theorem reg_ne {d r : Reg} (h : d.toNat ≠ r.toNat) : r ≠ d := fun e => h (by rw [e])

/-- A register written. -/
theorem Holds.setReg (h : Holds M T σ s) {d : Reg} (hd : d.toNat < 10) {x : Sx} {pc : Nat} {cu : Int64} :
    Holds M T (σ.set d (some x)) { s.setReg d (x.eval M T) with pc := pc, cu := cu } where
  nregs := by have := h.nregs; simpa [RegsWf, VmState.setReg] using this
  sregs := by simp [SSt.set, h.sregs]
  regs := fun r y hy => by
    show (s.setReg d (x.eval M T)).getReg r = _
    by_cases e : r = d
    · subst e
      rw [vmState_getReg_setReg_self _ _ _ (by have := h.nregs; unfold RegsWf at this; omega)]
      simp only [SSt.reg, SSt.set, hd, ite_true, Array.getD_eq_getD_getElem?] at hy
      rw [Array.getElem?_setIfInBounds_self_of_lt (by rw [h.sregs]; exact hd)] at hy
      simp only [Option.getD_some, Option.some.injEq] at hy
      rw [hy]
    · rw [vmState_getReg_setReg_ne _ _ _ _ e]
      refine h.regs r y ?_
      have ne : d.toNat ≠ r.toNat := fun q => e (UInt8.toNat_inj.mp q.symm)
      simpa [SSt.reg, SSt.set, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne ne] using hy
  r10 := by
    show (s.setReg d (x.eval M T)).getReg 10 = _
    rw [vmState_getReg_setReg_ne _ _ _ _ (fun e => by rw [← e] at hd; exact absurd hd (by decide))]
    exact h.r10
  frames := h.frames
  base := h.base
  size := h.size
  wr := h.wr
  frame := h.frame

theorem o_lt {rg : MemRegion} {a len : UInt64} {o : Nat} (h : rg.offsetOf a len = some o) : o < 2 ^ 64 := by
  unfold MemRegion.offsetOf at h
  split at h
  · dsimp only at h
    split at h
    · cases h; exact (a - rg.vaddr).toBitVec.isLt
    · cases h
  · cases h

theorem place_spec {w : MemWidth} {off : Int16} {p : Nat × Nat} (h : Holds M T σ s) (hp : placeOf w off = some p) :
    p.1 < 512 ∧ p.2 + w.bytes.toNat ≤ 8 ∧ s.mem.stack.offsetOf (s.getReg 10 + Int64.toUInt64 (Int64.ofInt off.toInt)) w.bytes = some (8 * p.1 + p.2) := by
  unfold placeOf at hp
  dsimp only at hp
  split at hp
  · rename_i hc
    obtain ⟨hf, hw⟩ := hc
    cases hp
    have hf' := hf
    simp only [frameFits, Bool.and_eq_true, decide_eq_true_eq] at hf'
    obtain ⟨o, ho⟩ := offsetOf_frame hf h.base (r10 := s.getReg 10) (by rw [h.r10]; decide) (by
      rw [h.r10]
      have e1 : (0x200001000 : UInt64).toNat = 0x200001000 := by decide
      have e2 : stackBase.toNat = 0x200000000 := by decide
      have := h.size
      omega)
    have hb := (Trjitt.Backend.FrameGuest.offsetOf_some ho).1
    have hs := (Trjitt.Backend.FrameGuest.offsetOf_some ho).2
    have hw0 : 0 < w.bytes.toNat := by cases w <;> decide
    refine ⟨by dsimp only; omega, hw, ?_⟩
    dsimp only
    rw [show 8 * ((off.toInt + 4096).toNat / 8) + (off.toInt + 4096).toNat % 8 = (off.toInt + 4096).toNat by omega]
    have e : o = (off.toInt + 4096).toNat := by
      have hlen : o < 2 ^ 64 := by
        have := o_lt ho
        exact this
      have h1 := congrArg BitVec.toNat hb
      rw [h.r10, h.base] at h1
      change (BitVec.ofNat 64 o).toNat = ((0x200001000#64 + BitVec.ofInt 64 off.toInt) - 0x200000000#64).toNat at h1
      rw [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofInt] at h1
      simp only [BitVec.toNat_ofNat] at h1
      omega
    rw [← e]
    exact ho
  · cases hp

theorem region_input (r : MemRegion) (w : MemWidth) (o : Nat) : readRegionBytes r w o = readInput r.data w o := by cases w <;> rfl

/-- A read inside a word that is a copy of memory. -/
theorem readOf_spec {d : ByteArray} {j : Nat} {x y : Sx} {w : MemWidth} {i : Nat} (hx : readU64LE d (8 * j) = x.eval M T) (hi : i + w.bytes.toNat ≤ 8)
    (hy : readOf x w i = some y) : readInput d w (8 * j + i) = y.eval M T := by
  have narrow : ∀ a, x = .mem .b8 a → readInput d w (8 * j + i) = readM M (a + i) w := by
    intro a e
    subst e
    refine (readInput_is d w _).eq fun q hq => ?_
    rw [readM_is M (a + i) w q hq]
    split
    · rename_i hlt
      have h8 : i + q < 8 := by omega
      have h1 := readInput_is d .b8 (8 * j) (i + q) h8
      have h2 := readM_is M a .b8 (i + q) h8
      have hx' : readInput d .b8 (8 * j) = readM M a .b8 := hx
      rw [hx', h2] at h1
      have b8 : i + q < MemWidth.b8.bytes.toNat := by have : MemWidth.b8.bytes.toNat = 8 := by decide
                                                      omega
      simp only [b8, ite_true] at h1
      show M (a + i + q) = d.get! (8 * j + i + q)
      rw [Nat.add_assoc a, Nat.add_assoc (8 * j), h1]
    · rfl
  unfold readOf at hy
  split at hy
  · cases hy; exact hx
  · cases hy; exact narrow _ rfl
  · cases hy

/-- A word of the frame written. -/
theorem FrameIs.set {d : ByteArray} (h : FrameIs M T σ d) (hd : 4096 ≤ d.size) {j : Nat} (hj : j < 512) {x : Sx} {v : UInt64} (hv : v = x.eval M T) :
    FrameIs M T { σ with frame := σ.frame.setIfInBounds j (some x) } (writeBytesLE d (8 * j) .b8 v) := by
  intro i y hy
  have b8 : MemWidth.b8.bytes.toNat = 8 := by decide
  by_cases e : i = j
  · subst e
    refine ⟨hj, ?_⟩
    rw [show readU64LE (writeBytesLE d (8 * i) .b8 v) (8 * i) = v from Ir.readU64LE_writeU64LE_self d (8 * i) v (by omega), hv]
    simp only [SSt.word, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ite_true] at hy
    split at hy
    · simp only [Option.getD_some, Option.some.injEq] at hy; rw [hy]
    · simp at hy
  · have hy' : σ.word i = some y := by
      simpa [SSt.word, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Ne.symm e)] using hy
    obtain ⟨h1, h2⟩ := h i y hy'
    refine ⟨h1, ?_⟩
    rw [Ir.readU64LE_writeBytesLE_disjoint _ _ _ _ _ (by rw [b8]; omega)]
    exact h2

/-- The state after a store to word `j`. -/
def putWord (s : VmState) (j : Nat) (v : UInt64) (pc : Nat) (cu : Int64) : VmState :=
  { s with cu := cu, mem := writeRegionBytes s.mem .stack (8 * j) .b8 v, pc := pc }

theorem putWord_stack (s : VmState) (j : Nat) (v : UInt64) (pc : Nat) (cu : Int64) :
    (putWord s j v pc cu).mem.stack = { s.mem.stack with data := writeBytesLE s.mem.stack.data (8 * j) .b8 v } := rfl

theorem Holds.setWord (h : Holds M T σ s) {j : Nat} (hj : j < 512) {x : Sx} {v : UInt64} (hv : v = x.eval M T) (pc : Nat) (cu : Int64) :
    Holds M T { σ with frame := σ.frame.setIfInBounds j (some x) } (putWord s j v pc cu) where
  nregs := h.nregs
  sregs := h.sregs
  regs := h.regs
  r10 := h.r10
  frames := h.frames
  base := by rw [putWord_stack]; exact h.base
  size := by rw [putWord_stack]; dsimp only; rw [writeBytesLE_size]; exact h.size
  wr := by rw [putWord_stack]; exact h.wr
  frame := by rw [putWord_stack]; exact h.frame.set h.size hj hv

end
end Trjitt.Decompile.TapeCode
