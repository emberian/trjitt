-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64FundedDivCode

/-! # Decoded hot blocks, with relative PCs and an absolute nested call -/
set_option autoImplicit false
namespace Trjitt.Backend.Arm64FundedUdiv128
open Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile Trjitt.Decompile.Summary
open Trjitt.Decompile.Udiv128 Arm64FundedTrace

abbrev Row := Nat × List Insn

def matchesAt (p : VerifiedProgram) (pc : Nat) : List Insn → Bool
  | [] => true
  | x::xs => decide (pc < p.numSlots ∧ p.insns[pc]! = some x) && matchesAt p (pc+x.slots) xs

def accepts (p : VerifiedProgram) (f : Nat) (rows : List Row) :=
  rows.all fun x => matchesAt p (f+x.1) x.2

def simple : Insn → Bool
  | .alu64Imm .. | .alu64Reg .. | .lddw .. | .stx .b8 .. | .ldx .. => true
  | _ => false

def next (p : VerifiedProgram) (r : Regs) (m : GuestMem) (x : Insn) :=
  match edge p 0 r m (some x) with
  | .next _ u v => (u,v)
  | _ => (r,m)

def out (p : VerifiedProgram) (xs : List Insn) (r : Regs) (m : GuestMem) :=
  xs.foldl (fun z x => next p z.1 z.2 x) (r,m)

def width (xs : List Insn) := (xs.map Insn.slots).sum

variable {p : VerifiedProgram} {i f j k n : Nat} {xs : List Insn} {r u : Regs} {m v : GuestMem}

theorem row {rows : List Row} (h : accepts p f rows) (i : Nat) (xs : List Insn)
    (e : (i,xs) ∈ rows := by repeat' first | exact List.Mem.head _ | refine List.Mem.tail _ ?_) : matchesAt p (f+i) xs :=
  List.all_eq_true.mp h _ e

theorem single {x : Insn} (h : matchesAt p i [x]) : Fetch p i x :=
  by unfold Fetch; exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem straight (h : matchesAt p i xs) (hs : xs.all simple) (r : Regs) (m : GuestMem) :
    Leg p i r m xs.length (i+width xs) (out p xs r m).1 (out p xs r m).2 := by
  induction xs generalizing i r m with
  | nil => exact fun t => t
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hs,hr⟩ := Bool.and_eq_true_iff.mp (show (simple x && xs.all simple) = true from hs)
    have he : edge p i r m (some x) =
        .next (i+x.slots) (next p r m x).1 (next p r m x).2 := by
      cases x with
      | stx w d a o => cases w <;> first | rfl | contradiction
      | _ => first | rfl | contradiction
    intro k a b t
    have hf : Fetch p i x := by unfold Fetch; exact of_decide_eq_true hx
    change Path p i r m (k + (xs.length + 1)) a b
    rw [← Nat.add_assoc]
    apply Path.step (j := i+x.slots) (u := (next p r m x).1) (v := (next p r m x).2)
    · rw [front,hf.2]; exact he
    apply ih ht hr
    rw [Nat.add_assoc]
    exact t

theorem go {a b : Nat} {R : Regs} {M : GuestMem} (h : Leg p i r m a j u v)
    (tail : Path p j u v b R M) : Path p i r m (b+a) R M := h tail

theorem take {x : Insn} {R : Regs} {M : GuestMem} (h : matchesAt p i [x])
    (he : edge p i r m (some x) = .next j u v) (tail : Path p j u v n R M) :
    Path p i r m (n+1) R M := .step (by rw [front,(single h).2]; exact he) tail

#trjitt_verify_axioms row
#trjitt_verify_axioms single
#trjitt_verify_axioms straight
#trjitt_verify_axioms go
#trjitt_verify_axioms take


-- Hot instructions only. Cold edges remain covered by certifyAt.
def l0 : List Insn :=
  [.alu64Reg .mov 0 1, .alu64Reg .mov 1 3, .alu64Imm .and 1 64]
def l3 : List Insn :=
  [.jcc64Imm .ne 1 11 0]
def l4 : List Insn :=
  [.jcc64Imm .eq 3 14 0]
def l5 : List Insn :=
  [.alu64Reg .mov 1 3, .alu64Imm .and 1 63, .alu64Reg .lsh 2 1,
   .alu64Imm .neg 3 0, .alu64Imm .and 3 63, .alu64Reg .mov 4 0,
   .alu64Reg .rsh 4 3, .alu64Reg .or 2 4, .alu64Reg .lsh 0 1]
def l14 : List Insn :=
  [.ja 4]
def l15 : List Insn :=
  [.alu64Imm .and 3 63, .alu64Reg .mov 2 0, .alu64Reg .lsh 2 3,
   .alu64Imm .mov 0 0]
def l19 : List Insn :=
  [.alu64Reg .mov 1 2]
def l20 : List Insn :=
  [.exit]
def lRows : List Row :=
  [(0,l0), (3,l3), (4,l4), (5,l5), (14,l14), (15,l15), (19,l19),
   (20,l20)]

def r0 : List Insn :=
  [.alu64Reg .mov 0 1, .alu64Reg .mov 1 3, .alu64Imm .and 1 64]
def r3 : List Insn :=
  [.jcc64Imm .ne 1 12 0]
def r4 : List Insn :=
  [.jcc64Imm .eq 3 15 0]
def r5 : List Insn :=
  [.alu64Reg .mov 1 3, .alu64Imm .and 1 63, .alu64Reg .mov 4 0,
   .alu64Reg .rsh 4 1, .alu64Imm .neg 3 0, .alu64Imm .and 3 63,
   .alu64Reg .mov 0 2, .alu64Reg .lsh 0 3, .alu64Reg .or 0 4,
   .alu64Reg .rsh 2 1]
def r15 : List Insn :=
  [.ja 4]
def r16 : List Insn :=
  [.alu64Imm .and 3 63, .alu64Reg .rsh 2 3, .alu64Reg .mov 0 2,
   .alu64Imm .mov 2 0]
def r20 : List Insn :=
  [.alu64Reg .mov 1 2]
def r21 : List Insn :=
  [.exit]
def rRows : List Row :=
  [(0,r0), (3,r3), (4,r4), (5,r5), (15,r15), (16,r16), (20,r20),
   (21,r21)]

def w0 : List Insn :=
  [.alu64Reg .mov 5 4, .alu64Reg .mov 4 3, .alu64Reg .mov 3 2,
   .alu64Reg .mov 2 1, .alu64Reg .mov 1 10, .alu64Imm .add 1 (-4096)]
def w9 : List Insn :=
  [.exit]
def wRows : List Row :=
  [(0,w0), (9,w9)]

def m0 : List Insn :=
  [.alu64Reg .mov 9 3, .lddw 3 0x5555555555555555, .lddw 0 0x3333333333333333,
   .lddw 8 0x0f0f0f0f0f0f0f0f]
def m7 : List Insn :=
  [.stx .b8 10 5 (-4096)]
def m8 : List Insn :=
  [.jcc64Imm .ne 5 87 0]
def m9 : List Insn :=
  [.alu64Reg .mov 7 4, .alu64Imm .rsh 7 1, .alu64Reg .mov 6 4,
   .alu64Reg .or 6 7, .alu64Reg .mov 7 6, .alu64Imm .rsh 7 2,
   .alu64Reg .or 6 7, .alu64Reg .mov 7 6, .alu64Imm .rsh 7 4,
   .alu64Reg .or 6 7, .alu64Reg .mov 7 6, .alu64Imm .rsh 7 8,
   .alu64Reg .or 6 7, .alu64Reg .mov 7 6, .alu64Imm .rsh 7 16,
   .alu64Reg .or 6 7, .alu64Reg .mov 7 6, .alu64Imm .rsh 7 32,
   .alu64Reg .or 6 7]
def m28 : List Insn :=
  [.alu64Imm .xor 6 (-1), .alu64Reg .mov 7 6, .alu64Imm .rsh 7 1,
   .alu64Reg .and 7 3, .alu64Reg .sub 6 7, .alu64Reg .mov 3 6,
   .alu64Reg .and 3 0, .alu64Imm .rsh 6 2, .alu64Reg .and 6 0,
   .alu64Reg .add 3 6, .alu64Reg .mov 0 3, .alu64Imm .rsh 0 4,
   .alu64Reg .add 3 0, .alu64Reg .and 3 8, .lddw 5 0x0101010101010101,
   .alu64Reg .mul 3 5, .alu64Imm .rsh 3 56, .alu64Imm .add 3 64,
   .alu64Reg .mov 5 2, .alu64Reg .or 5 9]
def m49 : List Insn :=
  [.jcc64Imm .eq 5 86 0]
def m50 : List Insn :=
  [.lddw 6 0x5555555555555555, .lddw 0 0x3333333333333333, .lddw 5 0x0f0f0f0f0f0f0f0f]
def m56 : List Insn :=
  [.jcc64Imm .ne 9 81 0]
def m57 : List Insn :=
  [.alu64Reg .mov 7 2, .alu64Imm .rsh 7 1, .alu64Reg .mov 8 2,
   .alu64Reg .or 8 7, .alu64Reg .mov 7 8, .alu64Imm .rsh 7 2,
   .alu64Reg .or 8 7, .alu64Reg .mov 7 8, .alu64Imm .rsh 7 4,
   .alu64Reg .or 8 7, .alu64Reg .mov 7 8, .alu64Imm .rsh 7 8,
   .alu64Reg .or 8 7, .alu64Reg .mov 7 8, .alu64Imm .rsh 7 16,
   .alu64Reg .or 8 7, .alu64Reg .mov 7 8, .alu64Imm .rsh 7 32,
   .alu64Reg .or 8 7]
def m76 : List Insn :=
  [.alu64Imm .xor 8 (-1), .alu64Reg .mov 7 8, .alu64Imm .rsh 7 1,
   .alu64Reg .and 7 6, .alu64Reg .sub 8 7, .alu64Reg .mov 7 8,
   .alu64Reg .and 7 0, .alu64Imm .rsh 8 2, .alu64Reg .and 8 0,
   .alu64Reg .add 7 8, .alu64Reg .mov 0 7, .alu64Imm .rsh 0 4,
   .alu64Reg .add 7 0, .alu64Reg .and 7 5, .lddw 5 0x0101010101010101,
   .alu64Reg .mul 7 5, .alu64Imm .rsh 7 56, .alu64Imm .add 7 64]
def m95 : List Insn :=
  [.ja 79]
def m136 : List Insn :=
  [.alu64Imm .mov 7 128]
def m137 : List Insn :=
  [.ja 37]
def m175 : List Insn :=
  [.alu64Reg .mov 5 7, .alu64Imm .lsh 5 32, .alu64Imm .rsh 5 32,
   .alu64Reg .mov 0 3, .alu64Imm .lsh 0 32, .alu64Imm .rsh 0 32]
def m181 : List Insn :=
  [.jcc64Reg .le 0 5 10]
def m182 : List Insn :=
  [.jcc64Imm .le 5 42 63]
def m183 : List Insn :=
  [.alu64Reg .mov 6 2, .alu64Reg .div 6 4, .alu64Reg .mov 3 6,
   .alu64Reg .mul 3 4, .alu64Reg .sub 2 3, .alu64Imm .mov 8 0,
   .alu64Reg .mov 5 2, .alu64Imm .mov 9 0]
def m191 : List Insn :=
  [.ja 28]
def m192 : List Insn :=
  [.alu64Imm .mov 6 0, .alu64Imm .mov 5 1, .alu64Imm .mov 3 1]
def m195 : List Insn :=
  [.jcc64Reg .lt 2 4 16]
def m196 : List Insn :=
  [.alu64Imm .mov 3 0]
def m197 : List Insn :=
  [.ldx .b8 0 10 (-4096)]
def m198 : List Insn :=
  [.jcc64Reg .ge 9 0 15]
def m203 : List Insn :=
  [.alu64Reg .sub 9 0, .alu64Imm .mov 8 0, .alu64Imm .mov 6 1,
   .alu64Imm .mov 3 1]
def m207 : List Insn :=
  [.jcc64Reg .lt 2 4 1]
def m208 : List Insn :=
  [.alu64Imm .mov 3 0, .alu64Reg .sub 9 3, .alu64Reg .sub 2 4]
def m211 : List Insn :=
  [.ja 7]
def m212 : List Insn :=
  [.ldx .b8 0 10 (-4096)]
def m213 : List Insn :=
  [.jcc64Reg .lt 9 0 (-15)]
def m214 : List Insn :=
  [.alu64Imm .mov 5 0]
def m215 : List Insn :=
  [.jcc64Reg .ne 9 0 (-16)]
def m216 : List Insn :=
  [.alu64Imm .and 3 1]
def m217 : List Insn :=
  [.jcc64Imm .eq 3 (-15) 0]
def m218 : List Insn :=
  [.alu64Imm .mov 8 0]
def m219 : List Insn :=
  [.alu64Reg .mov 5 2]
def m220 : List Insn :=
  [.stx .b8 1 5 16, .stx .b8 1 6 0, .stx .b8 1 9 24,
   .stx .b8 1 8 8]
def m224 : List Insn :=
  [.exit]
def mRows : List Row :=
  [(0,m0), (7,m7), (8,m8), (9,m9), (28,m28), (49,m49), (50,m50),
   (56,m56), (57,m57), (76,m76), (95,m95), (136,m136), (137,m137), (175,m175),
   (181,m181), (182,m182), (183,m183), (191,m191), (192,m192), (195,m195), (196,m196),
   (197,m197), (198,m198), (203,m203), (207,m207), (208,m208), (211,m211), (212,m212),
   (213,m213), (214,m214), (215,m215), (216,m216), (217,m217), (218,m218), (219,m219),
   (220,m220), (224,m224)]

def w7 (rem : Bool) : List Insn := if rem then
    [.ldx .b8 1 10 (-4072), .ldx .b8 0 10 (-4080)]
  else [.ldx .b8 1 10 (-4088), .ldx .b8 0 10 (-4096)]

def layout (p : VerifiedProgram) (f : Nat) (d : Div) (g : Nat) :=
  accepts p g mRows && (if d.ptr then decide (g = f) else
    accepts p f wRows && matchesAt p (f+6) [.callImm g] && matchesAt p (f+7) (w7 (d == .rem)))

def shiftLayout (p : VerifiedProgram) (f : Nat) (d : Shift) :=
  accepts p f (if d = .left then lRows else rRows)

end Trjitt.Backend.Arm64FundedUdiv128
