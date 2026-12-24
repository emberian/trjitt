-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindCall

/-!
# System calls that the graph does itself

`sol_memcpy_`, `sol_memmove_`, `sol_memset_` and `sol_memcmp_` of a known, short length need no call. A comparison gives zero where all words are the same values, and the
difference of two bytes where the words before them are the same values and these two are cut out as single bytes (`unlike`). `direct` follows such a call word by word: each word is loaded and
stored as an instruction of the program would do it (`stepLoad`, `stepStore`), so words that are known are not loaded, stores to the stack that nobody reads are left out, and what
was copied is known afterwards. How the bytes are cut into words is advice (`Piece`). `KindDirect.lean` proves that this is what the call does.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

/-- Operations, and what comes behind. -/
def wrap (os : List GOp) (t : GTree) : GTree := os.foldr .op t

/-- A word of the bytes that a call moves, and the graph's operations for it. -/
structure Piece where
  w : MemWidth
  /-- To load it; for a comparison, from the first place. -/
  get : List GOp := []
  /-- For a comparison: to load it from the second place. -/
  get2 : List GOp := []
  /-- To store it. -/
  put : List GOp := []
  deriving Inhabited

/-- `w` bytes at `a` as a value: a load to `r0`, which the call changes anyway. -/
def getWord (L : Lims) (σ : KSt) (w : MemWidth) (a : Vl) (os : List GOp) : Option (KSt × Vl) :=
  match stepLoad L σ w 0 (some a) (wrap os .miss) with
  | some (τ, .miss) => (τ.reg 0).map fun x => (τ, x)
  | _ => none

def getWords (L : Lims) (sel : Piece → List GOp) : List Piece → KSt → Vl → Option (KSt × List Vl)
  | [], σ, _ => some (σ, [])
  | q :: l, σ, a => match getWord L σ q.w a (sel q) with
    | some (τ, x) => match getWords L sel l τ (a.plus q.w.bytes) with
      | some (τ, xs) => some (τ, x :: xs)
      | none => none
    | none => none

def storePiece (L : Lims) (σ : KSt) (w : MemWidth) (a x : Vl) (os : List GOp) : Option KSt :=
  match stepStore L σ w (some a) (some x) (wrap os .miss) with
  | some (τ, .miss) => some τ
  | _ => none

def putWords (L : Lims) : List Piece → List Vl → KSt → Vl → Option KSt
  | [], [], σ, _ => some σ
  | q :: l, x :: xs, σ, a => match storePiece L σ q.w a x q.put with
    | some τ => putWords L l xs τ (a.plus q.w.bytes)
    | none => none
  | _, _, _, _ => none

def widthsOf (ps : List Piece) : List MemWidth := ps.map (·.w)

/-- The `n` bytes at `a` are in one region, if all words of them are somewhere. -/
def KSt.whole (L : Lims) (σ : KSt) (a : Vl) (n : Nat) : Bool :=
  L.solid || match σ.span a with
    | some (l, h) => L.own l (h + n - l)
    | none => false

/-- `w` bytes that are all `x`. -/
def fill (x : UInt8) (w : MemWidth) : UInt64 := (x.toUInt64 * 0x0101010101010101) &&& top w

/-- What such a call takes, with the instruction itself. -/
def charge : Nat := 11

/-- What is known behind the call. -/
def KSt.called (σ τ : KSt) : KSt := { τ.set 0 (some (.k 0)) with pc := σ.pc + 1, units := σ.units.map (·.plus (0 - 11)) }

/-- The first two values of a comparison that are not the same, where they are single bytes: `sol_memcmp_` gives their difference. -/
def unlike : List MemWidth → List Vl → List Vl → Option (Vl × Vl)
  | w :: ws, x :: xs, y :: ys => if x = y then unlike ws xs ys else if w = .b1 then some (x, y) else none
  | _, _, _ => none

/-- An operation of the machine on two values, done as an instruction of the program would do it (`stepAlu`): into `r0`, which the call changes anyway. So whoever
follows the code knows of the result what the graph knows, and a result that needs no operation has none. -/
def aluVal (ver : Version) (σ : KSt) (op : AluOp) (a b : Vl) (os : List GOp) : Option (KSt × Vl) :=
  match stepAlu ver σ false false op 0 (some a) (some b) (wrap os .miss) with
  | some (τ, .miss) => (τ.reg 0).map fun x => (τ, x)
  | _ => none

/-- The operation for `op a b`, where the graph needs one. -/
def aluOps (ver : Version) (op : AluOp) (a b : Vl) : List GOp := if (fold ver false false op a b).isSome then [] else [.alu false false op a b]

/-- The difference of two bytes, and a division by it: where the bytes are the same the division stops, and the graph says nothing. -/
def unlikeVal (ver : Version) (σ : KSt) (x y : Vl) : Option (KSt × Vl × List GOp) :=
  match aluVal ver σ .sub x y (aluOps ver .sub x y) with
  | some (τ, z) => match aluVal ver τ .div (.k 1) z (aluOps ver .div (.k 1) z) with
    | some (υ, _) => some (υ, z, aluOps ver .sub x y ++ aluOps ver .div (.k 1) z)
    | none => none
  | none => none

/-- The words of the call: what is known when they are done, and the operations. -/
def directOps (ver : Version) (L : Lims) (σ : KSt) (f : MemFn) (a b : Vl) (n : Nat) (ps : List Piece) (last : List GOp) : Option (KSt × List GOp) :=
  match f with
  | .set => match b with
    | .k x => if σ.whole L a n then (putWords L ps (ps.map fun q => .k (fill x.toUInt8 q.w)) σ a).map fun τ => (τ, ps.flatMap (·.put)) else none
    | .v .. => none
  | .copy | .move =>
    if (f = .copy → σ.apart a n b n = true) ∧ σ.whole L a n = true ∧ σ.whole L b n = true then
      match getWords L (·.get) ps σ b with
      | some (τ, xs) => (putWords L ps xs τ a).map fun τ => (τ, ps.flatMap (·.get) ++ ps.flatMap (·.put))
      | none => none
    else none
  | .compare => match σ.reg 4 with
    | some (.k r) =>
      if L.own r.toNat 4 = true ∧ r.toNat % 4 = 0 ∧ σ.whole L a n = true ∧ σ.whole L b n = true then
        match getWords L (·.get) ps σ a with
        | some (τ, xs) => match getWords L (·.get2) ps τ b with
          | some (τ, ys) =>
            if xs = ys then (storePiece L τ .b4 (.k r) (.k 0) last).map fun τ => (τ, ps.flatMap (·.get) ++ (ps.flatMap (·.get2) ++ last))
            else match unlike (widthsOf ps) xs ys with
              -- the bytes before are the same values, and these two are told apart by the division
              | some (x, y) => match unlikeVal ver τ x y with
                | some (υ, z, os) => (storePiece L υ .b4 (.k r) z last).map fun φ => (φ, ps.flatMap (·.get) ++ (ps.flatMap (·.get2) ++ (os ++ last)))
                | none => none
              | none => none
          | none => none
        | none => none
      else none
    | _ => none

/-- **A call that the graph does itself.** -/
def direct (P : VerifiedProgram) (L : Lims) (C : CallSpec) (σ : KSt) (ps : List Piece) (last : List GOp) : Option (KSt × List GOp) :=
  if σ.pc ≥ P.numSlots then none else
  match P.insns[σ.pc]! with
  | some (.callSyscall h) => match C.direct h, σ.reg 1, σ.reg 2, σ.reg 3 with
    | some f, some a, some b, some (.k n) =>
      if n.toNat = total (widthsOf ps) ∧ 0 < n.toNat ∧ n.toNat ≤ 2048 then (directOps P.version L σ f a b n.toNat ps last).map fun q => (σ.called q.1, q.2) else none
    | _, _, _, _ => none
  | _ => none

end Trjitt.Decompile.Kind
