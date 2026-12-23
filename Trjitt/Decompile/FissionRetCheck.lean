-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Decompile.FissionTapeCheck

/-!
# What a program returns to its caller

`certifyFissionTape` speaks of the accounts and the units of a transaction. A program also leaves return data, which its
caller, or whoever asks for the transaction's, can read. `retOk` checks, for a shape of one instruction, that the program leaves
the bytes that some values of the tape have. What that is worth is `retOk_sound` (`FissionRet.lean`).
-/

namespace Trjitt.Decompile.FissionCert

/-- The return data of a path: how many bytes, and the tape's values that hold them, eight to a value. -/
structure RetHint where
  len : Nat := 0
  words : Array Nat := #[]
  deriving Repr, Inhabited

/-- The words of the cells are the values `l`. The first argument is no less than the number of words. -/
def retWords (X : XEnv) (vals : Array Atom) : Nat → List Cell → List Nat → TM Bool
  | 0, cs, _ => pure cs.isEmpty
  | n + 1, cs, l =>
    if cs.isEmpty then pure true else
      match l with
      | [] => pure false
      | a :: l => do
        let x ← word (noFrame X) (cs.take 8)
        if x = opnd vals a then retWords X vals n (cs.drop 8) l else pure false

def retTM (Ps : Array Prog) (c : Cert) (r : RetHint) : TM Unit := do
  let (vals, X) ← envTM Ps c
  match c.shape.ixs.toList with
  | [x] =>
    let q ← program X stepLimit 9 (some (X.T.top 0)) (fun _ => 2 ^ 24 - 8) x.pid (x.accts.toList.map X.T.useOf) (ixCells 0 x) { pc := 0, regs := #[], stk0 := 0 }
    ensure (q.1 = 0) "a program that fails"
    match q.2.ret with
    | some cs =>
      ensure (cs.length = r.len ∧ r.words.all (fun a => a < c.tape.consts.size + c.tape.ops.size) = true ∧ (0 < r.len → q.2.retPid = (X.T.acct x.pid).key.getD .empty) ∧
        q.2.calls = [] ∧ q.2.used + (q.2.hops.map (·.2)).sum ≤ c.limit) "return data"
      let b ← retWords X vals cs.length cs r.words.toList
      ensure (b = true) "return data"
    | none => fail "return data not known"
  | _ => fail "not one instruction"

/-- **The check.** -/
def retOk (Ps : Array Prog) (c : Cert) (r : RetHint) : Bool :=
  match (retTM Ps c r).run {} with
  | .ok (_, t) => t.wf
  | .error _ => false

/-- Byte `i` of the return data, when the values of the tape are `T`. -/
def retByte (T : Nat → UInt64) (r : RetHint) (i : Nat) : UInt8 := byteOf (T (r.words.toList.getD (i / 8) 0)) (i % 8)

end Trjitt.Decompile.FissionCert
