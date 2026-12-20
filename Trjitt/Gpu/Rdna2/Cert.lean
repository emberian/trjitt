import Trjitt.Gpu.Rdna2.Source
import Trjitt.Gpu.Rdna2.Waitcnt

namespace Trjitt.Gpu.Rdna2
open Sbpf Term

abbrev RegFile := Reg → Pair

def inputs : RegFile := fun r =>
  if r == 1 then (.var (.mem 0), .var (.mem 1))
  else if r == 2 then (.var (.mem 2), .var (.mem 3))
  else (.lit 0, .lit 0)

def assign (rs : RegFile) (d : Reg) (z : Pair) : RegFile := fun r => if r = d then z else rs r

def matchesExit (out : SymWave) (ps : Facts) (r : Pair) : Bool :=
  decide (norm ps (out .ok) = .lit 1) &&
  decide (norm ps (out (.written 0)) = .lit 1) &&
  decide (norm ps (out (.written 1)) = .lit 1) &&
  decide (norm ps (out (.mem 0)) = r.1) &&
  decide (norm ps (out (.mem 1)) = r.2)

/-- Both paths must reach a successful top-level exit within the budget.
No solver or feasibility oracle is consulted, even on dead paths. -/
def checkPaths (p : VerifiedProgram) (out : SymWave) :
    Nat → Nat → Int64 → RegFile → Facts → Bool
  | 0, _, _, _, _ => false
  | f+1, pc, cu, rs, ps =>
    if cu ≤ 0 ∨ pc ≥ p.numSlots ∨ pc ≥ p.insns.size then false else
    match p.insns[pc]! with
    | some .exit => matchesExit out ps (rs 0)
    | some (.alu64Reg op d r) =>
      if d.toNat ≥ 11 ∨ r.toNat ≥ 11 then false else
      match lowerAlu (rs d) (rs r) op with
      | none => false
      | some z => checkPaths p out f (pc+1) (cu-1) (assign rs d z) ps
    | some (.jcc64Reg c d r off) =>
      if d.toNat ≥ 11 ∨ r.toNat ≥ 11 then false else
      match lowerCmp (rs d) (rs r) c with
      | none => false
      | some t =>
        checkPaths p out f (jumpTargetPc pc off) (cu-1) rs ((t,true)::ps) &&
        checkPaths p out f (pc+1) (cu-1) rs ((t,false)::ps)
    | some (.ja off) => checkPaths p out f (jumpTargetPc pc off) (cu-1) rs ps
    | _ => false

def certifySbpfRdna2Dump (p : VerifiedProgram) (words : List UInt32) (l : Layout) : Bool :=
  match decode words with
  | none => false
  | some c => l.valid && checkWaitcnt c &&
    checkPaths p (srun l c (start l)) p.numSlots p.entryPc p.numSlots.toInt64 inputs []

end Trjitt.Gpu.Rdna2
