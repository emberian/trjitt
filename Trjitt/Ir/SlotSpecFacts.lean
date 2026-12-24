import Trjitt.AxiomGate
import Trjitt.Ir.PassBase
import Trjitt.Ir.SlotSpecCert
import Trjitt.Ir.SlotSpecHost

/-!
# System calls of an envelope (`Trjitt.Ir.SlotSpec`)

`SysUse` bounds what the calls of one envelope ask of the runtime: the system calls they can make
and, unless `openCpi`, the programs they can invoke. The specializer collects it while it explores
the prefix (`SysUse.note`), adds the calls of the kept set (`SysUse.keep`), and the certificate
checks it (`SysUse.obs` along the prefix, `SysUse.covers` on the kept set).

`SysUse.Allows` is what a call must satisfy to be inside the bound. `certified_confined`
(`Trjitt.Ir.SlotSpecCert`) then says that the outcome of the *original* program depends on the
handler through such calls only.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf Trjitt.Backend Trjitt.SvmSyscalls

structure SysUse where
  /-- Hashes of the system calls that can be made. -/
  hashes  : Array UInt32 := #[]
  /-- Program ids that can be invoked, when `openCpi` is clear. -/
  callees : Array ByteArray := #[]
  /-- Some invocation has a callee that is not known. -/
  openCpi : Bool := false
  deriving Inhabited

namespace SysUse

/-- A call with hash `h` from state `s` is inside the bound. -/
def Allows (u : SysUse) (cfg : AgaveConfig) (h : UInt32) (s : VmState) : Prop :=
  h ∈ u.hashes ∧ (isCpiHash h = true → u.openCpi = false →
    ∃ b ∈ u.callees, cpiCallee cfg h s = some b)

/-- The check at a system call of the prefix. -/
def obs (u : SysUse) (cfg : AgaveConfig) : SysObs := fun h t T =>
  u.hashes.contains h && (!isCpiHash h || u.openCpi ||
    match calleeKnown cfg h t T with
    | some b => u.callees.contains b
    | none => false)

theorem obs_sound (u : SysUse) (cfg : AgaveConfig) (h : UInt32) (s t : VmState) (T : Marks)
    (hrel : PrefixRel T s t) (ho : u.obs cfg h t T = true) : u.Allows cfg h s := by
  simp only [obs, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ho
  refine ⟨by simpa using ho.1, fun hc hopen => ?_⟩
  rcases ho.2 with (h1 | h1) | h1
  · rw [hc] at h1; cases h1
  · rw [hopen] at h1; cases h1
  · split at h1
    · rename_i b hk
      exact ⟨b, by simpa using h1, calleeKnown_sound hrel hk⟩
    · cases h1

/-- Every system call of the kept set is listed, and an invocation there makes the bound open. -/
def covers (u : SysUse) (B : PackedIrProg) (S : BitSet) : Bool :=
  allBelow (fun pc => !S.test pc ||
    match B.getSlot pc with
    | .callSyscall h => u.hashes.contains h && (!isCpiHash h || u.openCpi)
    | _ => true) B.numSlots

theorem covers_sound {u : SysUse} {B : PackedIrProg} {S : BitSet} (h : u.covers B S = true)
    (cfg : AgaveConfig) (pc : Nat) (hpc : pc < B.numSlots) (hS : S.test pc = true) (hash : UInt32)
    (hop : B.getSlot pc = .callSyscall hash) (s : VmState) : u.Allows cfg hash s := by
  have := allBelow_spec _ _ h pc hpc
  simp only [hS, Bool.not_true, Bool.false_or, hop, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at this
  refine ⟨by simpa using this.1, fun hc hopen => ?_⟩
  rcases this.2 with h1 | h1
  · rw [hc] at h1; cases h1
  · rw [hopen] at h1; cases h1

def addHash (u : SysUse) (h : UInt32) : SysUse :=
  if u.hashes.contains h then u else { u with hashes := u.hashes.push h }

/-- Record a system call the prefix steps through. -/
def note (u : SysUse) (cfg : AgaveConfig) (h : UInt32) (t : VmState) (T : Marks) : SysUse :=
  let u := u.addHash h
  if isCpiHash h then
    match calleeKnown cfg h t T with
    | some b => if u.callees.contains b then u else { u with callees := u.callees.push b }
    | none => { u with openCpi := true }
  else u

/-- Record the system calls of the kept set. -/
def keep (B : PackedIrProg) (S : BitSet) : Nat → SysUse → SysUse
  | 0, u => u
  | n + 1, u =>
    keep B S n (if S.test n then
      match B.getSlot n with
      | .callSyscall h =>
        let u := u.addHash h
        if isCpiHash h then { u with openCpi := true } else u
      | _ => u
    else u)

/-- No program can be invoked. -/
def cpiFree (u : SysUse) : Bool := u.hashes.all fun h => !isCpiHash h

/-- No system call can be made. -/
def syscallFree (u : SysUse) : Bool := u.hashes.isEmpty

theorem allows_not_cpi {u : SysUse} (h : u.cpiFree = true) {cfg : AgaveConfig} {hash : UInt32}
    {s : VmState} (ha : u.Allows cfg hash s) : isCpiHash hash = false := by
  unfold cpiFree at h
  rw [Array.all_eq_true'] at h
  simpa using h hash ha.1

end SysUse

#trjitt_verify_axioms SysUse.obs_sound
#trjitt_verify_axioms SysUse.covers_sound

end Trjitt.Ir.SlotSpec
