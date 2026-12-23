-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Decompile.KindSound

/-!
# A merged graph that is accepted, and some that are not

A program that adds up the words of an account, as many as the first word says, keeping each on its stack for a moment, and writes the
sum over the count. Its graph has a loop, and leaves the stack alone. `loop_accepted`, `sum_run`: the check accepts it, and so the
program does what the graph gives. A graph with the wrong units, one whose sides are exchanged, one that adds a word twice, and one
that leaves the account's store out are refused.
-/

namespace Trjitt.Decompile.Kind.Witness
open Sbpf

/-- ```
0  ldxdw r2, [r1]     4  add64 r3, 8           8  add64 r2, -1
1  mov64 r0, 0        5  ldxdw r4, [r3]        9  ja 3
2  mov64 r3, r1       6  stxdw [r10-8], r4    10  stxdw [r1], r0
3  jeq r2, 0, 10      7  add64 r0, r4         11  exit
``` -/
def text : ByteArray := ⟨#[
  0x79, 0x12, 0, 0, 0, 0, 0, 0,  0xb7, 0, 0, 0, 0, 0, 0, 0,  0xbf, 0x13, 0, 0, 0, 0, 0, 0,  0x15, 0x02, 6, 0, 0, 0, 0, 0,
  0x07, 0x03, 0, 0, 8, 0, 0, 0,  0x79, 0x34, 0, 0, 0, 0, 0, 0,  0x7b, 0x4a, 0xf8, 0xff, 0, 0, 0, 0,  0x0f, 0x40, 0, 0, 0, 0, 0, 0,
  0x07, 0x02, 0, 0, 0xff, 0xff, 0xff, 0xff,  0x05, 0, 0xf9, 0xff, 0, 0, 0, 0,  0x7b, 0x01, 0, 0, 0, 0, 0, 0,  0x95, 0, 0, 0, 0, 0, 0, 0]⟩

theorem accepted : (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel
def prog : VerifiedProgram := (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.get accepted

def lims : Lims := { stack := 4096, heap := 0 }
def input : UInt64 := 0x400000000

/-- Where the loop meets itself: the words left, the sum, the last address and the units are the parameters. -/
def meet : KSt :=
  { pc := 3, regs := #[some (.v 1 0), some (.k input), some (.v 0 0), some (.v 2 0), none, none, none, none, none, none, some (.k 0x200001000)],
    frames := [], units := .v 3 0, cells := [], stale := [(0x200000ff8, 0x200001000)], bnds := [], zero := [], n := 4 }

def entry : GTree := .op (.load .b8 (.k input)) (.jump 1 #[.v 2 0, .k 0, .k input, .v 1 (0 - 3)])
def finish (units : UInt64) : GTree := .op (.store .b8 (.k input) (.v 1 0)) (.done (.v 1 0) (.v 3 units))
def again (addend : Vl) : GTree :=
  .op (.within (.v 2 8) input 0x4fffffff0) (.op (.load .b8 (.v 2 8)) (.op (.alu false false .add (.v 1 0) addend) (.jump 1 #[.v 0 (0 - 1), .v 5 0, .v 2 8, .v 3 (0 - 7)])))
def loop (yes no : GTree) : Graph := ⟨#[entry, .br false .eq (.v 0 0) (.k 0) yes no]⟩

def cert (G : Graph) : KCert := { graph := G, states := #[startSt prog lims, meet], fuel := 16 }
def good : Graph := loop (finish (0 - 3)) (again (.v 4 0))

theorem loop_accepted : certifyKind prog lims (cert good) = true := by decide +kernel

theorem units_refused : certifyKind prog lims (cert (loop (finish (0 - 2)) (again (.v 4 0)))) = false := by decide +kernel
theorem sides_refused : certifyKind prog lims (cert (loop (again (.v 4 0)) (finish (0 - 3)))) = false := by decide +kernel
theorem twice_refused : certifyKind prog lims (cert (loop (finish (0 - 3)) (again (.v 1 0)))) = false := by decide +kernel
theorem store_refused : certifyKind prog lims (cert (loop (.done (.v 1 0) (.v 3 (0 - 3))) (again (.v 4 0)))) = false := by decide +kernel
/-- Without the check of the address, the word loaded could be the one on the stack that the graph did not store. -/
theorem unchecked_refused :
    certifyKind prog lims (cert (loop (finish (0 - 3)) (.op (.load .b8 (.v 2 8)) (.op (.alu false false .add (.v 1 0) (.v 4 0)) (.jump 1 #[.v 0 (0 - 1), .v 5 0, .v 2 8, .v 3 (0 - 7)]))))) = false := by
  decide +kernel

/-- What a word of the stack nobody wrote is worth: `ldxdw r0, [r10-8]; exit` needs no load. -/
def blankText : ByteArray := ⟨#[0x79, 0xa0, 0xf8, 0xff, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩
theorem blankOk : (verifyProgramWithConfig .v0 blankText 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel
def blankProg : VerifiedProgram := (verifyProgramWithConfig .v0 blankText 0 (.forVersion .v0)).toOption.get blankOk
def blankCert (r : UInt64) : KCert := { graph := ⟨#[.done (.k r) (.v 1 (0 - 2))]⟩, states := #[startSt blankProg lims], fuel := 4 }
theorem blank_accepted : certifyKind blankProg lims (blankCert 0) = true ∧ certifyKind blankProg lims (blankCert 1) = false := by decide +kernel

/-! ## A run -/

def bytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- Three words: 5, 7, 30. -/
def account : ByteArray := ⟨#[3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 0]⟩

def mem : GuestMem :=
  { rodata := ⟨0x100000000, text, false⟩, stack := ⟨0x200000000, bytes 4096, true⟩, heap := ⟨0x300000000, bytes 0, true⟩, input := ⟨input, account, true⟩ }

def vm : VmState := { regs := #[0, input, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000], pc := 0, cu := 1000, frames := #[], mem := mem }

theorem graph_sums : (grun .v0 good 5 0 #[0, 1000] mem).map (fun r => (r.1, r.2.1, r.2.2.load .b8 input)) = some (42, 973, some 42) := by decide +kernel

theorem sizes : text.size = 96 ∧ (bytes 4096).size = 4096 ∧ (bytes 0).size = 0 ∧ account.size = 32 ∧
    (0x100000000 : UInt64).toNat = 0x100000000 ∧ (0x200000000 : UInt64).toNat = 0x200000000 ∧ (0x300000000 : UInt64).toNat = 0x300000000 ∧ input.toNat = 0x400000000 :=
  ⟨rfl, by simp [bytes, ByteArray.size], rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem none_ext (i : Nat) : (regionAt mem (.ext i)).data.size = 0 := by simp [regionAt, mem]; rfl

theorem starts : Starts prog lims vm where
  pc := by decide +kernel
  size := rfl
  regs := ⟨rfl, rfl, fun r h1 h2 => by
    match r, h1, h2 with
    | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ => rfl
    | n + 10, _, h => omega, rfl⟩
  frames := rfl
  world := by
    refine ⟨?_, ⟨rfl, by simp [lims, vm, mem, bytes, ByteArray.size], rfl⟩, ⟨rfl, Nat.zero_le _, rfl⟩⟩
    obtain ⟨s1, s2, s3, s4, a1, a2, -, a4⟩ := sizes
    intro ix jx i j e hi hj
    change i < (regionAt mem ix).data.size at hi
    change j < (regionAt mem jx).data.size at hj
    change (regionAt mem ix).vaddr.toNat + i ≠ (regionAt mem jx).vaddr.toNat + j
    cases ix with
    | ext n => rw [none_ext] at hi; omega
    | flat r => cases jx with
      | ext n => rw [none_ext] at hj; omega
      | flat s => cases r <;> cases s <;> first | exact absurd rfl e | (simp only [regionAt, getRegion, mem, s1, s2, s3, s4, a1, a2, a4] at *; omega)
  zero := by
    obtain ⟨s1, s2, s3, s4, a1, a2, a3, a4⟩ := sizes
    intro a ha ix i hi he
    change i < (regionAt mem ix).data.size at hi
    change (regionAt mem ix).vaddr.toNat + i = a at he
    change (regionAt mem ix).data.get! i = 0
    simp only [OwnAddr, lims] at ha
    cases ix with
    | ext n => rw [none_ext] at hi; omega
    | flat r =>
      cases r with
      | stack =>
        simp only [regionAt, getRegion, mem] at hi ⊢
        rw [s2] at hi
        show (bytes 4096).data[i]! = 0
        rw [getElem!_pos _ i (by simpa [bytes] using hi)]
        simp [bytes]
      | rodata => simp only [regionAt, getRegion, mem, s1, a1] at *; omega
      | heap => simp only [regionAt, getRegion, mem, s3] at *; omega
      | input => simp only [regionAt, getRegion, mem, s4, a4] at *; omega

/-- **The program does it too**: with 1,000 units it ends with 42 and 973 units left, whatever its calls would do. -/
theorem sum_run (sys : SyscallHandler) : ∃ k z, (∀ f, runFuel prog sys (k + f) vm = .halt .ok z) ∧ z.getReg 0 = 42 ∧ z.cu.toUInt64 = 973 := by
  have h := graph_sums
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨r, u, m'⟩, h, e⟩ := h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, -⟩ := e
  have hv : prog.version = .v0 := by decide +kernel
  obtain ⟨k, z, h1, h2, h3, -⟩ := certifyKind_sound (sys := sys) loop_accepted starts (n := 5) (by decide) (by decide) (by rw [hv]; exact h) (by decide)
  exact ⟨k, z, h1, h2, h3⟩

end Trjitt.Decompile.Kind.Witness

#trjitt_verify_axioms Trjitt.Decompile.Kind.Witness.sum_run
#trjitt_verify_axioms Trjitt.Decompile.Kind.Witness.unchecked_refused
