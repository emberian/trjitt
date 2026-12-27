import Trjitt.AxiomGate
import Trjitt.Ir.SlotSpecPrefix

/-!
# Abstract states of the static contract analysis (`Trjitt.Analysis`)

An abstract state is a concrete *template* `VmState` together with markers (`SlotSpec.Marks`) on
every register, saved register, stack, heap and input byte whose value is not fixed by the entry
precondition. It denotes every `VmState` that agrees with the template wherever nothing is marked
(`ARel`). Compute units are not part of the relation. States and relation are the per-slot
partial evaluator's (`SlotSpec.PrefixState`, `SlotSpec.PrefixRel`).
-/

namespace Trjitt.Analysis

open Trjitt.Sbpf Trjitt.Ir.SlotSpec

/-- Template state and markers. -/
abbrev AState := PrefixState

/-- The concrete state `s` is denoted by the abstract state `A`: same pc and call-stack shape as
    the template, registers, saved registers and memory equal wherever unmarked, with no external
    subregions. -/
structure ARel (A : AState) (s : VmState) : Prop extends PrefixRel A.T s A.t where
  extT : A.t.mem.extRegions = #[]

theorem ARel.extA {A : AState} {s : VmState} (h : ARel A s) : s.mem.extRegions = #[] :=
  h.mem.extA_of_empty h.extT

/-! ## Relation transport -/

/-- Move the template to `p`, keeping everything else. -/
def AState.jump (A : AState) (p : Nat) : AState := { A with t := { A.t with pc := p } }

theorem ARel.jump {A : AState} {s : VmState} (h : ARel A s) (c : Int64) (pS pT : Nat)
    (hp : pS = pT) : ARel (AState.jump A pT) { ({ s with cu := c } : VmState) with pc := pS } :=
  ⟨PrefixRel.jump h.toPrefixRel c pS pT hp, h.extT⟩

theorem ARel.setReg_next {A : AState} {s : VmState} (h : ARel A s) (dst : Reg)
    (hd : dst.toNat < 11) (va vt : UInt64) (x : Bool) (hv : x = false → va = vt)
    (c : Int64) (pS pT : Nat) (hp : pS = pT) :
    ARel ⟨{ A.t.setReg dst vt with pc := pT }, A.T.setReg dst x⟩
      { ({ s with cu := c } : VmState).setReg dst va with pc := pS } :=
  ⟨PrefixRel.setReg_next h.toPrefixRel dst hd va vt x hv c pS pT hp, h.extT⟩

theorem ARel.store_next {A : AState} {s : VmState} (h : ARel A s)
    (T' : Marks) (hregs : T'.regs = A.T.regs) (hfm : T'.fm = A.T.fm) (ma mt : GuestMem)
    (hm : MemRel T' ma mt) (hextT : mt.extRegions = #[]) (c : Int64) (pS pT : Nat) (hp : pS = pT) :
    ARel ⟨{ A.t with mem := mt, pc := pT }, T'⟩
      { ({ s with cu := c } : VmState) with mem := ma, pc := pS } :=
  ⟨PrefixRel.store_next h.toPrefixRel T' hregs hfm ma mt hm c pS pT hp, hextT⟩

theorem ARel.getReg_eq {A : AState} {s : VmState} (h : ARel A s) (r : Reg)
    (hr : A.T.reg r = false) : s.getReg r = A.t.getReg r :=
  h.regs.vals r hr

/-- Input offsets use the concrete serializer indexing, including
headers and duplicate slots. Out-of-range reads have the same zero value. -/
theorem ARel.input_byte {A : AState} {s : VmState} (h : ARel A s) {i : Nat}
    (fixed : A.T.input.get! i = 0) :
    s.mem.input.data.get! i = A.t.mem.input.data.get! i := by
  by_cases hi : i < A.t.mem.input.data.size
  · exact h.mem.input.bytes i hi fixed
  · rw [get!_oob _ _ hi, get!_oob _ _ (by rw [h.mem.input.size]; exact hi)]

/-- CU varies independently of every fixed field of a template. -/
theorem ARel.with_cu {A : AState} {s : VmState} (h : ARel A s) (cu : Int64) :
    ARel A { s with cu } := ⟨⟨h.pc, h.frames, h.regs, h.mem⟩, h.extT⟩

namespace InputExample

def st : VmState := {
  pc := 0, cu := 1, frames := #[], regs := Array.replicate 11 0
  mem := { (default : GuestMem) with input := ⟨0x400000000, ⟨#[1, 42]⟩, true⟩ } }
def state : AState := ⟨st, ⟨⟨Array.replicate 11 0⟩, .empty, .empty, ⟨#[1, 0]⟩, #[], #[]⟩⟩

theorem fixed_input_nonvacuous :
    ARel state { st with cu := 0 } ∧ state.T.input.get! 1 = 0 ∧
    ∀ s, ARel state s → s.mem.input.data.get! 1 = 42 := by
  have h : ARel state st :=
    ⟨⟨rfl, ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
      ⟨rfl, by decide, by decide, fun _ _ => rfl⟩,
      ⟨⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩, ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩,
        ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩, rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩, rfl⟩
  exact ⟨h.with_cu 0, rfl, fun _ hs => hs.input_byte (i := 1) rfl⟩

end InputExample

#trjitt_verify_axioms ARel.input_byte
#trjitt_verify_axioms InputExample.fixed_input_nonvacuous

/-! ## Compute-unit arithmetic -/

theorem cu_pos (cu : Int64) (h : 1 ≤ cu.toInt) : ¬ cu ≤ 0 := by
  intro hle
  have h0 := Int64.le_iff_toInt_le.mp hle
  have hz : (0 : Int64).toInt = 0 := by decide
  omega

theorem cu_ge_one {cu : Int64} (h : ¬ cu ≤ 0) : 1 ≤ cu.toInt := by
  have h0 : ¬ cu.toInt ≤ (0 : Int64).toInt := fun hle => h (Int64.le_iff_toInt_le.mpr hle)
  have hz : (0 : Int64).toInt = 0 := by decide
  omega

theorem cu_pred_toInt (cu : Int64) (h : 1 ≤ cu.toInt) : (cu - 1).toInt = cu.toInt - 1 := by
  have hlt : cu.toInt < 2 ^ 63 := cu.toBitVec.toInt_lt
  have h1 : (1 : Int64).toInt = 1 := by decide
  rw [Int64.toInt_sub, h1]
  exact Int.bmod_eq_of_le (by omega) (by omega)

end Trjitt.Analysis
