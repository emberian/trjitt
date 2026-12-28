-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewWitness
import Trjitt.Backend.Arm64SkewHost

/-! The same shut row, callback context, and eight data bytes as the x86
example, presented through the ARM memory interface. -/
namespace Trjitt.Backend.Arm64SlowMem.LazyReader.Witness
open Sbpf Emit.MemAndCallSim Arm64HostOracle
open X64HostOracle (HostSide HostLayout SkewTableOk)
open X64ServingHost (faultGuest faultEnv fault_ext)
open X64ServingHost.LazyReader.Witness (cap shut owns)

def initial : ArmState :=
  w .PC 0x500000#64 (w (.GPR 0#5) 0x200000#64 (w (.GPR 31#5) 0x300FF0#64
    { ArmState.default with mem := fun x => X64ServingHost.LazyReader.Witness.initial.proc.mm.mem.readByte x }))

def env : HostEnv := ⟨faultEnv.ctx, faultEnv.code, faultEnv.stack, initial.mem, false⟩

theorem wf : EnvWf env := by
  constructor <;> first | (unfold HostSpan.canonicalLa48; decide) | (unfold HostSpan.disjoint; decide)

set_option maxRecDepth 20000 in
theorem mapped : GuestMapped .v3 env shut faultGuest initial (SkewTableOk cap) := by
  have m := X64ServingHost.LazyReader.Witness.mapped
  refine
    { flat_vaddr := m.flat_vaddr
      flat_size := m.flat_size
      rodata_vaddr := by decide +kernel
      rodata_ro := m.rodata_ro
      rodata_nowrap := m.rodata_nowrap
      rodata_low := m.rodata_low
      rodata_size := m.rodata_size
      leave := by decide +kernel
      flat_ptr := fun rid => by cases rid <;> decide +kernel
      flat_len := fun rid => by cases rid <;> decide +kernel
      flat_wptr := fun rid _ => by cases rid <;> decide +kernel
      flat_wlen := fun rid _ => by cases rid <;> decide +kernel
      flat_sync := fun rid i hi => by cases rid <;> exact absurd hi (Nat.not_lt_zero i)
      ext_count := by decide +kernel
      ext_ptr := by decide +kernel
      ext_ptr_ne := m.ext_ptr_ne
      ext_at := fun k hk => by
        obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
        unfold EntryAt; decide +kernel
      ext_ok := m.ext_ok.skew
      policy_ok := inferInstance
      ext_sync := by
        intro i j hi hj
        obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
        revert j
        decide +kernel
      ext_sorted := m.ext_sorted
      ext_nowrap := m.ext_nowrap
      ext_flat_disj := m.ext_flat_disj
      owned_canon := m.owned_canon
      owned_sep := fun sp ho => ⟨(m.owned_sep sp ho).1, (m.owned_sep sp ho).2.1⟩
      owned_code := fun sp ho => (m.owned_sep sp ho).2.2
      owned_nonnull := m.owned_nonnull
      apart := m.apart }

set_option maxRecDepth 20000 in
theorem entry : LoadFaultEntry .v3 env shut faultGuest 0x500000000 8 0 initial (SkewTableOk cap) :=
  { abi := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    kind := by decide +kernel
    fvaddr := by decide +kernel
    flen := by decide +kernel
    width_pos := by decide
    width_lt := by decide
    exit0 := by decide +kernel
    cu := by decide +kernel
    mapped := mapped
    missed := X64ServingHost.LazyReader.Witness.entry.missed }

def H := reader cap .v3 env wf (fun e => absurd e (by decide))

set_option maxRecDepth 20000 in
theorem opens_zero (g : HostSide) :
    ∃ t : ArmState, ∃ L' : HostLayout, StepN (oracleMachine H) 1 (initial, g) (t, g) ∧
      env.exitCode t = 0 ∧ L' ≠ shut ∧ L'.flatPtr = shut.flatPtr ∧
      GuestMapped .v3 env L' faultGuest t (SkewTableOk cap) ∧
      L'.LoadHit faultGuest 0x500000000 8 := by
  have hat : AtCallback env initial := by unfold AtCallback; decide +kernel
  have ok : X64HostOracle.GuestLoadOk faultGuest 0x500000000 8 :=
    ⟨by decide, by decide, .inr ⟨0, by decide, by decide, by decide⟩⟩
  obtain ⟨t, g', call⟩ := H.returns (g := g) (.inl (.inr ⟨_, _, _, _, _, entry⟩))
  obtain ⟨hg, live, L', flat, map, hit, _⟩ := H.load_open call entry ok
  subst g'
  refine ⟨t, L', .succ (ms₁ := (t, g)) (.inr ⟨hat, call⟩) (.zero _), live, ?_, flat, map, hit⟩
  rintro rfl
  exact entry.missed hit

#trjitt_verify_axioms opens_zero
end Trjitt.Backend.Arm64SlowMem.LazyReader.Witness
