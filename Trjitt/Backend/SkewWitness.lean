-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64SkewHost

/-! Non-vacuity at the native callback boundary. Use the serving host's
eight-byte guest and spare, but with a completely shut CoW row and a
load request. No eager layout could witness the initial mapping. -/
namespace Trjitt.Backend.X64ServingHost.LazyReader.Witness
open ZellicX86
open Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64HostOracle

def cap : Capacity := fun _ => 8
def ctx : ByteArray := faultCtx.set! 0x104 1
def page : ByteArray := (faultPage.set! 8 0).set! 24 10
def shut : HostLayout := { faultLayout with ext := fun _ => ⟨0x500000000, 0, 0x400040, 10⟩ }
def initial : State :=
  let s := X64Machine.loadImage ByteArray.empty ctx page
  { s with cpu := { s.cpu with
      rip := 0x500000, gpr := { s.cpu.gpr with rsp := 0x300FF8, rdi := 0x200000 }
      rflags := { s.cpu.rflags with df := false } } }

theorem owns {P : HostSpan → Prop} (h0 : P ⟨0, 0⟩) (h1 : P ⟨0x400000, 32⟩)
    (h2 : P ⟨0x400040, 8⟩) : ∀ sp, shut.Owns faultGuest sp → P sp := by
  intro sp h
  cases h with
  | flat rid => cases rid <;> exact h0
  | table => exact h1
  | ext i hi => obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; exact h2

set_option maxRecDepth 20000 in
theorem env_ok : EnvOk X64Machine.zellicBaseProfile.feat faultEnv initial := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, X64Rel.loadImage_noAlias _ _ _⟩
  all_goals first
    | (unfold HostSpan.canonicalLa48; decide +kernel)
    | (unfold HostSpan.disjoint; decide +kernel)
    | (unfold X86SpanPerm; decide +kernel)

set_option maxRecDepth 20000 in
theorem mapped : GuestMapped .v3 X64Machine.zellicBaseProfile.feat faultEnv shut
    faultGuest initial (ReadMap cap) := by
  refine
    { flat_vaddr := fun rid hr => by cases rid <;> first | rfl | exact absurd rfl hr
      flat_size := fun rid _ => by cases rid <;> decide +kernel
      rodata_vaddr := by decide +kernel
      rodata_ro := rfl
      rodata_nowrap := by decide +kernel
      rodata_low := by decide +kernel
      rodata_size := by decide +kernel
      leave := by decide +kernel
      flat_ptr := fun rid => by cases rid <;> decide +kernel
      flat_len := fun rid => by cases rid <;> decide +kernel
      flat_wptr := fun rid _ => by cases rid <;> decide +kernel
      flat_wlen := fun rid _ => by cases rid <;> decide +kernel
      flat_sync := fun rid i hi => by cases rid <;> exact absurd hi (Nat.not_lt_zero i)
      flat_write := fun rid _ i hi => by cases rid <;> exact absurd hi (Nat.not_lt_zero i)
      ext_count := by decide +kernel
      ext_ptr := by decide +kernel
      ext_ptr_ne := fun _ => by decide +kernel
      ext_at := fun k hk => by
        obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
        unfold ExtEntry.At; decide +kernel
      ext_ok := ?_
      policy_ok := inferInstance
      ext_write := fun k _ h => absurd h (by show ¬ ((10 : BitVec 32) &&& 3 = 1); decide)
      ext_sync := fault_ext (by unfold X86RegionBytesSynced; decide +kernel)
      ext_sorted := fun i j hij hj => absurd (Nat.lt_one_iff.mp hj) (by omega)
      ext_nowrap := fault_ext (by decide +kernel)
      ext_flat_disj := fault_ext fun rid => by
        unfold guestDisjoint; cases rid <;> decide +kernel
      owned_canon := owns ?_ ?_ ?_
      owned_read := owns ?_ ?_ ?_
      owned_sep := owns ?_ ?_ ?_
      owned_nonnull := owns ?_ ?_ ?_
      apart := ?_ }
  · have one : ∀ {k}, k < shut.count → k = 0 := fun h => Nat.lt_one_iff.mp h
    have hv : (faultGuest.extRegions[0]!).vaddr.toNat = 0x500000000 := by decide +kernel
    have hz : (faultGuest.extRegions[0]!).data.size = 8 := by decide +kernel
    refine ⟨⟨?_⟩, fun _ _ h => absurd h (by show ¬ ((10 : BitVec 32) &&& 3 = 1); decide)⟩
    refine ⟨fun k hk => ⟨show 0 < faultGuest.extRegions.size by decide, by simp [HostLayout.reveal, shut, faultLayout], by simp [HostLayout.reveal, shut, faultLayout]⟩, fun k hk => ?_, fun j k _ _ => Nat.le_refl _,
      fault_ext fun a n h1 h2 h3 h4 => ?_, fault_ext ⟨0, by decide, rfl⟩, fun j k i i' h1 h2 _ _ => absurd (one h2) (by omega), fun k hk => .inl (by obtain rfl := one hk; decide +kernel),
      fun _ => Nat.zero_le _, fun rid _ _ h => absurd h (by cases rid <;> decide +kernel)⟩
    · obtain rfl := one hk
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · rw [hv] at h3 h4; rw [hz] at h4
      exact ⟨0, ⟨by decide, h3, fun j h5 h6 => absurd (one h6) (by omega)⟩, rfl, h4⟩
  any_goals (unfold HostSpan.canonicalLa48; decide +kernel)
  any_goals (unfold X86SpanPerm; decide +kernel)
  any_goals (unfold HostSpan.disjoint; decide +kernel)
  any_goals decide +kernel
  · intro o o' ho ho' hne
    have h0 : ∀ o : Owner, o.Valid faultGuest →
        (∃ rid, o = .flat rid) ∨ o = .table ∨ o = .ext 0 := by
      intro o ho
      cases o with
      | flat rid => exact Or.inl ⟨rid, rfl⟩
      | table => exact Or.inr (Or.inl rfl)
      | ext i => exact Or.inr (Or.inr (by rw [Nat.lt_one_iff.mp ho]))
    unfold HostSpan.disjoint
    rcases h0 o ho with ⟨rid, rfl⟩ | rfl | rfl <;> rcases h0 o' ho' with ⟨rid', rfl⟩ | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | (cases rid <;> cases rid' <;> decide +kernel)
      | (cases rid <;> decide +kernel)
      | (cases rid' <;> decide +kernel)
      | decide +kernel

set_option maxRecDepth 20000 in
theorem servable :
    shut.Servable X64Machine.zellicBaseProfile.feat faultEnv faultGuest initial := by
  refine ⟨fun _ => ⟨0x400080, 8⟩, fault_ext fun _ => ?_, ?_⟩
  · refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, ?_, ?_, owns ?_ ?_ ?_⟩
    all_goals first
      | (unfold HostSpan.canonicalLa48; decide +kernel)
      | (unfold HostSpan.disjoint; decide +kernel)
      | (unfold X86SpanPerm; decide +kernel)
  · intro i j hi hj hij
    have : i = 0 := Nat.lt_one_iff.mp hi
    have : j = 0 := Nat.lt_one_iff.mp hj
    omega

set_option maxRecDepth 20000 in
theorem entry : LoadFaultEntry .v3 X64Machine.zellicBaseProfile.feat faultEnv shut
    faultGuest 0x500000000 8 0 initial (ReadMap cap) :=
  { abi := ⟨rfl, by decide +kernel, by decide +kernel, rfl⟩
    env_ok := env_ok
    kind := by decide +kernel
    fvaddr := by decide +kernel
    flen := by decide +kernel
    width_pos := by decide
    width_lt := by decide
    exit0 := by decide +kernel
    cu := by decide +kernel
    mapped := mapped
    missed := by
      rintro (⟨rid, _, len⟩ | ⟨k, cand, len⟩)
      · cases rid <;> exact absurd len (by decide +kernel)
      · obtain rfl : k = 0 := Nat.lt_one_iff.mp cand.lt
        exact absurd len (by decide +kernel) }


def H := reader cap .v3 X64Target.arch.profile faultEnv

set_option maxRecDepth 20000 in
theorem opens_zero (g : HostSide) (pos : Nat) :
    ∃ t : State, ∃ L' : HostLayout, StepN (X64Target.arch.oracleMachine H) 1 ((initial, pos), g) ((t, pos), g) ∧
      faultEnv.exitCode t.proc.mm.mem = 0 ∧ L' ≠ shut ∧ L'.flatPtr = shut.flatPtr ∧
      GuestMapped .v3 X64Target.arch.profile.feat faultEnv L' faultGuest t (ReadMap cap) ∧
      L'.Servable X64Target.arch.profile.feat faultEnv faultGuest t ∧
      L'.LoadHit faultGuest 0x500000000 8 := by
  have hat : AtCallback faultEnv initial := by unfold AtCallback; decide +kernel
  have ok : GuestLoadOk faultGuest 0x500000000 8 :=
    ⟨by decide, by decide, .inr ⟨0, by decide, by decide, by decide⟩⟩
  obtain ⟨t, g', call⟩ := H.returns (g := g) (.inl (.inr ⟨_, _, _, _, _, entry⟩))
  have live := H.load_live call entry ok
  obtain ⟨res, hg⟩ := H.load_sound call entry
  subst g'
  obtain ⟨L', flat, map, room, opened, _⟩ := res.remap
  have hit := (opened live).1
  refine ⟨t, L', .succ (ms₁ := ((t, pos), g)) (.inr ⟨hat, call, rfl⟩) (.zero _),
    live, ?_, flat, map, room servable, hit⟩
  rintro rfl
  exact entry.missed hit

#trjitt_verify_axioms opens_zero
end Trjitt.Backend.X64ServingHost.LazyReader.Witness
