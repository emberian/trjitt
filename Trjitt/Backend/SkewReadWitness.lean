-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewGuestReads
import Trjitt.Backend.SkewImageWitness

namespace Trjitt.Backend.SkewReadTrace.Example
open Sbpf X64HostOracle RunReads
open SkewImageWitness (initial header account cfg shape table)
open Arm64SlowMem (chargeOne)

/-- Repeated load from the second account. The first is never requested. -/
def text : ByteArray := ⟨#[
  0x79, 0x23, 0, 0, 0, 0, 0, 0,
  0x79, 0x20, 0, 0, 0, 0, 0, 0,
  0x95, 0, 0, 0, 0, 0, 0, 0]⟩

def checked := verifyProgramWithConfig .v3 text 0 cfg
theorem accepted : checked.toOption.isSome = true := by decide +kernel
def prog := checked.toOption.get accepted

theorem verified : verifyProgramWithConfig .v3 text 0 cfg = .ok prog := by
  change checked = .ok _
  unfold prog
  generalize accepted = h
  generalize checked = z at h ⊢
  cases z with
  | ok => rfl
  | error => cases h

def cap : Capacity := fun _ => 8
def shut : HostLayout :=
  { table with ext := fun i => if i = 0 then ⟨header.toBitVec, 0, 0x501000, 8⟩
    else ⟨account.toBitVec, 0, 0x502000, 10⟩ }
def opened := shut.openRow cap 1
def load : Access := ⟨1, account, 8⟩
def result : VmState :=
  { initial with pc := 2, cu := 4, regs := #[11,header,account,11,0,0,0,0,0,0,0x200000010] }

theorem ready : X64ServingHost.LazyReader.ReadMap cap shut initial.mem ∧ Regions initial.mem := by
  have sh : shape.Of initial.mem := by
    refine ⟨fun _ => rfl, rfl, fun i hi => ?_⟩
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl
  obtain ⟨ok, r⟩ := skewTableB_sound (L := shut) (C := cap) sh (by decide +kernel)
  refine ⟨⟨ok, fun i _ f => ?_⟩, r⟩
  unfold shut at f
  dsimp only at f
  split at f <;> exact absurd f (by decide)

/-- The successful run and its physical requests are both computed from the verified text. -/
theorem finishes :
    runFuel prog chargeOne 3 initial = .halt .ok result ∧
    trace initial.mem prog chargeOne 3 initial = ⟨[load, load], false⟩ := by
  constructor <;> decide +kernel

theorem once :
    let p := trace initial.mem prog chargeOne 3 initial
    (shut.ext 0).len = 0 ∧ (shut.ext 1).len = 0 ∧
    ¬ shut.LoadHit initial.mem account 8 ∧
    Run cap initial.mem shut p.loads opened [1] ∧
    opened.LoadHit initial.mem account 8 ∧
    (opened.ext 0).len = 0 ∧ readTouched shut p.allRows [1] 0 = false ∧
    (opened.ext 1).len = 8 ∧ readTouched shut p.allRows [1] 1 = true ∧
    runFuel prog chargeOne 3 initial = .halt .ok result ∧
    ¬ (ExitCode.ok = .outOfCompute ∧ ¬ result.cu ≤ 0) := by
  simp only [finishes.2]
  have c : Candidate shut load.addr 1 :=
    ⟨by decide, by decide, fun j a b => by change j < 2 at b; omega⟩
  have req : Opens cap shut load.addr load.width 1 := ⟨c, by decide +kernel⟩
  have vx : load.Valid initial.mem := by decide +kernel
  have miss := vx.miss ready.2 c (by unfold Short; decide +kernel)
  have hit := req.hit initial.mem
  exact ⟨rfl, rfl, miss, .openOne miss req hit (.hit hit (.done _)), hit, rfl,
    by decide, by decide, by decide, finishes.1, fun h => by cases h.1⟩

theorem unread (V : SysView) (o : Nat) :
    ¬ runReads prog V chargeOne 3 initial (.ext 0 o) := by
  intro h
  have read := trace_reads initial.mem h
  rw [finishes.2] at read
  simp [Prefix.Contains, load] at read

theorem read (V : SysView) (o : Nat) (ho : o < 8) :
    runReads prog V chargeOne 3 initial (.ext 1 o) := by
  rw [runReads]
  refine .inl ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [show prog.insns[initial.pc]! = some (.ldx .b8 3 2 0) by decide +kernel]
  exact ⟨.ext 1 0, by decide +kernel, o, ho, by simp [Spot.plus]⟩

#trjitt_verify_axioms verified
#trjitt_verify_axioms ready
#trjitt_verify_axioms finishes
#trjitt_verify_axioms once
#trjitt_verify_axioms unread
#trjitt_verify_axioms read

open ExportsProved (CheckedRows replay_rows)
open SkewImageWitness (bytes)

/-- The first byte in each account at the turn. -/
def turn (a b : UInt8) : VmState :=
  withMem initial { initial.mem with extRegions :=
    #[⟨header, bytes a, false⟩, ⟨account, bytes b, true⟩] }

theorem checked_iff (a b : UInt8) :
    CheckedRows shut false [1] initial (turn a b) ↔ b = 11 := by
  constructor
  · intro h
    have hb := h.account 1 1 rfl (by decide) 0
    exact hb.symm
  · rintro rfl
    refine ⟨⟨rfl, ⟨fun r => ?_, rfl, fun i hi _ => ?_⟩⟩, fun r o => ?_, ?_⟩
    · cases r <;> exact ⟨rfl, rfl, rfl⟩
    · change i < 2 at hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals exact ⟨rfl, rfl, rfl⟩
    · cases r <;> rfl
    · intro j i home marked o
      have hj : j = 1 := by
        have lt : j < shut.count := by
          unfold readTouched at marked
          exact of_decide_eq_true (Bool.and_eq_true_iff.mp marked).1
        change j < 2 at lt
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · exact absurd marked (by decide)
        · rfl
      subst j
      change Owner.ext 1 = Owner.ext i at home
      obtain rfl : i = 1 := (Owner.ext.inj home).symm
      rfl

/-- Both loads still return eleven when the first account changes. Dropping
the only callback or changing the second account invalidates the receipt. -/
theorem replay_witness :
    let p := trace initial.mem prog chargeOne 3 initial
    byteAt initial.mem (.ext 0 0) ≠ byteAt (turn 99 11).mem (.ext 0 0) ∧
    CheckedRows shut p.allRows [1] initial (turn 99 11) ∧
    ¬ CheckedRows shut p.allRows [1] initial (turn 7 12) ∧
    (∀ K, ¬ Run cap initial.mem shut p.loads K []) ∧
    ∃ w, runFuel prog chargeOne 3 (turn 99 11) = .halt .ok w ∧
      w.getReg 0 = 11 ∧ w.getReg 3 = 11 ∧ w.cu = 4 := by
  have log : Run cap initial.mem shut (trace initial.mem prog chargeOne 3 initial).loads opened [1] :=
    once.2.2.2.1
  have valid := trace_valid initial.mem prog chargeOne 3 initial
  have ok : CheckedRows shut (trace initial.mem prog chargeOne 3 initial).allRows [1] initial (turn 99 11) := by
    rw [finishes.2]; exact (checked_iff 99 11).mpr rfl
  obtain ⟨w, hw, rest, _⟩ := replay_rows ready.1.skew ready.2 log ok finishes.1
  refine ⟨by decide +kernel, ok, ?_, ?_, w, hw, ?_⟩
  · rw [finishes.2]; exact fun h => absurd ((checked_iff 7 12).mp h) (by decide)
  · intro K bad
    have demand := ((log.cost ready.2 ready.1.skew valid).2 1).mp (by simp)
    exact List.not_mem_nil (((bad.cost ready.2 ready.1.skew valid).2 1).mpr demand)
  · rw [rest]
    exact ⟨rfl, rfl, rfl⟩

#trjitt_verify_axioms checked_iff
#trjitt_verify_axioms replay_witness

end Trjitt.Backend.SkewReadTrace.Example
