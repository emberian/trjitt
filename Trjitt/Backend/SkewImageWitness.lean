-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64SkewFull
import Trjitt.Backend.X64SkewFull
import Trjitt.Backend.TextImage
import Trjitt.Backend.TargetBytesProofs
import Trjitt.RunReads

/-! The verified input used by tests/SkewImage.lean and tests/skew_image.py.
The two loads feed a CoW store. The syscall costs one extra CU. -/
namespace Trjitt.Backend.SkewImageWitness

open Sbpf Ir RunReads X64HostOracle
open Arm64SlowMem (chargeOne chargeOne_admitted)

def text : ByteArray := ⟨#[
  0x79, 0x13, 0, 0, 0, 0, 0, 0,       -- r3 := header
  0x79, 0x20, 0, 0, 0, 0, 0, 0,       -- r0 := account data
  0x0f, 0x30, 0, 0, 0, 0, 0, 0,       -- r0 += r3
  0x7b, 0x02, 0, 0, 0, 0, 0, 0,       -- account data := r0
  0x85, 0, 0, 0, 0xcd, 0xab, 0, 0,    -- syscall 0xabcd
  0x95, 0, 0, 0, 0, 0, 0, 0]⟩

def cfg : AgaveConfig := { maxCallDepth := 1, stackFrameSize := 16 }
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

def header : UInt64 := 0x500000000
def account : UInt64 := 0x500001000
def bytes (n : UInt8) : ByteArray := ⟨#[n,0,0,0,0,0,0,0]⟩
def guest (n : UInt8) : GuestMem :=
  { canonicalStackGuestMem .v3 16 with
    extRegions := #[⟨header, bytes 7, false⟩, ⟨account, bytes n, true⟩] }

def initial : VmState where
  regs := #[0,header,account,0,0,0,0,0,0,0,0x200000010]
  pc := 0
  cu := 7
  frames := #[]
  mem := guest 11

def finalState : VmState :=
  { initial with
    pc := 5, cu := 0, mem := guest 18
    regs := #[18,header,account,7,0,0,0,0,0,0,0x200000010] }

def cap : Capacity := fun v => if v = account.toBitVec then 8 else 0

def table : HostLayout where
  flatPtr r := if r = .stack then 0x400000 else 0
  opened r := if r = .stack then 16 else 0
  acct i := if i = 0 then 0x501000 else 0x502000
  extPtr := 0x500000
  count := 2
  ext i := if i = 0 then ⟨header.toBitVec, 8, 0x501000, 0⟩
    else ⟨account.toBitVec, 0, 0x502000, 10⟩
  home i := .ext i

def shape : Shape where
  flat r := .of (getRegion initial.mem r)
  ext := #[⟨header.toNat,8,false⟩, ⟨account.toNat,8,true⟩]

theorem mapped : X64ServingHost.LazyReader.ReadMap cap table initial.mem := by
  have sh : shape.Of initial.mem := by
    refine ⟨fun _ => rfl, rfl, fun i hi => ?_⟩
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl
  refine ⟨(skewTableB_sound sh (by decide +kernel)).1, fun i _ f => ?_⟩
  unfold table at f
  dsimp only at f
  split at f <;> exact absurd f (by decide)

theorem first_read :
    table.LoadHit initial.mem header 8 ∧ ¬ table.LoadHit initial.mem account 8 ∧
    Opens cap table account 8 1 ∧
    (table.openRow cap 1).LoadHit initial.mem account 8 ∧
    ((table.openRow cap 1).ext 1).hostPtr = (table.ext 1).hostPtr ∧
    ¬ (table.openRow cap 1).StoreHit account 8 := by
  have o : Opens cap table account 8 1 := ⟨⟨by decide, by decide, fun j a b => by
    change j < 2 at b; omega⟩, by decide +kernel⟩
  refine ⟨.inr ⟨0, ⟨by decide, by decide, ?_⟩, by decide +kernel⟩, ?_, o, o.hit _, rfl, ?_⟩
  · intro j a b
    change j < 2 at b
    obtain rfl : j = 1 := by omega
    decide +kernel
  · rintro (⟨r, _, h⟩ | ⟨k, c, h⟩)
    · cases r <;> exact absurd h (by decide +kernel)
    · obtain rfl := c.unique o.cand
      exact absurd h (by decide +kernel)
  · rintro (⟨r, _, _, h⟩ | ⟨k, c, h, _⟩)
    · cases r <;> exact absurd h (by decide +kernel)
    · have eq : k = 1 := c.unique ⟨o.cand.lt, o.cand.le, o.cand.last⟩
      subst k
      exact absurd h (by decide +kernel)

def view : SysView := ⟨fun _ _ _ => False, fun _ _ _ => False⟩

def s1 := { initial.setReg 3 7 with pc := 1, cu := 6 }
def s2 := { s1.setReg 0 11 with pc := 2, cu := 5 }
def s3 := { s2.setReg 0 18 with pc := 3, cu := 4 }

section
deriving instance DecidableEq for MemRegion, GuestMem, VmState, StepOutcome

theorem steps :
    stepInsn prog chargeOne initial = .cont s1 ∧
    stepInsn prog chargeOne s1 = .cont s2 ∧
    stepInsn prog chargeOne s2 = .cont s3 := by
  decide +kernel

theorem effects : runFuel prog chargeOne 6 initial = .halt .ok finalState := by
  decide +kernel

end

theorem touches (i : Nat) (hi : i < 8) :
    runReads prog view chargeOne 6 initial (.ext 0 i) ∧
    runReads prog view chargeOne 6 initial (.ext 1 i) ∧
    runWrites prog view chargeOne 6 initial (.ext 1 i) := by
  have cover (j : Nat) : Covers (.ext j 0) 8 (.ext j i) := ⟨i,hi,by simp [Spot.plus]⟩
  obtain ⟨a,b,c⟩ := steps
  constructor
  · rw [runReads]
    refine Or.inl ⟨by decide +kernel, by decide +kernel, ?_⟩
    rw [show prog.insns[initial.pc]! = some (.ldx .b8 3 1 0) by decide +kernel]
    exact ⟨.ext 0 0, by decide +kernel, cover 0⟩
  constructor
  · simp only [runReads, a]
    refine Or.inr (Or.inl ⟨by decide +kernel, by decide +kernel, ?_⟩)
    rw [show prog.insns[s1.pc]! = some (.ldx .b8 0 2 0) by decide +kernel]
    exact ⟨.ext 1 0, by decide +kernel, cover 1⟩
  · simp only [runWrites, a, b, c]
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide +kernel, by decide +kernel, ?_⟩)))
    rw [show prog.insns[s3.pc]! = some (.stx .b8 2 0 0) by decide +kernel]
    exact ⟨.ext 1 0, by decide +kernel, by decide +kernel, cover 1⟩

def image (arch : UInt32) (preset : OptPreset) :=
  imageOf (compileFor arch #[]) preset .v3 cfg text 0

theorem compiled (arch : UInt32) (preset : OptPreset) :
    image arch preset =
      let ir := preset.pass.run (liftVerifiedProgramWithRaw prog text)
      .ok (compileFor arch #[] ir (buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir))).code :=
  imageOf_of_verified verified

#trjitt_verify_axioms verified
#trjitt_verify_axioms mapped
#trjitt_verify_axioms first_read
#trjitt_verify_axioms effects
#trjitt_verify_axioms touches
#trjitt_verify_axioms compiled
end Trjitt.Backend.SkewImageWitness
