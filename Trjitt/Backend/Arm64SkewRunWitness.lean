-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64SkewRun
import Trjitt.Backend.Arm64HelperWords
import Trjitt.Backend.SkewReadWitness

/-! A concrete ARM64 load slice, including both relocated calls, the
ext-region fast prefix, the lazy helper and a combined read/write host.
The program is at its first slot with the two units already debited.
The ordinary image entry and exit are outside this slice. -/
namespace Trjitt.Backend.Arm64SlowMem.LoadRun.Pair

open Sbpf Ir Tactics.FrameSpec Tactics.LnsymSim Emit.MemAndCallSim
open Emit.Arm64BranchFrames Arm64Emit Arm64IsaLemmas Arm64HostOracle
open Arm64ColdStepper (emitArm64ExtFast)
open TargetCfgSim Arm64SliceSim Arm64MemCallProofs Arm64Relocation
open X64HostOracle (HostLayout HostSide SkewTableOk guestDisjoint)
open SkewReadTrace.Example (cap shut text prog once)
open SkewImageWitness (initial cfg account header)

set_option maxRecDepth 20000

def ir : PackedIrProg := liftVerifiedProgramWithRaw prog text

theorem version : ir.version = .v3 := by decide +kernel

def layout : EmitEnv :=
  { Arm64Driver.baseEnv ir (buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)) with
    helperLoadSlow := 0
    traps := { (default : TrapTargets) with avLoad := 1 } }

def first := emitOpToBuf {} layout 0 (.ldx .b8 3 2 0)
def both := emitOpToBuf first layout 1 (.ldx .b8 0 2 0)
def fast := both.emitArm64Words (fastWords false)
def code := fast.emitArm64Words (lazyLoadHelperWords .v3)
def offsets : Array UInt32 := #[56, 0]
def bytes := applyArm64Fixups code offsets

theorem emitted : code = emitSlowMemHelperToBuf (emitArm64ExtFast both false) .v3 cfg false := by
  rw [Arm64Driver.fast_emitted, Arm64Driver.loadWords_emitted _ _ _ rfl]
  rfl

theorem linked : relocOk code offsets = true := by decide +kernel

theorem laid : Laid loads ir layout code 0 0 2 14 2 := by
  have a : ir.getSlot 0 = .ldx .b8 3 2 0 := by decide +kernel
  have b : ir.getSlot 1 = .ldx .b8 0 2 0 := by decide +kernel
  have grow : CodeBufExtends first both := by
    refine ⟨?_, both.fixups.toList.drop 2, by decide +kernel, by decide +kernel⟩
    unfold CodeBuf.IsPrefix
    decide +kernel
  have wf : CodeBufFixupsWf first :=
    relocOk_wf (offs := offsets) (by decide +kernel)
  have e : CodeBufExtends both code :=
    (Arm64Call.emitWords_ext both (fastWords false)).trans
      (Arm64Call.emitWords_ext fast (lazyLoadHelperWords .v3))
  refine .cons (b := {}) ⟨.b8, 3, 2, 0, a, by decide, by decide⟩ (by decide +kernel)
    .empty rfl (by rw [a]; exact grow.trans e) ?_
  rw [a]
  change Laid loads ir layout code 1 7 2 14 1
  refine .cons (b := first) ⟨.b8, 0, 2, 0, b, by decide, by decide⟩ (by decide +kernel)
    wf (by decide +kernel) (by rw [b]; exact e) ?_
  rw [b]
  exact .nil 2 14

def base : BitVec 64 := 0x10000
def top : Nat := 0x300800

theorem helper (s : ArmState) (h : CodeBuf.LoadedArm64 s base bytes) :
    HelperAt false base (wordOf offsets layout.helperLoadSlow) s (lazyLoadHelperWords ir.version) := by
  have wf : CodeBufFixupsWf both :=
    relocOk_wf (offs := offsets) (by decide +kernel)
  rw [version, show wordOf offsets layout.helperLoadSlow = 14 by decide +kernel]
  refine .inr ⟨Arm64Call.hasWords_emitted (cb := code) (offs := offsets) h _ wf
      (by decide +kernel) (Arm64Call.emitWords_ext fast (lazyLoadHelperWords .v3)), ?_⟩
  exact Arm64Call.hasWords_emitted (cb := code) (offs := offsets) h _
    (Arm64Call.emitWords_wf wf (fastWords false)) (by decide +kernel) (.refl _)

/-- Context, prefilled flat-region windows and two shut rows with backing
words seven and eleven. Each case is the byte address of a 64-bit word. -/
def dataWord : Nat → BitVec 64
  | 0x200078 | 0x2000c8 => 0x400000
  | 0x200080 | 0x2000d0 => 16
  | 0x2000b0 => 0x600000
  | 0x200108 => 0x500000
  | 0x200110 => 2
  | 0x300820 | 0x300870 => 0x400000 - 0x200000000
  | 0x300828 | 0x300878 => 16
  | 0x300830 | 0x300880 => 0 - 0x300000000
  | 0x300840 | 0x300890 => 0 - 0x400000000
  | 0x500000 => header.toBitVec
  | 0x500010 => 0x501000
  | 0x500018 => 8
  | 0x500020 => account.toBitVec
  | 0x500030 => 0x502000
  | 0x500038 => 10
  | 0x501000 => 7
  | 0x502000 => 11
  | _ => 0

def memory (a : BitVec 64) : BitVec 8 :=
  if base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + 4096 then
    (bytes.get! (a.toNat - base.toNat)).toBitVec
  else (dataWord (a.toNat / 8 * 8) >>> (8 * (a.toNat % 8))).setWidth 8

def env : HostEnv := ⟨0x200000, ⟨base, 4096⟩, ⟨0x300000,4096⟩, memory, false⟩

def state : ArmState :=
  let s := { ArmState.default with mem := memory, program := (entry bytes).program }
  let s := w .PC base (w (.GPR xCtx) env.ctx (w (.GPR xCu) 5 s))
  let s := w (.GPR 31#5) 0x300800 (w (.GPR 29#5) 0x300800 s)
  w (.GPR 11#5) 0x200000010 (w (.GPR 2#5) header.toBitVec (w (.GPR 3#5) account.toBitVec s))

theorem wf : EnvWf env := by
  constructor <;> first | (unfold HostSpan.canonicalLa48; decide) | (unfold HostSpan.disjoint; decide)

theorem owned {P : HostSpan → Prop} (z : P ⟨0, 0⟩) (stk : P ⟨0x400000, 16⟩)
    (tab : P ⟨0x500000, 64⟩) (h : P ⟨0x501000, 8⟩) (a : P ⟨0x502000, 8⟩) :
    ∀ sp, shut.Owns initial.mem sp → P sp := by
  intro sp ho
  cases ho with
  | flat r => cases r <;> first | exact z | exact stk
  | table => exact tab
  | ext i hi =>
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h
    · exact a

theorem mapped : GuestMapped .v3 env shut initial.mem state (SkewTableOk cap) := by
  have ok := SkewReadTrace.Example.ready
  refine
    { flat_vaddr := ok.2.flat_vaddr
      flat_size := ok.2.flat_size
      rodata_vaddr := by decide +kernel
      rodata_ro := rfl
      rodata_nowrap := by decide +kernel
      rodata_low := by decide +kernel
      rodata_size := by decide +kernel
      leave := by decide +kernel
      flat_ptr := fun r => by cases r <;> decide +kernel
      flat_len := fun r => by cases r <;> decide +kernel
      flat_wptr := fun r _ => by cases r <;> decide +kernel
      flat_wlen := fun r _ => by cases r <;> decide +kernel
      flat_sync := fun r => by cases r <;> decide +kernel
      ext_count := by decide +kernel
      ext_ptr := by decide +kernel
      ext_ptr_ne := by decide +kernel
      ext_at := fun k hk => by
        change k < 2 at hk
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        all_goals unfold EntryAt; decide +kernel
      ext_ok := ok.1.skew
      ext_sync := fun i j hi => by
        change i < 2 at hi
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        all_goals revert j; decide +kernel
      ext_sorted := ok.2.ext_sorted
      ext_nowrap := ok.2.ext_nowrap
      ext_flat_disj := ok.2.ext_flat_disj
      owned_canon := owned ?_ ?_ ?_ ?_ ?_
      owned_sep := owned ?_ ?_ ?_ ?_ ?_
      owned_code := owned ?_ ?_ ?_ ?_ ?_
      owned_nonnull := owned ?_ ?_ ?_ ?_ ?_
      apart := ?_ }
  any_goals (unfold HostSpan.canonicalLa48; decide +kernel)
  any_goals (unfold HostSpan.disjoint; decide +kernel)
  any_goals decide +kernel
  intro o p ho hp ne
  have casesO : ∀ q : X64HostOracle.Owner, q.Valid initial.mem →
      (∃ r, q = .flat r) ∨ q = .table ∨ q = .ext 0 ∨ q = .ext 1 := by
    intro q hq
    cases q with
    | flat r => exact .inl ⟨r, rfl⟩
    | table => exact .inr (.inl rfl)
    | ext i =>
      change i < 2 at hq
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
  unfold HostSpan.disjoint
  rcases casesO o ho with ⟨r, rfl⟩ | rfl | rfl | rfl <;>
    rcases casesO p hp with ⟨r', rfl⟩ | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl ne
    | (cases r <;> cases r' <;> first | exact absurd rfl ne | decide +kernel)
    | (cases r <;> decide +kernel)
    | (cases r' <;> decide +kernel)
    | decide +kernel

theorem tables : RegionTables .v3 shut initial.mem top state := by
  refine regionTables_of_fields mapped (W := env.field64 state) (fun _ _ => rfl) ?_
  intro c hc
  rw [List.mem_reverse, List.mem_map] at hc
  obtain ⟨item, hi, rfl⟩ := hc
  revert item
  decide +kernel

def st : PackedIrState := { vm := initial }

theorem pre : Frame ir.version env (SkewTableOk cap) shut top st.vm.mem state := by
  rw [version]
  change Frame .v3 env (SkewTableOk cap) shut top initial.mem state
  exact ⟨⟨mapped, tables, by decide +kernel, by decide +kernel, fun _ _ _ => by simp only [state, w_mem_eq] <;> rfl⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem atStart : AtWord base bytes 0 state := by
  have small : bytes.size < 4096 := by decide +kernel
  exact ⟨Arm64ProofBase.loadedArm64_of_program_eq
    (entry_loaded bytes (by omega)) (by simp only [state, w_program] <;> rfl), by decide +kernel⟩

theorem boundary : Boundary state st 2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

def host := LazyReader.full cap .v3 env wf chargeOne_admitted.1.memory
  (fun e => absurd e (by decide))

def mid := wrote st 3 11 1
def last := wrote mid 0 11 2

theorem guest :
    stepPackedIr ir chargeOne st = .cont mid ∧ stepPackedIr ir chargeOne mid = .cont last := by
  constructor
  · exact X64OpSimSlow.guest_ldx (st := st) (w := .b8) (src := 2) (off := 0) (dst := 3) (v := 11)
      (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
  · exact X64OpSimSlow.guest_ldx (st := mid) (w := .b8) (src := 2) (off := 0) (dst := 0) (v := 11)
      (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

/-- The branch into the access-violation stub is impossible on this
input. Both loads execute in one continuous oracle-machine run. -/
theorem two_loads (g : HostSide) :
    (shut.ext 0).len = 0 ∧ (shut.ext 1).len = 0 ∧
    ¬ shut.LoadHit initial.mem account 8 ∧
    ∃ k t K, 0 < k ∧ StepN (oracleMachine host) k (state,g) (t,g) ∧
      r .PC t = wordAddr base 14 ∧ r (.GPR 1#5) t = 11 ∧ r (.GPR 4#5) t = 11 ∧
      r (.GPR xCu) t = 5 ∧ Frame .v3 env (SkewTableOk cap) K top initial.mem t := by
  refine ⟨once.1, once.2.1, once.2.2.1, ?_⟩
  have exec := execute (ir := ir) (base := base) (T := top) (sys := chargeOne)
    (env := env) (P := SkewTableOk cap) (emv := layout) (cb := code) (offs := offsets)
    (pc := 0) (i := 0) (pcEnd := 2) (iEnd := 14) (len := 2)
  have hlp := helper
  have frame0 := pre
  rw [version] at exec hlp frame0
  rcases exec host g linked wf (by decide +kernel) hlp laid 0 st state shut rfl
    (by decide +kernel) rfl (by decide +kernel) boundary atStart frame0 with
    ⟨u, t, k, K, path, _, _, _, run, rel, pc, _, frame⟩ |
    ⟨d, u, t, k, K, w, dst, src, off, small, path, _, fault, _⟩
  · have equal : u = last := by
      cases path with
      | step _ s0 rest =>
        rw [guest.1] at s0
        cases s0
        cases rest with
        | step _ s1 rest =>
          rw [guest.2] at s1
          cases s1
          cases rest
          rfl
    subst u
    have pos : 0 < k := by
      by_cases zero : k = 0
      · subst k
        have eq : (state,g) = (t,g) := by cases run; rfl
        have bad := (congrArg (fun q => r .PC (Prod.fst q)) eq).trans pc.2
        change r .PC state = wordAddr base 14 at bad
        exact absurd bad (by decide +kernel)
      · omega
    exact ⟨k, t, K, pos, run, pc.2, rel.2.2 ⟨0, by decide⟩,
      rel.2.2 ⟨3, by decide⟩, rel.2.1, frame⟩
  · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    · cases path
      rw [guest.1] at fault
      cases fault
    · cases path with
      | step _ step rest =>
        rw [guest.1] at step
        cases step
        cases rest
        rw [guest.2] at fault
        cases fault

#trjitt_verify_axioms emitted
#trjitt_verify_axioms linked
#trjitt_verify_axioms laid
#trjitt_verify_axioms mapped
#trjitt_verify_axioms tables
#trjitt_verify_axioms guest
#trjitt_verify_axioms two_loads
end Trjitt.Backend.Arm64SlowMem.LoadRun.Pair
