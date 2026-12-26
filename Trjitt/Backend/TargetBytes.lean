import Trjitt.Backend.X64Cover
import Trjitt.Backend.Arm64CoverFast
import Trjitt.Backend.FastFinalize
import Trjitt.Backend.Arm64FastFinalize
import Trjitt.Backend.Arm64FastFinalize

/-!
# The bytes of the proved compilers

`compileFor`: the compiler of each host architecture, the one its target theorem is about (`X64Safe.target`, `Arm64TargetCompile.pipeline_adequate`).
`compileForFast` writes the same bytes and leaves out the maps nobody asked for. Hot code is emitted by one thread: the emitters' split over several is
tested against this order and not proved equal to it, so nothing that is shipped uses it.
-/

set_option autoImplicit false

namespace Trjitt.Backend

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend.X64PlannerCover (planOf planIn)

/-- The compiler for host architecture `arch`: `1` is ARMv8-A, `2` is x86-64. `order` holds start slots of blocks to place first. -/
def compileFor (arch : UInt32) (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact :=
  if arch == 1 then Arm64TargetCompile.compileArm64Target order ir plan
  else if arch == 2 then X64Safe.compileIn order ir plan
  else { code := ByteArray.empty, entryOffset := 0, pcOffsets := #[] }

theorem compileX64_code (ir : PackedIrProg) (plan : MachPlan) : (X64Emit.compileX64 ir plan).code = FastFinalize.compileX64BytesFast ir plan := by
  rw [← FastFinalize.compileX64Bytes_eq_fast]; rfl

/-- The x86-64 code for the planner's plan is the one for the plan laid out as the hint says. -/
theorem code_x64 (order : Array UInt32) (ir : PackedIrProg) :
    (compileFor 2 order ir (X64PlannerCover.planOf ir)).code = FastFinalize.compileX64BytesFast ir (planIn order ir) := by
  show (X64Safe.compileIn order ir _).code = _
  rw [X64Safe.compileIn_eq]; exact compileX64_code ir _

theorem code_arm64 (order : Array UInt32) (ir : PackedIrProg) :
    (compileFor 1 order ir (planOf ir)).code = Arm64TargetCompile.targetBytes ir (planIn order ir) := by
  show (Arm64TargetCompile.compileArm64Target order ir _).code = _
  unfold Arm64TargetCompile.compileArm64Target
  rw [X64Safe.laid_eq]; exact (Arm64TargetCompile.targetBytes_eq _ _).symm

/-- The machine code alone. -/
def codeFor (arch : UInt32) (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : ByteArray := (compileFor arch order ir plan).code

def codeForFast (arch : UInt32) (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  if arch == 1 then Arm64TargetCompile.targetBytes ir (X64Safe.laid order ir plan) else if arch == 2 then FastFinalize.compileX64BytesFast ir (X64Safe.laid order ir plan) else ByteArray.empty

@[csimp] theorem codeFor_eq_fast : @codeFor = @codeForFast := by
  funext arch order ir plan
  unfold codeFor compileFor codeForFast
  split
  · exact (Arm64TargetCompile.targetBytes_eq _ _).symm
  · split
    · unfold X64Safe.compileIn; exact compileX64_code _ _
    · rfl

/-! ## x86-64 without a stored plan

The emitter reads the planner's blocks three times (shared window checks, vector plan, code) and never the planner's fault table. So the blocks are made
once, from their headers, in the form in which the emitter reads them. -/

/-- The blocks of `r`. -/
def blocksIn (block : Nat → MachBlock) (r : ParallelEmit.Span) : Array MachBlock := Array.ofFn (n := r.hi - r.lo) fun j => block (r.lo + j.val)

/-- The first `n` blocks, made by `workers` threads. -/
def blocksOf (workers : Nat) (block : Nat → MachBlock) (n : Nat) : Array MachBlock :=
  if workers ≤ 1 || n < 128 then blocksIn block ⟨0, n⟩
  else (ParallelEmit.orderedMap (blocksIn block) (ParallelEmit.spans id (max 64 ((n + workers - 1) / workers)) 0 n)).foldl (· ++ ·) #[]

theorem blocksIn_toList (block : Nat → MachBlock) (r : ParallelEmit.Span) : (blocksIn block r).toList = r.indices.map block := by
  unfold blocksIn ParallelEmit.Span.indices
  apply List.ext_getElem <;> simp

theorem blocksOf_toList (workers : Nat) (block : Nat → MachBlock) (n : Nat) : (blocksOf workers block n).toList = (List.range' 0 n).map block := by
  unfold blocksOf
  split
  · exact blocksIn_toList block ⟨0, n⟩
  · have flat : ∀ (xs : List ParallelEmit.Span) (a : Array MachBlock),
        ((xs.map (blocksIn block)).foldl (· ++ ·) a).toList = a.toList ++ (xs.map ParallelEmit.Span.indices).flatten.map block := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih => intro a; simp only [List.map_cons, List.foldl_cons, ih, Array.toList_append, blocksIn_toList, List.flatten_cons, List.map_append, List.append_assoc]
    rw [ParallelEmit.orderedMap_eq, flat, ParallelEmit.spans, ParallelEmit.partition_covers]
    simp

/-- The emitter's input with its blocks in an array. -/
def stored (workers : Nat) (inp : X64Stream.Input) : X64Stream.Input :=
  let blocks := blocksOf workers inp.block inp.headers.size
  { inp with block := fun i => blocks[i]?.getD default }

theorem stored_eq (workers : Nat) (ir : PackedIrProg) (cfg : CfgSummary) : stored workers (X64Stream.build ir cfg) = X64Stream.build ir cfg := by
  unfold stored
  dsimp only
  congr 1
  funext i
  rw [← Array.getElem?_toList, blocksOf_toList]
  by_cases h : i < (X64Stream.build ir cfg).headers.size
  · simp only [List.getElem?_map, List.getElem?_range', h, ↓reduceIte, Option.map_some, Option.getD_some, Nat.zero_add, Nat.one_mul]
    rfl
  · rw [List.getElem?_eq_none (by simpa using h), Option.getD_none]
    show default = (Option.map _ (X64Stream.build ir cfg).headers[i]?).getD default
    rw [Array.getElem?_eq_none (by omega)]
    rfl

/-- The image of the plan for `(ir, cfg)`. -/
def x64Bytes (workers : Nat) (ir : PackedIrProg) (cfg : CfgSummary) : ByteArray :=
  let (cb, offs) := (X64Emit.layout 1 ir (stored workers (X64Stream.build ir cfg)) (invertNext := true)).1
  FastFinalize.finalizeX64BytesFast cb offs (X64Emit.mkFixedTargets ir.numSlots).pcTable

theorem x64Bytes_eq (workers : Nat) (ir : PackedIrProg) (cfg : CfgSummary) :
    x64Bytes workers ir cfg = FastFinalize.compileX64BytesFast ir (buildMachPlan ir cfg) := by
  unfold x64Bytes
  rw [stored_eq, X64Stream.build_eq]
  rfl

/-- The x86-64 planner cuts the blocks itself and reads the flags and the order alone. -/
theorem X64Stream.build_flags (ir : PackedIrProg) (order : Array UInt32) :
    X64Stream.build ir { FastFrontend.buildCallFlagsCfg ir with rpoOrder := order } =
      X64Stream.build ir { FastFrontend.buildBlockBoundsCfg ir with rpoOrder := order } := by
  obtain ⟨h1, h2, h3⟩ := FastFrontend.buildCallFlagsCfg_flags ir
  unfold X64Stream.build directBounds Reach.mask
  dsimp only
  rw [h1, h2, h3]
  rfl

theorem x64Bytes_flags (workers : Nat) (ir : PackedIrProg) (order : Array UInt32) :
    x64Bytes workers ir { FastFrontend.buildCallFlagsCfg ir with rpoOrder := order } =
      x64Bytes workers ir { FastFrontend.buildBlockBoundsCfg ir with rpoOrder := order } := by
  unfold x64Bytes
  rw [X64Stream.build_flags]

/-- `imageOf`, with the plan made by `workers` threads. -/
def imageFor (workers : Nat) (arch : UInt32) (order : Array UInt32) (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) :
    Except VerifyError ByteArray := do
  let ir := preset.pass.run (← FastFrontend.verifyAndLiftPacked ver cfg code entryPc)
  if arch == 2 then return x64Bytes workers ir { FastFrontend.buildCallFlagsCfg ir with rpoOrder := order }
  if arch == 1 then
    let bounds := { FastFrontend.buildBlockBoundsCfg ir with rpoOrder := order }
    let plan := if workers ≤ 1 then buildMachPlan ir bounds else buildMachPlanWithWorkers workers ir bounds
    return Arm64TargetCompile.targetBytes ir plan
  return ByteArray.empty

/-- **What a host gets is the image the target theorems speak of**, for every number of threads. -/
theorem imageFor_eq (workers : Nat) (arch : UInt32) (order : Array UInt32) (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) :
    imageFor workers arch order preset ver cfg code entryPc = imageOf (compileFor arch order) preset ver cfg code entryPc := by
  unfold imageFor imageOf
  simp only [buildMachPlanWithWorkers_eq, ite_self, x64Bytes_flags]
  simp only [x64Bytes_eq]
  cases FastFrontend.verifyAndLiftPacked ver cfg code entryPc with
  | error e => rfl
  | ok p =>
    show (if arch == 2 then _ else if arch == 1 then _ else _) = _
    split
    · rename_i h
      obtain rfl : arch = 2 := by simpa using h
      exact congrArg Except.ok (code_x64 order (preset.pass.run p)).symm
    split
    · rename_i h
      obtain rfl : arch = 1 := by simpa using h
      exact congrArg Except.ok (code_arm64 order (preset.pass.run p)).symm
    · rename_i h2 h1
      show _ = Except.ok (compileFor arch order _ _).code
      unfold compileFor
      rw [ite_eq_right h1, ite_eq_right h2]
      rfl

#trjitt_verify_axioms codeFor_eq_fast
#trjitt_verify_axioms X64Stream.build_flags
#trjitt_verify_axioms x64Bytes_eq
#trjitt_verify_axioms imageFor_eq

end Trjitt.Backend
