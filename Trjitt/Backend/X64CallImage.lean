import Trjitt.Backend.X64ColdOocSim
import Trjitt.Backend.X64OpEmitArms
import Trjitt.Backend.X64OpSimSyscall

/-!
# The call and fault code of a compiled program

`Emits.at_label` puts what the emitter wrote at a label of `compileX64` into the image, as the
item lists the call theorems read. For the shared fault dispatcher and the syscall trampoline of
every compiled program this leaves no hypothesis about the image
(`compiled_faultShared_items`, `compiled_trampAt`).
-/

namespace Trjitt.Backend.X64OpSimCall

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64CallKit Trjitt.Backend.X64ColdOoc

variable {ir : PackedIrProg} {plan : MachPlan}

/-- Items emitted at a label of a compiled program, in its image. -/
theorem Emits.at_label (h : DriverFits ir plan) {tid : Nat} {b b' : CodeBuf} {is : List Item}
    (L : LabelAt ir plan tid b b') (E : Emits b b' is)
    (ht : ∀ opc t, Item.rel opc t ∈ is → t.toNat < (compileX64CodeBuf ir plan).2.size) :
    ItemsAt (compileX64 ir plan).code (land ir plan) (finalAt ir plan tid) is := by
  unfold finalAt
  rw [L.offset]
  exact E.link _ _ L.wf L.ext (wf_compiled h) fun opc t hm =>
    ⟨ht opc t hm, (compiled_valid h _ (ht opc t hm)).1⟩

/-- The fixed target ids are all bound. -/
theorem fixedId_lt (h : DriverFits ir plan) {k : Nat} (hk : k ≤ 18) :
    (ir.numSlots + k).toUInt32.toNat = ir.numSlots + k ∧
      (ir.numSlots + k).toUInt32.toNat < (compileX64CodeBuf ir plan).2.size := by
  have h1 := (compiled_refresh h).lt
  have h2 := h.ids
  have e : (ir.numSlots + k).toUInt32.toNat = ir.numSlots + k :=
    X64SliceSim.toUInt32_toNat_of_lt (by omega)
  exact ⟨e, by omega⟩

/-- **The shared fault dispatcher of every compiled program**, as `faultStub_haltRel` reads it. -/
theorem compiled_faultShared_items (h : DriverFits ir plan) :
    ItemsAt (compileX64 ir plan).code (land ir plan)
      (land ir plan (ir.numSlots + 3).toUInt32)
      (faultSharedItems (ir.numSlots + 4).toUInt32 (ir.numSlots + 0).toUInt32) := by
  rw [land_fixed h (by decide)]
  refine Emits.at_label h (compiled_faultShared h) (faultShared_emits _ _) fun opc t hm => ?_
  simp only [faultSharedItems, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
    Item.rel.injEq] at hm
  rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact (fixedId_lt h (by decide)).2
  · exact (fixedId_lt h (by decide)).2

/-- **The syscall trampoline of every compiled program with syscalls**, as `callSyscall_done`
    reads it. -/
theorem compiled_trampAt (h : DriverFits ir plan) (hsys : plan.hasSyscalls = true) :
    TrampAt (compileX64 ir plan).code (land ir plan)
      (land ir plan (ir.numSlots + 8).toUInt32) (x64FrameBias ir plan.cfg)
      (ir.numSlots + 18).toUInt32 (ir.numSlots + 0).toUInt32 := by
  rw [land_fixed h (by decide)]
  refine trampAt_of_items (Emits.at_label h (compiled_syscallTramp h hsys) (trampoline_emits _ _)
    fun opc t hm => ?_)
  have hm' : t = (ir.numSlots + 18).toUInt32 ∨ t = (ir.numSlots + 0).toUInt32 := by
    simp only [trampItems, trEntry, trSync, trCall, trHint, trConsume, trResume, trReturn, trRefresh,
      trRefill, trNull, trAbort, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      false_or, reduceCtorEq, Item.rel.injEq] at hm
    rcases hm with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact Or.inl h1
    · exact Or.inr h1
  rcases hm' with rfl | rfl
  · exact (fixedId_lt h (by decide)).2
  · exact (fixedId_lt h (by decide)).2

#trjitt_verify_axioms Emits.at_label
#trjitt_verify_axioms compiled_faultShared_items
#trjitt_verify_axioms compiled_trampAt

end Trjitt.Backend.X64OpSimCall
