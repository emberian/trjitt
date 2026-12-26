import Trjitt.Backend.X64ColdOocSim
import Trjitt.Backend.X64OpEmitArms
import Trjitt.Backend.X64MemServe

/-!
# The call and fault code of a compiled program

`Emits.at_label` puts what the emitter wrote at a label of `compileX64` into the image, as the
item lists the call theorems read. For the shared fault dispatcher and the syscall trampoline of
every compiled program this leaves no hypothesis about the image
(`compiled_faultShared_items`, `compiled_front`).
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

/-- **The memory routine and the syscall trampoline of every compiled program with syscalls**, and where its label is. -/
theorem compiled_front (h : DriverFits ir plan) (hsys : plan.hasSyscalls = true) (hgap : plan.cfg.enableStackFrameGaps = false) :
    ItemsAt (compileX64 ir plan).code (land ir plan) (land ir plan (ir.numSlots + 8).toUInt32)
        (X64MemRoutine.frontItems (ir.numSlots + 10).toUInt32 (ir.numSlots + 11).toUInt32
          (ir.numSlots + 1).toUInt32) ∧
      TrampAt (compileX64 ir plan).code (land ir plan)
        (land ir plan (ir.numSlots + 8).toUInt32 + 1591) (x64FrameBias ir plan.cfg)
        (ir.numSlots + 18).toUInt32 (ir.numSlots + 0).toUInt32 := by
  rw [land_fixed h (by decide)]
  have L := compiled_syscallTramp h hsys
  unfold emitSyscallFront at L
  rw [hgap] at L
  have E := (X64MemRoutine.front_emits (sStore ir (drvInp plan)).cb (drvTargets ir (drvInp plan)).winExtLoad
    (drvTargets ir (drvInp plan)).winExtStore (drvTargets ir (drvInp plan)).translateLoad).trans
    (trampoline_emits _ (drvTargets ir (drvInp plan)))
  have I := Emits.at_label h L E fun opc t hm => by
    have hm' : t = (ir.numSlots + 18).toUInt32 ∨ t = (ir.numSlots + 0).toUInt32 ∨
        t = (ir.numSlots + 10).toUInt32 ∨ t = (ir.numSlots + 11).toUInt32 ∨
        t = (ir.numSlots + 1).toUInt32 := by
      rcases List.mem_append.mp hm with hm | hm
      · rcases X64MemRoutine.front_callees _ _ _ _ _ hm with h1 | h1 | h1
        · exact .inr (.inr (.inl h1))
        · exact .inr (.inr (.inr (.inl h1)))
        · exact .inr (.inr (.inr (.inr h1)))
      · simp only [trampItems, trEntry, trSync, trCall, trHint, trConsume, trResume, trReturn, trRefresh,
          trRefill, trNull, trAbort, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          false_or, reduceCtorEq, Item.rel.injEq] at hm
        rcases hm with ⟨-, h1⟩ | ⟨-, h1⟩
        · exact .inl h1
        · exact .inr (.inl h1)
    rcases hm' with rfl | rfl | rfl | rfl | rfl
    · exact (fixedId_lt h (by decide)).2
    · exact (fixedId_lt h (by decide)).2
    · exact (fixedId_lt h (by decide)).2
    · exact (fixedId_lt h (by decide)).2
    · exact (fixedId_lt h (by decide)).2
  obtain ⟨I1, I2⟩ := itemsAt_append.mp I
  rw [frontItems_len] at I2
  exact ⟨I1, trampAt_of_items I2⟩

#trjitt_verify_axioms Emits.at_label
#trjitt_verify_axioms compiled_faultShared_items
#trjitt_verify_axioms compiled_front

end Trjitt.Backend.X64OpSimCall
