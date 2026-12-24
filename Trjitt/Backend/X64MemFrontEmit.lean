import Trjitt.Backend.X64MemRun
import Trjitt.Backend.X64CallLink

/-!
# The emitted routine in front of the trampoline

`front_emits`: `emitX64MemFront` appends `frontItems`, the gate and the memory routine with their
two callees in place.
-/

namespace Trjitt.Backend.X64MemRoutine

open ZellicX86 Trjitt.Sbpf
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Tactics.FrameSpec (CodeBuf)

variable {l s : UInt32}

/-- A piece with its callee named. -/
def aimItem (l s : UInt32) : Item → Item
  | .ins bs => .ins bs
  | .rel opc t => .rel opc (aim l s t)

def aimAsm (l s : UInt32) : Asm → Asm
  | .call t => .call (aim l s t)
  | c => c

theorem labelAt_aim (x k : Nat) (cs : List Asm) : labelAt x k (cs.map (aimAsm l s)) = labelAt x k cs := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih => cases c <;> simp only [List.map_cons, aimAsm, labelAt, ih, Asm.len]

theorem resolve_aim (L : Nat → Nat) (k : Nat) (cs : List Asm) :
    resolve L k (cs.map (aimAsm l s)) = (resolve L k cs).map (aimItem l s) := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih => cases c <;> simp only [List.map_cons, aimAsm, resolve, aimItem, ih]

/-- A piece that calls nobody. -/
def Asm.quiet : Asm → Bool
  | .call _ => false
  | _ => true

theorem map_aim_quiet (cs : List Asm) (h : cs.all Asm.quiet = true) : cs.map (aimAsm l s) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, ih h.2]
    cases c <;> first | rfl | exact Bool.noConfusion h.1

theorem viaExt_aim (va out : X64Reg) (x : UInt32) (e b : Nat) :
    (viaExt va out x e b).map (aimAsm l s) = viaExt va out (aim l s x) e b := by
  simp only [viaExt, frame, List.map_cons, List.map_nil, aimAsm]

section Quiet
set_option maxRecDepth 8192

theorem dispatch_quiet : dispatch.map (aimAsm l s) = dispatch := map_aim_quiet _ (by decide +kernel)
theorem copyFind_quiet : copyFind.map (aimAsm l s) = copyFind := map_aim_quiet _ (by decide +kernel)
theorem copyMove_quiet : copyMove.map (aimAsm l s) = copyMove := map_aim_quiet _ (by decide +kernel)
theorem cmpFind_quiet : cmpFind.map (aimAsm l s) = cmpFind := map_aim_quiet _ (by decide +kernel)
theorem cmpDiff_quiet : cmpDiff.map (aimAsm l s) = cmpDiff := map_aim_quiet _ (by decide +kernel)
theorem cmpStore_quiet : cmpStore.map (aimAsm l s) = cmpStore := map_aim_quiet _ (by decide +kernel)
theorem setFind_quiet : setFind.map (aimAsm l s) = setFind := map_aim_quiet _ (by decide +kernel)
theorem setFill_quiet : setFill.map (aimAsm l s) = setFill := map_aim_quiet _ (by decide +kernel)
theorem leave_quiet : leave.map (aimAsm l s) = leave := map_aim_quiet _ (by decide +kernel)
theorem refuse_quiet : refuse.map (aimAsm l s) = refuse := map_aim_quiet _ (by decide +kernel)

theorem memCode_aim (l s : UInt32) : (memCode 0 1).map (aimAsm l s) = memCode l s := by
  have h0 : aim l s 0 = l := by unfold aim; rw [ite_eq_left (by decide)]
  have h1 : aim l s 1 = s := by unfold aim; rw [ite_eq_right (by decide)]
  unfold memCode
  simp only [List.map_append, viaExt_aim, h0, h1, dispatch_quiet, copyFind_quiet, copyMove_quiet, cmpFind_quiet, cmpDiff_quiet, cmpStore_quiet, setFind_quiet, setFill_quiet, leave_quiet, refuse_quiet]

end Quiet

theorem memItems_aim (l s : UInt32) : (memItems 0 1).map (aimItem l s) = memItems l s := by
  have e : (labelAt · 0 (memCode l s)) = (labelAt · 0 (memCode 0 1)) := funext fun x => by
    rw [← memCode_aim l s, labelAt_aim]
  unfold memItems
  rw [e, ← resolve_aim, memCode_aim]

theorem frontCode_aim (l s : UInt32) : frontCode.map (aimItem l s) = frontItems l s := by
  unfold frontCode frontItems
  rw [List.map_append, memItems_aim]
  congr 1

theorem piece_emits (l s : UInt32) (b : CodeBuf) (i : Item) : Emits b (emitPiece l s b i) [aimItem l s i] := by
  cases i with
  | ins bs => exact (Emits.refl b).ins (emitX64List_bytes b bs) (by rfl)
  | rel opc t => exact (Emits.refl b).rel (tid := aim l s t) (emitX64List_bytes b opc) (by rfl)

theorem pieces_emit (l s : UInt32) (is : List Item) : ∀ b : CodeBuf, Emits b (is.foldl (emitPiece l s) b) (is.map (aimItem l s)) := by
  induction is with
  | nil => exact fun b => Emits.refl b
  | cons i is ih => exact fun b => (piece_emits l s b i).trans (ih _)

/-- **The production emitter appends the gate and the routine.** -/
theorem front_emits (b : CodeBuf) (l s : UInt32) : Emits b (emitX64MemFront b l s) (frontItems l s) := by
  rw [← frontCode_aim]
  exact pieces_emit l s _ b

/-- The routine calls its two callees only. -/
theorem front_callees (l s : UInt32) (opc : List Byte) (t : UInt32) (h : Item.rel opc t ∈ frontItems l s) : t = l ∨ t = s := by
  rw [← frontCode_aim] at h
  obtain ⟨i, -, hi⟩ := List.mem_map.mp h
  cases i with
  | ins bs => exact nomatch hi
  | rel p x =>
    simp only [aimItem, Item.rel.injEq] at hi
    rw [← hi.2]
    unfold aim
    split
    · exact .inl rfl
    · exact .inr rfl

#trjitt_verify_axioms front_emits

end Trjitt.Backend.X64MemRoutine
