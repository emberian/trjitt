import Trjitt.Backend.X64MemRun
import Trjitt.Backend.X64CallLink

/-!
# The emitted routine in front of the trampoline

`front_emits`: `emitX64MemFront` appends `frontItems`, the gate and the memory routine with their
two callees in place.
-/

namespace Trjitt.Backend.X64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86 Trjitt.Sbpf
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Tactics.FrameSpec (CodeBuf)

variable {l s tl : UInt32}

/-- A piece with its callee named (two-target form used by `X64MemCall`). -/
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

/-- A piece with its callee named (three-target form for `frontItems`). -/
def aimItem3 (l s tl : UInt32) : Item → Item
  | .ins bs => .ins bs
  | .rel opc t => .rel opc (aim3 l s tl t)

def aimAsm3 (l s tl : UInt32) : Asm → Asm
  | .call t => .call (aim3 l s tl t)
  | c => c

theorem labelAt_aim3 (x k : Nat) (cs : List Asm) :
    labelAt x k (cs.map (aimAsm3 l s tl)) = labelAt x k cs := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih => cases c <;> simp only [List.map_cons, aimAsm3, labelAt, ih, Asm.len]

theorem resolve_aim3 (L : Nat → Nat) (k : Nat) (cs : List Asm) :
    resolve L k (cs.map (aimAsm3 l s tl)) = (resolve L k cs).map (aimItem3 l s tl) := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih => cases c <;> simp only [List.map_cons, aimAsm3, resolve, aimItem3, ih]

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

theorem map_aim3_quiet (cs : List Asm) (h : cs.all Asm.quiet = true) :
    cs.map (aimAsm3 l s tl) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, ih h.2]
    cases c <;> first | rfl | exact Bool.noConfusion h.1

theorem viaExt_aim (va out : X64Reg) (x : UInt32) (e b : Nat) :
    (viaExt va out x e b).map (aimAsm l s) = viaExt va out (aim l s x) e b := by
  simp only [viaExt, frame, List.map_cons, List.map_nil, aimAsm]

theorem viaExt_aim3 (va out : X64Reg) (x : UInt32) (e b : Nat) :
    (viaExt va out x e b).map (aimAsm3 l s tl) = viaExt va out (aim3 l s tl x) e b := by
  simp only [viaExt, frame, List.map_cons, List.map_nil, aimAsm3]

theorem viaExtLoad_aim3 (va out : X64Reg) (x : UInt32) (e lz b : Nat) :
    (viaExtLoad va out x e lz b).map (aimAsm3 l s tl) =
      viaExtLoad va out (aim3 l s tl x) e lz b := by
  simp only [viaExtLoad, frame, List.map_cons, List.map_nil, aimAsm3]

theorem lazyHead_aim3 (va out : X64Reg) (x : UInt32) (lz : Nat) :
    (lazyHead va out x lz).map (aimAsm3 l s tl) = lazyHead va out (aim3 l s tl x) lz := by
  simp only [lazyHead, frame, List.map_cons, List.map_nil, aimAsm3]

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

theorem dispatch_quiet3 : dispatch.map (aimAsm3 l s tl) = dispatch := map_aim3_quiet _ (by decide +kernel)
theorem copyFind_quiet3 : copyFind.map (aimAsm3 l s tl) = copyFind := map_aim3_quiet _ (by decide +kernel)
theorem copyMove_quiet3 : copyMove.map (aimAsm3 l s tl) = copyMove := map_aim3_quiet _ (by decide +kernel)
theorem cmpFind_quiet3 : cmpFind.map (aimAsm3 l s tl) = cmpFind := map_aim3_quiet _ (by decide +kernel)
theorem cmpKey_quiet3 : cmpKey.map (aimAsm3 l s tl) = cmpKey := map_aim3_quiet _ (by decide +kernel)
theorem cmpDiff_quiet3 : cmpDiff.map (aimAsm3 l s tl) = cmpDiff := map_aim3_quiet _ (by decide +kernel)
theorem cmpStore_quiet3 : cmpStore.map (aimAsm3 l s tl) = cmpStore := map_aim3_quiet _ (by decide +kernel)
theorem setFind_quiet3 : setFind.map (aimAsm3 l s tl) = setFind := map_aim3_quiet _ (by decide +kernel)
theorem setFill_quiet3 : setFill.map (aimAsm3 l s tl) = setFill := map_aim3_quiet _ (by decide +kernel)
theorem leave_quiet3 : leave.map (aimAsm3 l s tl) = leave := map_aim3_quiet _ (by decide +kernel)
theorem refuse_quiet3 : refuse.map (aimAsm3 l s tl) = refuse := map_aim3_quiet _ (by decide +kernel)
theorem stackRecheck_quiet3 : stackRecheck.map (aimAsm3 l s tl) = stackRecheck :=
  map_aim3_quiet _ (by decide +kernel)
theorem look_quiet3 (va out : X64Reg) (tbl : Int32) (ext back : Nat) :
    (look va out tbl ext back).map (aimAsm3 l s tl) = look va out tbl ext back := by
  simp only [look, List.map_cons, List.map_nil, aimAsm3]

theorem memCode_aim (l s tl : UInt32) : (memCode 0 1 2).map (aimAsm3 l s tl) = memCode l s tl := by
  have h0 : aim3 l s tl 0 = l := rfl
  have h1 : aim3 l s tl 1 = s := rfl
  have h2 : aim3 l s tl 2 = tl := rfl
  unfold memCode lazyCopy2 lazyCmp1 lazyCmp2
  simp only [List.map_append, List.map_cons, List.map_nil, aimAsm3,
    viaExt_aim3, viaExtLoad_aim3, lazyHead_aim3, look_quiet3, stackRecheck_quiet3,
    h0, h1, h2, dispatch_quiet3, copyFind_quiet3, copyMove_quiet3, cmpFind_quiet3,
    cmpKey_quiet3, cmpDiff_quiet3, cmpStore_quiet3, setFind_quiet3, setFill_quiet3, leave_quiet3, refuse_quiet3]

end Quiet

theorem memItems_aim (l s tl : UInt32) :
    (memItems 0 1 2).map (aimItem3 l s tl) = memItems l s tl := by
  have e : (labelAt · 0 (memCode l s tl)) = (labelAt · 0 (memCode 0 1 2)) := funext fun x => by
    rw [← memCode_aim l s tl, labelAt_aim3]
  unfold memItems
  rw [e, ← resolve_aim3, memCode_aim]

theorem frontCode_aim (l s tl : UInt32) : frontCode.map (aimItem3 l s tl) = frontItems l s tl := by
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

theorem piece3_emits (l s tl : UInt32) (b : CodeBuf) (i : Item) :
    Emits b (emitPiece3 l s tl b i) [aimItem3 l s tl i] := by
  cases i with
  | ins bs => exact (Emits.refl b).ins (emitX64List_bytes b bs) (by rfl)
  | rel opc t => exact (Emits.refl b).rel (tid := aim3 l s tl t) (emitX64List_bytes b opc) (by rfl)

theorem pieces3_emit (l s tl : UInt32) (is : List Item) :
    ∀ b : CodeBuf, Emits b (is.foldl (emitPiece3 l s tl) b) (is.map (aimItem3 l s tl)) := by
  induction is with
  | nil => exact fun b => Emits.refl b
  | cons i is ih => exact fun b => (piece3_emits l s tl b i).trans (ih _)

/-- **The production emitter appends the gate and the routine.** -/
theorem front_emits (b : CodeBuf) (l s tl : UInt32) :
    Emits b (emitX64MemFront b l s tl) (frontItems l s tl) := by
  rw [← frontCode_aim]
  exact pieces3_emit l s tl _ b

/-- The routine calls its three callees only. -/
theorem front_callees (l s tl : UInt32) (opc : List Byte) (t : UInt32)
    (h : Item.rel opc t ∈ frontItems l s tl) : t = l ∨ t = s ∨ t = tl := by
  rw [← frontCode_aim] at h
  obtain ⟨i, -, hi⟩ := List.mem_map.mp h
  cases i with
  | ins bs => exact nomatch hi
  | rel p x =>
    simp only [aimItem3, Item.rel.injEq] at hi
    rw [← hi.2]
    unfold aim3
    split
    · exact .inl rfl
    · split
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)

#trjitt_verify_axioms front_emits

end Trjitt.Backend.X64MemRoutine
