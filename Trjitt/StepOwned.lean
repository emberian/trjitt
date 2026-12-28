-- SPDX-License-Identifier: Apache-2.0
import Trjitt.SbpfSem
import Trjitt.AxiomGate

/-!
# Steps of the reference machine that store in place

`stepInsn` holds on to the state while it stores, to report a fault with it, so every store copies its whole region: 256 KiB for a word on the stack. `stepOwned` looks
first whether the store can be done, and then takes the state apart and writes. Code behind an import of this module runs it wherever it says `stepInsn`.
-/

namespace Trjitt.Sbpf

/-- Where a store goes: one of the three flat regions, at this offset, or somewhere that needs more thought. -/
inductive StoreSpot where
  | stack (o : Nat) | input (o : Nat) | heap (o : Nat) | other

def GuestMem.storeSpot (m : GuestMem) (a len : UInt64) : StoreSpot :=
  match m.stack.offsetOf a len with
  | some o => if m.stack.writable then .stack o else .other
  | none => match m.input.offsetOf a len with
    | some o => if m.input.writable then .input o else .other
    | none => match m.heap.offsetOf a len with
      | some o => if m.heap.writable then .heap o else .other
      | none => .other

def storeOwned (prog : VerifiedProgram) (sys : SyscallHandler) (st : VmState) (w : MemWidth) (a v : UInt64) : StepOutcome :=
  match st.mem.storeSpot a w.bytes with
  | .stack o => match st with
    | ⟨regs, pc, cu, frames, ⟨ro, ⟨va, data, wr⟩, heap, input, ext⟩, fv, fl, fk, rd, rp⟩ =>
      .cont ⟨regs, pc + 1, cu - 1, frames, ⟨ro, ⟨va, writeBytesLE data o w v, wr⟩, heap, input, ext⟩, fv, fl, fk, rd, rp⟩
  | .input o => match st with
    | ⟨regs, pc, cu, frames, ⟨ro, stack, heap, ⟨va, data, wr⟩, ext⟩, fv, fl, fk, rd, rp⟩ =>
      .cont ⟨regs, pc + 1, cu - 1, frames, ⟨ro, stack, heap, ⟨va, writeBytesLE data o w v, wr⟩, ext⟩, fv, fl, fk, rd, rp⟩
  | .heap o => match st with
    | ⟨regs, pc, cu, frames, ⟨ro, stack, ⟨va, data, wr⟩, input, ext⟩, fv, fl, fk, rd, rp⟩ =>
      .cont ⟨regs, pc + 1, cu - 1, frames, ⟨ro, stack, ⟨va, writeBytesLE data o w v, wr⟩, input, ext⟩, fv, fl, fk, rd, rp⟩
  | .other => stepInsn prog sys st

def stepOwned (prog : VerifiedProgram) (sys : SyscallHandler) (st : VmState) : StepOutcome :=
  if st.cu ≤ 0 then stepInsn prog sys st else
  if st.pc ≥ prog.numSlots then stepInsn prog sys st else
  if prog.cfg.enableStackFrameGaps then stepInsn prog sys st else
  match prog.insns[st.pc]! with
  | some (.stx w dst src off) => storeOwned prog sys st w (st.getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt)) (st.getReg src)
  | some (.stImm w dst off imm) => storeOwned prog sys st w (st.getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt)) (sext32To64 imm)
  | _ => stepInsn prog sys st

/-- What `storeOwned` writes is `GuestMem.store`. -/
theorem storeOwned_eq {prog : VerifiedProgram} {sys : SyscallHandler} {st : VmState} {w : MemWidth} {a v : UInt64}
    (h : ∀ m', st.mem.store w a v = some m' → stepInsn prog sys st = .cont { st with cu := st.cu - 1, mem := m', pc := st.pc + 1 }) :
    storeOwned prog sys st w a v = stepInsn prog sys st := by
  obtain ⟨regs, pc, cu, frames, ⟨ro, ⟨va, data, wr⟩, ⟨ha, hd, hw⟩, ⟨ia, id, iw⟩, ext⟩, fv, fl, fk, rd, rp⟩ := st
  unfold storeOwned GuestMem.storeSpot
  dsimp only at h ⊢
  unfold GuestMem.store at h
  dsimp only at h
  cases h1 : MemRegion.offsetOf ⟨va, data, wr⟩ a w.bytes with
  | some o =>
    rw [h1] at h
    cases wr with
    | true => exact (h _ rfl).symm
    | false => rfl
  | none =>
    rw [h1] at h
    cases h2 : MemRegion.offsetOf ⟨ia, id, iw⟩ a w.bytes with
    | some o =>
      rw [h2] at h
      cases iw with
      | true => exact (h _ rfl).symm
      | false => rfl
    | none =>
      rw [h2] at h
      cases h3 : MemRegion.offsetOf ⟨ha, hd, hw⟩ a w.bytes with
      | some o =>
        rw [h3] at h
        cases hw with
        | true => exact (h _ rfl).symm
        | false => rfl
      | none => rfl

@[csimp] theorem stepInsn_eq_owned : @stepInsn = @stepOwned := by
  funext prog sys st
  unfold stepOwned
  split
  · rfl
  rename_i hcu
  split
  · rfl
  rename_i hpc
  split
  · rfl
  rename_i hg
  have hg : prog.cfg.enableStackFrameGaps = false := by simpa using hg
  split
  · rename_i w dst src off hi
    refine (storeOwned_eq fun m' hm => ?_).symm
    unfold stepInsn
    rw [ite_eq_right hcu, ite_eq_right hpc, hi]
    simp only [GuestMem.storeWithCfg, hg, Bool.not_false, ite_true]
    rw [show ({ st with cu := st.cu - 1 } : VmState).getReg dst = st.getReg dst from rfl, show ({ st with cu := st.cu - 1 } : VmState).getReg src = st.getReg src from rfl, hm]
    rfl
  · rename_i w dst off imm hi
    refine (storeOwned_eq fun m' hm => ?_).symm
    unfold stepInsn
    rw [ite_eq_right hcu, ite_eq_right hpc, hi]
    simp only [GuestMem.storeWithCfg, hg, Bool.not_false, ite_true]
    rw [show ({ st with cu := st.cu - 1 } : VmState).getReg dst = st.getReg dst from rfl, hm]
    rfl
  · rfl

end Trjitt.Sbpf

#trjitt_verify_axioms Trjitt.Sbpf.stepInsn_eq_owned
