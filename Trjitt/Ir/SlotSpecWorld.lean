-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Vm
import Trjitt.Ir.SlotSpecCert

/-!
# Packed programs as a machine for the certifier of 128-bit divisions

`packed B sys S` is a `World` (`Udiv128Sim.lean`) whose runs stay in the kept slots `S`: what the certifier says of a function then says that
`B` goes through its body, slot by slot, to its return (`Through`). The units left play no part: a run that has none halts, and so does the residual.
-/

namespace Trjitt.Ir.SlotSpec
open Trjitt.Sbpf Trjitt.Backend Trjitt.Decompile Trjitt.Decompile.MemFrame Trjitt.Decompile.Summary Trjitt.Decompile.Udiv128

/-- The instruction that a slot is the lift of. -/
def toInsn : IrOpView → Option Insn
  | .alu64Imm op d i => some (.alu64Imm op d i)
  | .alu64Reg op d s => some (.alu64Reg op d s)
  | .alu32Imm op d i => some (.alu32Imm op d i)
  | .alu32Reg op d s => some (.alu32Reg op d s)
  | .endian k d => some (.endian k d)
  | .lddw d v => some (.lddw d v)
  | .ldx w d s o => some (.ldx w d s o)
  | .stx w d s o => some (.stx w d s o)
  | .stImm w d o i => some (.stImm w d o i)
  | .ja o => some (.ja o)
  | .jcc64Imm c d o i => some (.jcc64Imm c d o i)
  | .jcc64Reg c d s o => some (.jcc64Reg c d s o)
  | .jcc32Imm c d o i => some (.jcc32Imm c d o i)
  | .jcc32Reg c d s o => some (.jcc32Reg c d s o)
  | .callImm t => some (.callImm t.toNat)
  | .callSyscall h => some (.callSyscall h)
  | .callReg r => some (.callReg r)
  | .exit => some .exit
  | _ => none

theorem toInsn_ofInsn {op : IrOpView} {i : Insn} (h : toInsn op = some i) : op = .ofInsn i := by
  cases op <;> simp only [toInsn, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp [IrOpView.ofInsn]

/-- The slots as a program. Where it starts is left out: the same functions are known, wherever a residual starts. -/
def asProg (B : PackedIrProg) : VerifiedProgram :=
  { version := B.version, entryPc := 0, numSlots := B.numSlots, insns := (Array.range B.numSlots).map fun pc => toInsn (B.getSlot pc),
    isLeader := #[], blocks := #[], pcToBlock := #[], cfg := B.cfg }

variable {B : PackedIrProg} {sys : SyscallHandler} {S : BitSet} {stops : UInt32 → Bool}

theorem fetch_slot {pc : Nat} {i : Insn} (h : Fetch (asProg B) pc i) : pc < B.numSlots ∧ B.getSlot pc = .ofInsn i := by
  obtain ⟨h1, h2⟩ := h
  have h1 : pc < B.numSlots := h1
  refine ⟨h1, toInsn_ofInsn ?_⟩
  simpa [asProg, getElem!_pos, h1] using h2

theorem fetch_call {pc f : Nat} (h : Fetch (asProg B) pc (.callImm f)) : f.toUInt32.toNat = f := by
  obtain ⟨h1, h2⟩ := h
  have h1 : pc < B.numSlots := h1
  have h2 : toInsn (B.getSlot pc) = some (.callImm f) := by simpa [asProg, getElem!_pos, h1] using h2
  cases hs : B.getSlot pc <;> rw [hs] at h2 <;> simp only [toInsn, Option.some.injEq, reduceCtorEq, Insn.callImm.injEq] at h2
  subst h2; simp

/-- A state of the packed program inside the call that `σ` describes. -/
def At (σ : VmState) (pc : Nat) (R : Regs) (m : GuestMem) (s : PackedIrState) : Prop :=
  s.vm = { σ with pc := pc, cu := s.vm.cu, regs := R.arr, mem := m } ∧ s.coldMidBlock = false

/-- Where there are no further regions, the memory keeps its shape and its image, and has none. -/
def Shape (m m' : GuestMem) : Prop := m.extRegions = #[] → MemLayoutEq m m' ∧ m'.rodata = m.rodata ∧ m'.extRegions = #[]

theorem Shape.refl (m : GuestMem) : Shape m m := fun h => ⟨memLayoutEq_refl m, rfl, h⟩
theorem Shape.trans {a b c : GuestMem} (h : Shape a b) (g : Shape b c) : Shape a c := fun he => by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩, h2, h3⟩ := h he
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩, g2, g3⟩ := g h3
  exact ⟨⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6, a7.trans b7, a8.trans b8, a9.trans b9, a10.trans b10, a11.trans b11, a12.trans b12⟩,
    g2.trans h2, g3⟩

theorem Shape.store {cfg : AgaveConfig} {m m' : GuestMem} {w : MemWidth} {a v : UInt64} (hs : m.storeWithCfg cfg w a v = some m') : Shape m m' := fun he => by
  rw [storeWithCfg_eq_locate cfg m w a v he] at hs
  cases hl : locate cfg m w.bytes a with
  | none => rw [hl] at hs; cases hs
  | some q =>
    obtain ⟨rid, o⟩ := q
    rw [hl] at hs
    simp only [Option.bind_some] at hs
    cases rid <;> simp only [storeAt] at hs
    case rodata => cases hs
    all_goals
      split at hs
      · cases hs; exact ⟨by simp [MemLayoutEq, writeBytesLE_size], rfl, he⟩
      · cases hs

/-- From kept slot to kept slot, and whatever is reached from the one is reached from the other. -/
def Goes (B : PackedIrProg) (sys : SyscallHandler) (S : BitSet) (σ : VmState) (pc : Nat) (R : Regs) (m : GuestMem) (pc' : Nat) (R' : Regs) (m' : GuestMem) : Prop :=
  Shape m m' ∧ (inS S B.numSlots pc = true → inS S B.numSlots pc' = true ∧
    ∀ Q : PackedIrState → Prop, (∀ s, At σ pc' R' m' s → Through B sys S Q s) → ∀ s, At σ pc R m s → Through B sys S Q s)

/-- One instruction, wherever it leads. -/
theorem through_one {σ : VmState} {pc : Nat} {R : Regs} {m : GuestMem} {i : Insn} {Q : PackedIrState → Prop} (hf : Fetch (asProg B) pc i) (hin : inS S B.numSlots pc = true)
    {s : PackedIrState} (hs : At σ pc R m s) (h : ∀ s', stepOpView B sys (.ofInsn i) s false = .cont s' → Through B sys S Q s') : Through B sys S Q s := by
  obtain ⟨h1, h2⟩ := fetch_slot hf
  have hpc : s.vm.pc = pc := by rw [hs.1]
  refine .step s hs.2 (by rw [hpc]; exact inS_test hin h1) fun s' hs' => h s' ?_
  by_cases hcu : s.vm.cu ≤ 0
  · simp only [stepPackedIr, hcu, ↓reduceIte] at hs'; cases hs'
  · rw [step_warm B sys s hcu (by rw [hpc]; exact h1) hs.2, hpc, h2] at hs'
    have e : ({ s with coldMidBlock := false } : PackedIrState) = s := by
      have := hs.2; cases s; simp only at this; subst this; rfl
    rwa [e] at hs'

theorem goes_one {σ : VmState} {pc pc' : Nat} {R R' : Regs} {m m' : GuestMem} {i : Insn} (hf : Fetch (asProg B) pc i) (hm : Shape m m')
    (hc : inS S B.numSlots pc = true → inS S B.numSlots pc' = true)
    (h : ∀ s, At σ pc R m s → ∀ s', stepOpView B sys (.ofInsn i) s false = .cont s' → At σ pc' R' m' s') : Goes B sys S σ pc R m pc' R' m' :=
  ⟨hm, fun hin => ⟨hc hin, fun _ hq s hs => through_one hf hin hs fun s' hs' => hq s' (h s hs s' hs')⟩⟩

theorem next_kept (hS : Closed stops B S) {pc : Nat} {i : Insn} (hf : Fetch (asProg B) pc i) (hin : inS S B.numSlots pc = true) :
    succsOk stops S B.numSlots pc (.ofInsn i) = true := by
  obtain ⟨h1, h2⟩ := fetch_slot hf
  rw [← h2]; exact hS pc h1 (inS_test hin h1)

theorem at_reg {σ : VmState} {pc : Nat} {R : Regs} {m : GuestMem} {s : PackedIrState} (h : At σ pc R m s) (r : Reg) : s.vm.getReg r = R.get r.toNat := by
  rw [h.1]; exact Regs.arr_get R r.toNat

theorem at_set {σ : VmState} {pc pc' : Nat} {R : Regs} {m : GuestMem} {s s' : PackedIrState} (h : At σ pc R m s) {d : Reg} {v : UInt64}
    (e : s'.vm = { ({ s.vm with cu := s.vm.cu - 1 } : VmState).setReg d v with pc := pc' }) (hc : s'.coldMidBlock = false) : At σ pc' (R.set d.toNat v) m s' := by
  refine ⟨?_, hc⟩
  rw [e, h.1]
  simp only [VmState.setReg, Regs.arr_set]

/-- **A packed program is a machine that the certifier can speak of.** -/
def packed (B : PackedIrProg) (sys : SyscallHandler) (S : BitSet) (hS : Closed stops B S) : World (asProg B) where
  S := VmState
  Mem := GuestMem
  load := (vm (asProg B) sys).load
  store := (vm (asProg B) sys).store
  ok := (vm (asProg B) sys).ok
  own := (vm (asProg B) sys).own
  room := (vm (asProg B) sys).room
  push := (vm (asProg B) sys).push
  Go σ pc R m _ pc' R' m' := Goes B sys S σ pc R m pc' R' m'
  Trap σ pc R m := inS S B.numSlots pc = true → ∀ (Q : PackedIrState → Prop) s, At σ pc R m s → Through B sys S Q s
  own_ok := (vm (asProg B) sys).own_ok
  store_some := (vm (asProg B) sys).store_some
  keep_ok := (vm (asProg B) sys).keep_ok
  keep_own := (vm (asProg B) sys).keep_own
  self := (vm (asProg B) sys).self
  far := (vm (asProg B) sys).far
  low := (vm (asProg B) sys).low
  room_le := (vm (asProg B) sys).room_le
  room_push := (vm (asProg B) sys).room_push
  refl := ⟨.refl _, fun h => ⟨h, fun _ hq => hq⟩⟩
  trans h1 h2 := ⟨h1.1.trans h2.1, fun h => ⟨(h2.2 (h1.2 h).1).1, fun Q hq => (h1.2 h).2 Q ((h2.2 (h1.2 h).1).2 Q hq)⟩⟩
  aluI {s pc R m op d imm v} hf hv := goes_one hf (.refl _) (fun h => next_kept hS hf h) fun s hs s' h => by
    have hv : evalAlu64 B.version op true (R.get d.toNat) (sext32To64 imm) = some v := hv
    have e : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg d = R.get d.toNat := at_reg hs d
    simp only [IrOpView.ofInsn, stepOpView, e, hv, PackedIrState.setReg, IrOpView.slotSpan, PackedStepOutcome.cont.injEq] at h
    subst h; refine at_set hs ?_ rfl
    have hpc : s.vm.pc = pc := by rw [hs.1]
    subst hpc; rfl
  aluR {s pc R m op d r v} hf hv := goes_one hf (.refl _) (fun h => next_kept hS hf h) fun s hs s' h => by
    have hv : evalAlu64 B.version op false (R.get d.toNat) (R.get r.toNat) = some v := hv
    have e : ∀ r, ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg r = R.get r.toNat := at_reg hs
    simp only [IrOpView.ofInsn, stepOpView, e, hv, PackedIrState.setReg, IrOpView.slotSpan, PackedStepOutcome.cont.injEq] at h
    subst h; refine at_set hs ?_ rfl
    have hpc : s.vm.pc = pc := by rw [hs.1]
    subst hpc; rfl
  trap {s pc R m op d r} hf ho hz := fun hin Q s hs => through_one hf hin hs fun s' h => by
    have he : evalAlu64 B.version op false (R.get d.toNat) (R.get r.toNat) = none := by rcases ho with rfl | rfl <;> simp [evalAlu64, hz]
    have e : ∀ r, ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg r = R.get r.toNat := at_reg hs
    simp only [IrOpView.ofInsn, stepOpView, e, he, reduceCtorEq] at h
  lddw {s pc R m d v} hf := goes_one hf (.refl _) (fun h => next_kept hS hf h) fun s hs s' h => by
    simp only [IrOpView.ofInsn, stepOpView, PackedIrState.setReg, IrOpView.slotSpan, PackedStepOutcome.cont.injEq] at h
    subst h; refine at_set hs ?_ rfl
    have hpc : s.vm.pc = pc := by rw [hs.1]
    subst hpc; rfl
  ldx {s pc R m w d r off v} hf hv := goes_one hf (.refl _) (fun h => next_kept hS hf h) fun s hs s' h => by
    have e : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg r = R.get r.toNat := at_reg hs r
    have hm : s.vm.mem = m := by rw [hs.1]
    have hv : m.loadWithCfg B.cfg w (R.get r.toNat + sextInt64 off.toInt) = some v := hv
    subst hm
    simp only [IrOpView.ofInsn, stepOpView, e, hv, PackedIrState.setReg, IrOpView.slotSpan, PackedStepOutcome.cont.injEq] at h
    subst h; refine at_set hs ?_ rfl
    have hpc : s.vm.pc = pc := by rw [hs.1]
    subst hpc; rfl
  stx {s pc R m d r off m'} hf hv := by
    have hv : m.storeWithCfg B.cfg .b8 (R.get d.toNat + sextInt64 off.toInt) (R.get r.toNat) = some m' := hv
    refine goes_one hf (.store hv) (fun h => next_kept hS hf h) fun s hs s' h => ?_
    have e : ∀ r, ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg r = R.get r.toNat := at_reg hs
    have hm : s.vm.mem = m := by rw [hs.1]
    subst hm
    simp only [IrOpView.ofInsn, stepOpView, e, hv, IrOpView.slotSpan, PackedStepOutcome.cont.injEq] at h
    subst h; exact ⟨by dsimp only; rw [hs.1], rfl⟩
  ja {s pc R m off} hf := goes_one hf (.refl _) (fun h => next_kept hS hf h) fun s hs s' h => by
    simp only [IrOpView.ofInsn, stepOpView, PackedStepOutcome.cont.injEq] at h
    subst h; exact ⟨by simp only [PackedIrState.clearWins]; rw [hs.1], rfl⟩
  jccI {s pc R m c d off imm} hf _ := goes_one hf (.refl _) (fun h => by
      have := next_kept hS hf h; simp only [IrOpView.ofInsn, succsOk, Bool.and_eq_true] at this
      split
      · exact this.1
      · exact this.2) fun s hs s' h => by
    have e : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg d = R.get d.toNat := at_reg hs d
    simp only [IrOpView.ofInsn, stepOpView, e, IrOpView.slotSpan, PackedStepOutcome.cont.injEq] at h
    subst h; exact ⟨by simp only [PackedIrState.clearWins]; rw [hs.1], rfl⟩
  jccR {s pc R m c d r off} hf := goes_one hf (.refl _) (fun h => by
      have := next_kept hS hf h; simp only [IrOpView.ofInsn, succsOk, Bool.and_eq_true] at this
      split
      · exact this.1
      · exact this.2) fun s hs s' h => by
    have e : ∀ r, ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg r = R.get r.toNat := at_reg hs
    simp only [IrOpView.ofInsn, stepOpView, e, IrOpView.slotSpan, PackedStepOutcome.cont.injEq] at h
    subst h; exact ⟨by simp only [PackedIrState.clearWins]; rw [hs.1], rfl⟩
  call {s pc R m f n pc1 R1 m1} hf h1 h2 hr hx hgo := by
    have hk := next_kept (stops := stops) hS hf
    obtain ⟨hsh, hgo⟩ := hgo
    refine ⟨hsh, fun hin => ?_⟩
    have hk := hk hin
    simp only [IrOpView.ofInsn, succsOk, Bool.and_eq_true] at hk
    obtain ⟨hk1, hk2⟩ := hk
    have hroom : s.frames.size + 1 < B.cfg.maxCallDepth := hr
    refine ⟨hk2, fun Q hq st hs => through_one hf hin hs fun s' h => ?_⟩
    -- the call
    have hfr : st.vm.frames = s.frames := by rw [hs.1]
    have hpc : st.vm.pc = pc := by rw [hs.1]
    simp only [IrOpView.ofInsn, stepOpView, hfr, IrOpView.slotSpan, hpc] at h
    split at h
    · cases h
    split at h
    · cases h
    simp only [PackedStepOutcome.cont.injEq] at h
    have hf32 : f.toUInt32.toNat = f := by
      exact fetch_call hf
    rw [hf32] at hk1 h
    refine (hgo hk1).2 Q (fun u hu => ?_) s' ?_
    · -- the return
      refine through_one hx (hgo hk1).1 hu fun u' h' => hq u' ?_
      have hfu : u.vm.frames = s.frames.push ⟨R.r6, R.r7, R.r8, R.r9, R.r10, pc + 1⟩ := by rw [hu.1]; rfl
      simp only [IrOpView.ofInsn, stepOpView, hfu, Array.size_push, Nat.zero_lt_succ, ↓reduceIte, Array.back!_push, Array.pop_push, gt_iff_lt, PackedStepOutcome.cont.injEq] at h'
      subst h'
      refine ⟨?_, rfl⟩
      simp only [PackedIrState.clearWins]
      rw [hu.1]
      rfl
    · subst h
      refine ⟨?_, rfl⟩
      simp only [PackedIrState.clearWins]
      rw [hs.1]
      simp only [VmState.setReg, Regs.arr_set]
      rfl

end Trjitt.Ir.SlotSpec
