-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Cert

/-!
# The reference semantics as a machine

`vm p sys` is `stepInsn`, with the compute units that a run needs. Nothing is asked of the memory but that the function's frames are stack and
that its output lies in the stack, the input or the heap: accounts mapped as regions of their own (`extRegions`)
may be there, and are not touched.

**`Certified`** is the contract for a call; `Certified.of` has it from the certificate.
-/

namespace Trjitt.Decompile.Udiv128
open Sbpf MemFrame Summary

/-! ## Memory with regions of its own for accounts -/

/-- What a load gives that lands in none of the four regions. -/
def beside (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth) (b : UInt64) : Option UInt64 :=
  if m.stack.isStackGapFault cfg b w.bytes then none else loadExtRegions m.extRegions w b

theorem load_any (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth) (b : UInt64) :
    m.loadWithCfg cfg w b = match locate cfg m b w.bytes true with
      | some x => some (readAt w (getRegion m x.1).data x.2)
      | none => beside cfg m w b := by
  have he : (if m.extRegions.isEmpty then none else loadExtRegions m.extRegions w b) = loadExtRegions m.extRegions w b := by
    unfold loadExtRegions; split <;> rfl
  unfold GuestMem.loadWithCfg locate rest beside
  cases hg : cfg.enableStackFrameGaps
  · have hf : m.stack.isStackGapFault cfg b w.bytes = false := by simp [MemRegion.isStackGapFault, hg]
    simp only [Bool.not_false, ↓reduceIte, GuestMem.load, he, hf, Bool.false_eq_true]
    cases m.stack.offsetOf b w.bytes <;>
    cases m.input.offsetOf b w.bytes <;>
    cases m.heap.offsetOf b w.bytes <;>
    cases m.rodata.offsetOf b w.bytes <;>
    cases w <;> rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, he]
    cases m.stack.offsetOfGapped cfg.stackFrameSize b w.bytes
    · dsimp only
      cases m.stack.isStackGapFault cfg b w.bytes
      · cases m.input.offsetOf b w.bytes <;>
        cases m.heap.offsetOf b w.bytes <;>
        cases m.rodata.offsetOf b w.bytes <;>
        cases w <;> rfl
      · rfl
    · cases w <;> rfl

/-- A store that lands in a region that can be written. -/
theorem store_at {cfg : AgaveConfig} {m : GuestMem} {w : MemWidth} {a : UInt64} (v : UInt64) {rid : MemRegionId} {o : Nat}
    (hl : locate cfg m a w.bytes false = some (rid, o)) (hwr : writable m rid = true) :
    m.storeWithCfg cfg w a v = some (setData m rid (writeBytesLE (getRegion m rid).data o w v)) := by
  unfold locate rest at hl
  unfold GuestMem.storeWithCfg
  cases hg : cfg.enableStackFrameGaps <;>
    simp only [hg, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl ⊢
  · simp only [GuestMem.store]
    split at hl
    · rename_i o' hs; cases hl
      simp only [writable] at hwr; simp [hs, hwr, setData, getRegion]
    · rename_i hs
      rw [hs]; dsimp only
      split at hl
      · rename_i o' hi; cases hl
        simp only [writable] at hwr; simp [hi, hwr, setData, getRegion]
      · rename_i hi
        rw [hi]; dsimp only
        split at hl
        · rename_i o' hh; cases hl
          simp only [writable] at hwr; simp [hh, hwr, setData, getRegion]
        · cases hl
  · split at hl
    · rename_i o' hs; cases hl
      simp only [writable] at hwr; simp [hs, hwr, setData, getRegion]
    · rename_i hs
      rw [hs]; dsimp only
      split at hl
      · cases hl
      · rename_i hgf
        rw [ite_eq_right hgf]
        split at hl
        · rename_i o' hi; cases hl
          simp only [writable] at hwr; simp [hi, hwr, setData, getRegion]
        · rename_i hi
          rw [hi]; dsimp only
          split at hl
          · rename_i o' hh; cases hl
            simp only [writable] at hwr; simp [hh, hwr, setData, getRegion]
          · cases hl

theorem beside_setData (cfg : AgaveConfig) (m : GuestMem) (rid : MemRegionId) (d : ByteArray) (hsz : d.size = (getRegion m rid).data.size)
    (w : MemWidth) (b : UInt64) : beside cfg (setData m rid d) w b = beside cfg m w b := by
  unfold beside
  rw [extRegions_setData]
  cases rid <;> first
    | rfl
    | (simp only [getRegion] at hsz; simp only [setData, gapFault_data _ _ hsz])

/-! ### Where a store landed -/

/-- What a successful store to a writable place did. -/
theorem stored {cfg : AgaveConfig} {m m' : GuestMem} {w : MemWidth} {a v : UInt64} (hw : Writable cfg m a w.bytes)
    (hs : m.storeWithCfg cfg w a v = some m') : ∃ rid o, locate cfg m a w.bytes false = some (rid, o) ∧ rid ≠ .rodata ∧
      m' = setData m rid (writeBytesLE (getRegion m rid).data o w v) := by
  obtain ⟨rid, o, hl, hwr⟩ := hw
  rw [store_at v hl hwr] at hs
  exact ⟨rid, o, hl, (fun e => by subst e; cases hwr), (Option.some.inj hs).symm⟩

theorem far_any {cfg : AgaveConfig} {m m' : GuestMem} {w w' : MemWidth} {a v b : UInt64} (hw : Writable cfg m a w.bytes)
    (hs : m.storeWithCfg cfg w a v = some m') (h : Apart a w.bytes.toNat b w'.bytes.toNat) :
    m'.loadWithCfg cfg w' b = m.loadWithCfg cfg w' b := by
  obtain ⟨rid, oa, hl, hr, rfl⟩ := stored hw hs
  have hsz := writeBytesLE_size (getRegion m rid).data oa w v
  rw [load_any, load_any, locate_setData _ _ _ _ hsz, beside_setData _ _ _ _ hsz]
  cases hb : locate cfg m b w'.bytes true with
  | none => rfl
  | some x =>
    obtain ⟨rid', ob⟩ := x
    dsimp only
    congr 1
    by_cases he' : rid = rid'
    · subst he'
      rw [getRegion_setData _ hr]
      exact readAt_write _ _ _ _ _ _ (locate_apart hl hb h)
    · rw [getRegion_setData_ne _ he']

theorem writable_any {cfg : AgaveConfig} {m m' : GuestMem} {w : MemWidth} {a v b len : UInt64} (hw : Writable cfg m a w.bytes)
    (hs : m.storeWithCfg cfg w a v = some m') (h : Writable cfg m b len) : Writable cfg m' b len := by
  obtain ⟨rid, oa, -, -, rfl⟩ := stored hw hs
  obtain ⟨rid', o, hl, hw⟩ := h
  exact ⟨rid', o, by rw [locate_setData _ _ _ _ (writeBytesLE_size ..)]; exact hl, by rw [writable_setData]; exact hw⟩

theorem layout_any {cfg : AgaveConfig} {m m' : GuestMem} {w : MemWidth} {a v : UInt64} (hw : Writable cfg m a w.bytes)
    (hs : m.storeWithCfg cfg w a v = some m') : MemLayoutEq m m' := by
  obtain ⟨rid, oa, -, hr, rfl⟩ := stored hw hs
  have hsz := writeBytesLE_size (getRegion m rid).data oa w v
  cases rid <;> first | exact absurd rfl hr | simp_all [MemLayoutEq, setData, getRegion]

/-! ### The stack -/

/-- Where an access of `len` bytes lands in the stack region. -/
def stackAt (cfg : AgaveConfig) (m : GuestMem) (a len : UInt64) : Option Nat :=
  if !cfg.enableStackFrameGaps then m.stack.offsetOf a len else m.stack.offsetOfGapped cfg.stackFrameSize a len

/-- Eight bytes of stack that can be written. -/
def OnStack (cfg : AgaveConfig) (m : GuestMem) (a : UInt64) : Prop := m.stack.writable = true ∧ (stackAt cfg m a 8).isSome

theorem readU32_low (d : ByteArray) (o : Nat) : (readU32LE d o).toUInt64 = readU64LE d o &&& 0xFFFFFFFF := by
  unfold readU64LE
  generalize readU32LE d o = lo
  generalize readU32LE d (o + 4) = hi
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i h
  have hm : (0xFFFFFFFF#64).getLsbD i = decide (i < 32) := by
    rw [show (0xFFFFFFFF#64) = BitVec.ofNat 64 (2 ^ 32 - 1) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [h]
  simp only [UInt32.toBitVec_toUInt64, UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    BitVec.getLsbD_and, BitVec.getLsbD_or]
  rw [show (0xFFFFFFFF : UInt64).toBitVec = 0xFFFFFFFF#64 from rfl, hm]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32]
    exact fun _ => BitVec.getLsbD_of_ge _ _ (by omega)

theorem stackAt_narrow {cfg : AgaveConfig} {m : GuestMem} {a : UInt64} {o : Nat} (h : stackAt cfg m a 8 = some o) :
    stackAt cfg m a 4 = some o := by
  have flat : ∀ {o}, m.stack.offsetOf a 8 = some o → m.stack.offsetOf a 4 = some o := by
    intro o h
    unfold MemRegion.offsetOf at h ⊢
    simp only [show (8 : UInt64).toNat = 8 from rfl, show (4 : UInt64).toNat = 4 from rfl] at h ⊢
    split at h
    · rename_i hg
      rw [ite_eq_left hg]
      split at h
      · cases h; rw [ite_eq_left (by omega)]
      · cases h
    · cases h
  unfold stackAt at h ⊢
  split at h
  · rename_i hg; rw [ite_eq_left hg]; exact flat h
  · rename_i hg
    rw [ite_eq_right hg]
    unfold MemRegion.offsetOfGapped at h ⊢
    split at h
    · rename_i hz; rw [ite_eq_left hz]; exact flat h
    · rename_i hz
      rw [ite_eq_right hz]
      split at h
      · rename_i hv
        rw [ite_eq_left hv]
        simp only [show (8 : UInt64).toNat = 8 from rfl, show (4 : UInt64).toNat = 4 from rfl, Bool.or_eq_true,
          beq_iff_eq, decide_eq_true_eq] at h ⊢
        split at h
        · cases h
        · rename_i hc
          rw [ite_eq_right (by omega)]
          split at h
          · cases h; rw [ite_eq_left (by omega)]
          · cases h
      · cases h

theorem stack_load {cfg : AgaveConfig} {m : GuestMem} {w : MemWidth} {a : UInt64} {o : Nat}
    (h : stackAt cfg m a w.bytes = some o) : m.loadWithCfg cfg w a = some (readAt w m.stack.data o) := by
  rw [load_any]
  unfold locate
  unfold stackAt at h
  split at h <;> rename_i hg
  · rw [ite_eq_left hg, h]; rfl
  · rw [ite_eq_right hg, h]; rfl

/-- The low half of a word of the stack is a load of four bytes. -/
theorem load_low {cfg : AgaveConfig} {m : GuestMem} {a v : UInt64}
    (hs : (stackAt cfg m a 8).isSome) (h : m.loadWithCfg cfg .b8 a = some v) :
    m.loadWithCfg cfg .b4 a = some (v &&& 0xFFFFFFFF) := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
  rw [stack_load (w := .b8) ho] at h
  cases h
  rw [stack_load (w := .b4) (stackAt_narrow ho)]
  exact congrArg some (readU32_low _ _)

theorem stack_writable {cfg : AgaveConfig} {m : GuestMem} {a : UInt64} (hw : m.stack.writable = true)
    (hs : (stackAt cfg m a 8).isSome) : Writable cfg m a 8 := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨.stack, o, ?_, hw⟩
  unfold locate
  unfold stackAt at ho
  split at ho <;> rename_i hg
  · rw [ite_eq_left hg, ho]
  · rw [ite_eq_right hg, ho]

theorem stackAt_layout {cfg : AgaveConfig} {m m' : GuestMem} (h : MemLayoutEq m m') (a len : UInt64) :
    stackAt cfg m' a len = stackAt cfg m a len := by
  obtain ⟨h1, h2, -⟩ := h
  unfold stackAt MemRegion.offsetOfGapped MemRegion.offsetOf
  rw [← h1, ← h2]

theorem OnStack.keep {cfg : AgaveConfig} {m m' : GuestMem} {a : UInt64} (h : MemLayoutEq m m') (hf : OnStack cfg m a) : OnStack cfg m' a :=
  ⟨by rw [← h.2.2.1]; exact hf.1, by rw [stackAt_layout h]; exact hf.2⟩

/-! ## One instruction -/

variable {p : VerifiedProgram} {sys : SyscallHandler}

theorem lddw {s : VmState} {pc k : Nat} {R : Regs} {m : GuestMem} {d : Reg} {v : UInt64}
    (hf : Fetch p pc (.lddw d v)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0) :
    stepInsn p sys (St s pc k R m) = .cont (St s (pc + 2) (k + 1) (R.set d.toNat v) m) := by
  unfold St
  rw [stepInsn, ite_eq_right hl, ite_eq_right (Nat.not_le.mpr hf.1), hf.2]
  simp only [VmState.setReg, Insn.slots, tick, Regs.arr_set]

theorem jump {s : VmState} {pc k : Nat} {R : Regs} {m : GuestMem} {off : Int16}
    (hf : Fetch p pc (.ja off)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0) :
    stepInsn p sys (St s pc k R m) = .cont (St s (jumpTargetPc pc off) (k + 1) R m) := by
  unfold St
  rw [stepInsn, ite_eq_right hl, ite_eq_right (Nat.not_le.mpr hf.1), hf.2]
  simp only [tick]

theorem branchI {s : VmState} {pc k : Nat} {R : Regs} {m : GuestMem} {c : JmpCond} {d : Reg} {off : Int16} {imm : Int32}
    (hf : Fetch p pc (.jcc64Imm c d off imm)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0) :
    stepInsn p sys (St s pc k R m) =
      .cont (St s (if evalJcc64 c (R.get d.toNat) (sext32To64 imm) then jumpTargetPc pc off else pc + 1) (k + 1) R m) := by
  unfold St
  rw [stepInsn, ite_eq_right hl, ite_eq_right (Nat.not_le.mpr hf.1), hf.2]
  simp only [VmState.getReg, Insn.slots, tick, Regs.arr_get]

theorem step1 {s t : VmState} (h : stepInsn p sys s = .cont t) : Reaches p sys s 1 t :=
  Reaches.cons h (Reaches.refl t)

/-- Inside a call from the state `s` at `pc` with registers `R`. -/
def pushed (s : VmState) (R : Regs) (pc : Nat) : VmState :=
  { s with frames := s.frames.push ⟨R.r6, R.r7, R.r8, R.r9, R.r10, pc + 1⟩ }

theorem enter_eq {s : VmState} {pc k f : Nat} {R : Regs} {m : GuestMem} :
    enterCall p (St s pc k R m) f = St (pushed s R pc) f (k + 1) (R.set 10 (R.get 10 + bump p)) m := by
  unfold enterCall St pushed
  simp only [VmState.getReg, Regs.arr_get, Regs.arr_set, tick]
  rfl

theorem leave_eq {s : VmState} {pc k : Nat} {R R1 : Regs} {m : GuestMem} : leave (pushed s R pc) k R1 m = St s (pc + 1) k (back R1 R) m := by
  unfold leave pushed St
  simp only [Array.back!_push, Array.pop_push]
  rfl

/-- **The reference semantics.** `Go` holds for every state with these registers and this memory that can pay for the run. -/
def vm (p : VerifiedProgram) (sys : SyscallHandler) : World p where
  S := VmState
  Mem := GuestMem
  load m w a := m.loadWithCfg p.cfg w a
  store m a v := m.storeWithCfg p.cfg .b8 a v
  ok m a := Writable p.cfg m a 8
  own m a := OnStack p.cfg m a
  room s d := s.frames.size + d < p.cfg.maxCallDepth
  push s R pc := pushed s R pc
  Go s pc R m n pc' R' m' := ∀ k N, Budget s N → k + n ≤ N → Reaches p sys (St s pc k R m) n (St s pc' (k + n) R' m')
  Trap s pc R m := ∀ k N, Budget s N → k + 1 ≤ N → ∃ t, stepInsn p sys (St s pc k R m) = .halt .divByZeroOrOverflow t
  own_ok h := stack_writable h.1 h.2
  store_some v h := store_some (w := .b8) v h
  keep_ok hw hs h := writable_any (w := .b8) hw hs h
  keep_own hw hs h := h.keep (layout_any (w := .b8) hw hs)
  self _ hs := Trjitt.Ir.guestMem_loadWithCfg_storeWithCfg_b8_self _ _ _ _ _ hs
  far hw hs h := far_any (w := .b8) hw hs h
  low h hv := load_low h.2 hv
  room_le h hd := by omega
  room_push h := by simp only [pushed, Array.size_push]; omega
  refl := fun _ _ _ _ => Reaches.refl _
  trans h1 h2 := fun k N hb hk => by
    rw [← Nat.add_assoc]; exact (h1 k N hb (by omega)).trans (h2 _ N hb (by omega))
  aluI hf hv := fun _ _ hb hk => step1 (Summary.aluI hf (live hb hk) hv)
  aluR hf hv := fun _ _ hb hk => step1 (Summary.aluR hf (live hb hk) hv)
  trap {s pc R m op d r} hf ho hz := fun k N hb hk => by
    have he : evalAlu64 p.version op false (R.get d.toNat) (R.get r.toNat) = none := by
      rcases ho with rfl | rfl <;> simp [evalAlu64, hz]
    unfold St
    rw [stepInsn, ite_eq_right (live hb hk), ite_eq_right (Nat.not_le.mpr hf.1), hf.2]
    simp only [VmState.getReg, Regs.arr_get, he]
    exact ⟨_, rfl⟩
  lddw hf := fun _ _ hb hk => step1 (lddw hf (live hb hk))
  ldx hf hv := fun _ _ hb hk => step1 (Trjitt.Decompile.Summary.load hf (live hb hk) hv)
  stx hf hv := fun _ _ hb hk => step1 (Trjitt.Decompile.Summary.store hf (live hb hk) hv)
  ja hf := fun _ _ hb hk => step1 (jump hf (live hb hk))
  jccI hf _ := fun _ _ hb hk => step1 (branchI hf (live hb hk))
  jccR hf := fun _ _ hb hk => step1 (Trjitt.Decompile.Summary.branchR hf (live hb hk))
  call {s pc R m f n pc1 R1 m1} hf h1 h2 hr hx hgo := fun k N hb hk => by
    have e := step_call (sys := sys) (c := St s pc k R m) hf (live hb (by omega)) ⟨⟨h1, h2⟩, hr⟩
    rw [enter_eq] at e
    have hb' : Budget (pushed s R pc) N := hb
    have a := hgo (k + 1) N hb' (by omega)
    have b := exit (sys := sys) (R := R1) (m := m1) (k := k + 1 + n) hx (live hb' (by omega)) (by simp [pushed])
    rw [leave_eq] at b
    have := (step1 e).trans (a.trans (step1 b))
    rw [show 1 + (n + 1) = n + 2 by omega, show k + 1 + n + 1 = k + (n + 2) by omega] at this
    exact this

/-! ## The contract of a call -/

/-- The registers of a state. -/
abbrev regs (st : VmState) : Regs := Regs.ofArray st.regs

theorem entry_state {st : VmState} (h : st.regs.size = 11) : St st st.pc 0 (regs st) st.mem = st := by
  unfold St
  rw [Regs.ofArray_arr h]
  simp

/-- **What a certificate says of a function**, for every state at its entry inside a call: it returns, after exactly `s.steps` instructions and at
most `s.bound`, with the words of its kind, and changes no byte but its output and its own frames. -/
def Certified (p : VerifiedProgram) (sys : SyscallHandler) (f : Nat) (s : Spec) : Prop :=
  ∀ st : VmState, st.pc = f → 0 < st.frames.size → st.regs.size = 11 → Pre (vm p sys) s.depth s.len st ((regs st).get 10) ((regs st).get 1) st.mem →
    s.ok (regs st) → Budget st s.bound →
    ∃ t, s.steps (regs st) ≤ s.bound ∧ Reaches p sys st (s.steps (regs st)) t ∧ Returned st t ∧ t.cu = st.cu - Int64.ofInt (s.steps (regs st)) ∧
      t = { st with pc := t.pc, cu := t.cu, regs := t.regs, frames := t.frames, mem := t.mem } ∧ t.regs.size = 11 ∧
      Post (vm p sys) s (s.words (regs st)) (regs st) st.mem (regs t) t.mem

/-- The end of a run at a return: the state the caller has. -/
theorem return_at {st : VmState} (hfr : 0 < st.frames.size) (hs : st.regs.size = 11) {n b : Nat} (hb : Budget st b) (hn : n + 1 ≤ b) {pc : Nat} {R : Regs}
    {m : GuestMem} (hgo : (vm p sys).Go st st.pc (regs st) st.mem n pc R m) (hf : Fetch p pc .exit) :
    Reaches p sys st (n + 1) (leave st (n + 1) R m) := by
  have a := hgo 0 b hb (by omega)
  rw [entry_state hs, Nat.zero_add] at a
  exact a.trans (step1 (exit hf (live hb hn) hfr))

theorem Post.of_leave {s : Spec} {w : List UInt64} {st : VmState} {k : Nat} {R0 R : Regs} {m0 m : GuestMem} (h : Post (vm p sys) s w R0 m0 R m) :
    Post (vm p sys) s w R0 m0 (regs (leave st k R m)) (leave st k R m).mem := by
  have e : ∀ R : Regs, Regs.ofArray R.arr = R := fun _ => rfl
  have e0 : (regs (leave st k R m)).get 0 = R.get 0 := by unfold regs leave; dsimp only; rw [e]; rfl
  have e1 : (regs (leave st k R m)).get 1 = R.get 1 := by unfold regs leave; dsimp only; rw [e]; rfl
  exact ⟨h.frame, fun hr => by rw [e0, e1]; exact h.inRegs hr, h.inMem⟩

theorem Certified.of {f : Nat} {s : Spec} (h : CertIn (vm p sys) f s) : Certified p sys f s := by
  intro st hpc hfr hs hp hok hb
  subst hpc
  obtain ⟨n, pc, R, m, h1, h2, h3, h4, h5⟩ := h st (regs st) st.mem hp hok
  rw [← h1]
  exact ⟨leave st (n + 1) R m, h2, return_at hfr hs hb h2 h3 h4, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, h5.of_leave⟩

/-- With a divisor of zero: 0 / 0 returns quotient 1 and remainder 0, anything else stops the program with a division by zero. -/
def CertifiedZero (p : VerifiedProgram) (sys : SyscallHandler) (f : Nat) (s : Spec) : Prop :=
  ∀ st : VmState, st.pc = f → 0 < st.frames.size → st.regs.size = 11 → Pre (vm p sys) s.depth s.len st ((regs st).get 10) ((regs st).get 1) st.mem →
    Budget st s.bound → bot2 s (regs st) = 0 →
    (top2 s (regs st) = 0 → ∃ n t, n ≤ s.bound ∧ Reaches p sys st n t ∧ Returned st t ∧ t.cu = st.cu - Int64.ofInt n ∧
      Post (vm p sys) s [1, 0, 0, 0] (regs st) st.mem (regs t) t.mem) ∧
    (top2 s (regs st) ≠ 0 → ∃ n t, n ≤ s.bound ∧ ∀ fuel, runFuel p sys (fuel + n) st = .halt .divByZeroOrOverflow t)

theorem CertifiedZero.of {f : Nat} {s : Spec} (h : ZeroIn (vm p sys) f s) : CertifiedZero p sys f s := by
  intro st hpc hfr hs hp hb hz
  subst hpc
  obtain ⟨n, pc, R, m, h1, h2, h3⟩ := h st (regs st) st.mem hp hz
  rcases h3 with ⟨ht, hf, hq⟩ | ⟨ht, htr⟩
  · refine ⟨fun _ => ⟨n + 1, leave st (n + 1) R m, h1, return_at hfr hs hb h1 h2 hf, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hq.of_leave⟩, fun hne => absurd ht hne⟩
  · obtain ⟨t, htr⟩ := htr n s.bound hb h1
    have a := h2 0 s.bound hb (by omega)
    rw [entry_state hs, Nat.zero_add] at a
    refine ⟨fun h0 => absurd h0 ht, fun _ => ⟨n + 1, t, h1, fun fuel => ?_⟩⟩
    rw [show fuel + (n + 1) = (fuel + 1) + n by omega, a (fuel + 1), runFuel, htr]

/-- The checked scan pays exactly the operand-dependent cost, including
the return. No worst-case reserve is needed for the nonzero branch. -/
theorem scanOf_funded {fs : List Nat} {f : Nat} {s : Spec} (hit : (f, s) ∈ scanOf p fs)
    {st : VmState} (pc : st.pc = f) (frames : 0 < st.frames.size) (size : st.regs.size = 11)
    (pre : Pre (vm p sys) s.depth s.len st ((regs st).get 10) ((regs st).get 1) st.mem)
    (nz : s.kind.divides = true → bot2 s (regs st) ≠ 0) (paid : Budget st (s.steps (regs st))) :
    ∃ t, s.steps (regs st) ≤ s.bound ∧ Reaches p sys st (s.steps (regs st)) t ∧ Returned st t ∧
      t.cu = st.cu - Int64.ofInt (s.steps (regs st)) ∧
      Post (vm p sys) s (s.words (regs st)) (regs st) st.mem (regs t) t.mem := by
  subst f
  obtain ⟨n, pc', R, m, cost, bound, go, fetch, post⟩ :=
    scanOf_sound (vm p sys) fs _ _ hit st (regs st) st.mem pre nz
  rw [← cost] at paid ⊢
  exact ⟨leave st (n + 1) R m, bound, return_at frames size paid (Nat.le_refl _) go fetch,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, post.of_leave⟩

/-- One scanZero hit supplies a single spec. Given its CU bound,
nonzero divisors return normally, 0/0 returns [1,0,0,0], and a nonzero
dividend over zero traps, including with excess interpreter fuel. -/
theorem scanZero_funded {f : Nat} (hit : f ∈ scanZero p (scan p)) :
    ∃ s, (f, s) ∈ scan p ∧ s.kind = .divmod ∧ Certified p sys f s ∧ CertifiedZero p sys f s := by
  obtain ⟨s, mem, kind, hc, hz⟩ := scanZero_sound (vm p sys) f hit
  exact ⟨s, mem, kind, Certified.of hc, CertifiedZero.of hz⟩

#trjitt_verify_axioms scanOf_funded
#trjitt_verify_axioms scanZero_funded
#trjitt_verify_axioms Certified.of
#trjitt_verify_axioms CertifiedZero.of

end Trjitt.Decompile.Udiv128
