import Trjitt.AxiomGate
import Trjitt.Ir.PassBase
import Trjitt.Ir.SlotSpecCert

/-!
# Snapshot resume (`Trjitt.Ir.SlotSpec`)

While the template prefix has touched no per-call value, every matching call is in *exactly*
the template's state apart from its own input bytes and its compute budget. `cleanRun` follows
the template through such steps: plain operations (no syscall), no load of a marked input
byte, no store into the input region.

`snapshotResume_sound` says a host may skip those `j` steps: starting the original program in
`resumeState st tj j` (the template's registers, pc, call stack, stack and heap; the call's own
input, `.rodata` and remaining fields; `j` compute units debited) gives, at every fuel `n`,
exactly the run the call would have had at fuel `j + n`. The budget premise says the call can
pay for the skipped steps; a host checks it with one comparison and otherwise starts at the
ordinary entry, so an out-of-compute halt inside the prefix is still reported at its
instruction.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf Trjitt.Backend

/-! ## 1. Clean marks -/

/-- No register, no saved register and no stack or heap byte is marked. Input marks are
    unconstrained. -/
structure Marks.Clean (T : Marks) : Prop where
  regs  : ∀ i, T.regs.get! i = 0
  stack : ∀ i, T.stack.get! i = 0
  heap  : ∀ i, T.heap.get! i = 0
  fm    : ∀ i : Nat, T.fm[i]! = (⟨false, false, false, false⟩ : FMark)

theorem Marks.Clean.reg {T : Marks} (h : T.Clean) (r : Reg) : T.reg r = false := by
  show (T.regs.get! r.toNat != 0) = false
  rw [h.regs]; rfl

theorem Marks.Clean.mayStop {T : Marks} (h : T.Clean) (op : IrOpView) : mayStop T op = false := by
  cases op <;> simp only [SlotSpec.mayStop, h.reg, Bool.and_false, Bool.or_false, Bool.false_and]

theorem Marks.Clean.setReg {T : Marks} (h : T.Clean) (r : Reg) : (T.setReg r false).Clean where
  regs := fun i => by
    show (T.regs.set! r.toNat (if false then 1 else 0)).get! i = 0
    rw [get!_set!]
    split
    · rfl
    · exact h.regs i
  stack := h.stack
  heap := h.heap
  fm := h.fm

theorem Marks.Clean.call {T : Marks} (h : T.Clean) : T.call.Clean where
  regs := (h.setReg 10).regs
  stack := h.stack
  heap := h.heap
  fm := fun i => by
    show (T.fm.push _)[i]! = _
    rw [h.reg, h.reg, h.reg, h.reg]
    by_cases h1 : i < T.fm.size
    · rw [getElem!_push_lt _ _ _ h1]; exact h.fm i
    · by_cases h2 : i = T.fm.size
      · subst h2; exact getElem!_push_eq _ _
      · rw [getElem!_neg _ i (by rw [Array.size_push]; omega)]; rfl

theorem Marks.Clean.ret {T : Marks} (h : T.Clean) : T.ret.Clean := by
  have hb : T.fm.back! = (⟨false, false, false, false⟩ : FMark) := by rw [back!_eq]; exact h.fm _
  have hr := ((((h.setReg 6).setReg 7).setReg 8).setReg 9).setReg 10
  refine ⟨?_, h.stack, h.heap, fun i => ?_⟩
  · unfold Marks.ret
    rw [hb]
    exact hr.regs
  · show (T.fm.pop)[i]! = _
    by_cases h1 : i < T.fm.size - 1
    · rw [getElem!_pop _ _ h1]; exact h.fm i
    · rw [getElem!_neg _ i (by rw [Array.size_pop]; exact h1)]; rfl

/-- Call stacks related under clear markers are equal. -/
theorem FramesRel.eq_of_clean {fm : Array FMark} {sf tf : Array CallFrame}
    (h : FramesRel fm sf tf) (hc : ∀ i : Nat, fm[i]! = (⟨false, false, false, false⟩ : FMark)) : sf = tf := by
  apply Array.ext
  · exact h.size
  · intro i h1 h2
    have hr := h.rel i h2
    rw [getElem!_pos sf i h1, getElem!_pos tf i h2, hc i] at hr
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr
    cases ha : sf[i]
    cases hb : tf[i]
    rw [ha, hb] at r1 r2 r3 r4 r5 r6
    simp only [CallFrame.mk.injEq]
    exact ⟨r3 rfl, r4 rfl, r5 rfl, r6 rfl, r2, r1⟩

theorem markBytes_zero (b : ByteArray) (off : Nat) (w : MemWidth) (h : ∀ i, b.get! i = 0)
    (i : Nat) : (markBytes b off w 0).get! i = 0 := by
  by_cases hin : off ≤ i ∧ i < off + w.bytes.toNat
  · by_cases hlt : i < b.size
    · exact markBytes_get!_in b off w 0 i hlt hin
    · exact get!_oob _ _ (by rw [markBytes_size]; exact hlt)
  · rw [markBytes_get!_out b off w 0 i (by omega)]; exact h i

theorem Marks.Clean.markRegion {T : Marks} (h : T.Clean) (rid : MemRegionId) (o : Nat)
    (w : MemWidth) : (T.markRegion rid o w false).Clean := by
  cases rid with
  | stack => exact ⟨h.regs, markBytes_zero _ _ _ h.stack, h.heap, h.fm⟩
  | input => exact ⟨h.regs, h.stack, h.heap, h.fm⟩
  | heap => exact ⟨h.regs, h.stack, markBytes_zero _ _ _ h.heap, h.fm⟩
  | rodata => exact h

theorem Marks.Clean.markLoc {T : Marks} (h : T.Clean) (l : SlotLoc) (o : Nat)
    (w : MemWidth) : (T.markLoc l o w false).Clean := by
  cases l with
  | flat rid => exact h.markRegion rid o w
  | ext _ => exact ⟨h.regs, h.stack, h.heap, h.fm⟩

/-! ## 2. Clean steps -/

/-- Operations of the clean prefix: every operation `cstepOp` steps except syscalls. -/
def plainOp : IrOpView → Bool
  | .alu64Imm _ _ _ | .alu64Reg _ _ _ | .alu32Imm _ _ _ | .alu32Reg _ _ _ | .endian _ _
  | .lddw _ _ | .ldx _ _ _ _ | .stx _ _ _ _ | .stImm _ _ _ _ | .ja _
  | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .callImm _ | .exit => true
  | _ => false

/-- A plain operation that loads no marked byte and stores only into the stack or heap. -/
def cleanStep (P : PackedIrProg) (op : IrOpView) (t : VmState) (T : Marks) : Bool :=
  plainOp op &&
  match op with
  | .ldx w _ src off =>
    match locateAll P.cfg t.mem w.bytes (t.getReg src + sextInt64 off.toInt) with
    | some (loc, o) => !anyMarked (T.loc loc) o w
    | none => false
  | .stx w dst _ off =>
    match locateAll P.cfg t.mem w.bytes (t.getReg dst + sextInt64 off.toInt) with
    | some (.flat .stack, _) | some (.flat .heap, _) => true
    | _ => false
  | .stImm w dst off _ =>
    match locateAll P.cfg t.mem w.bytes (t.getReg dst + sextInt64 off.toInt) with
    | some (.flat .stack, _) | some (.flat .heap, _) => true
    | _ => false
  | _ => true

/-- A clean step keeps the marks clean. -/
theorem cstepOp_clean (M : SysModel) (P : PackedIrProg) (op : IrOpView) (t : VmState) (T : Marks)
    (t' : VmState) (T' : Marks) (hc : T.Clean) (hcs : cleanStep P op t T = true)
    (h : cstepOp M P op t T = some (t', T')) : T'.Clean := by
  cases op with
  | alu64Imm aop dst imm | alu32Imm aop dst imm =>
    simp only [cstepOp] at h
    split at h
    · split at h
      · rw [hc.mayStop] at h; cases h
      · injection h with h; injection h with h1 h2; subst h1; subst h2
        simp only [hc.reg, Bool.and_false, Bool.or_false]
        exact hc.setReg dst
    · cases h
  | alu64Reg aop dst src | alu32Reg aop dst src =>
    simp only [cstepOp] at h
    split at h
    · split at h
      · rw [hc.mayStop] at h; cases h
      · injection h with h; injection h with h1 h2; subst h1; subst h2
        simp only [hc.reg, Bool.and_false, Bool.or_false]
        exact hc.setReg dst
    · cases h
  | endian k dst =>
    simp only [cstepOp] at h
    split at h
    · injection h with h; injection h with h1 h2; subst h1; subst h2
      simp only [hc.reg]
      exact hc.setReg dst
    · cases h
  | lddw dst imm64 =>
    simp only [cstepOp] at h
    split at h
    · injection h with h; injection h with h1 h2; subst h1; subst h2
      exact hc.setReg dst
    · cases h
  | ldx w dst src off =>
    simp only [cstepOp] at h
    split at h
    · split at h
      · cases h
      · rename_i rid o hl
        injection h with h; injection h with h1 h2; subst h1; subst h2
        simp only [cleanStep, plainOp, hl, Bool.true_and, Bool.not_eq_true'] at hcs
        rw [hcs]
        exact hc.setReg dst
    · rw [hc.mayStop] at h; simp only [Bool.false_eq_true, and_false, ↓reduceIte] at h; cases h
  | stx w dst src off =>
    simp only [cstepOp] at h
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · injection h with h; injection h with h1 h2; subst h1; subst h2
          simp only [hc.reg]
          exact hc.markLoc _ _ _
    · cases h
  | stImm w dst off imm =>
    simp only [cstepOp] at h
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · injection h with h; injection h with h1 h2; subst h1; subst h2
          exact hc.markLoc _ _ _
    · cases h
  | ja off =>
    simp only [cstepOp] at h
    injection h with h; injection h with h1 h2; subst h1; subst h2
    exact hc
  | jcc64Imm c dst off imm | jcc64Reg c dst src off | jcc32Imm c dst off imm
  | jcc32Reg c dst src off =>
    simp only [cstepOp] at h
    split at h
    · injection h with h; injection h with h1 h2; subst h1; subst h2
      exact hc
    · cases h
  | callImm tgt =>
    simp only [cstepOp] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · injection h with h; injection h with h1 h2; subst h1; subst h2
          exact hc.call
        · cases h
  | exit =>
    simp only [cstepOp] at h
    split at h
    · injection h with h; injection h with h1 h2; subst h1; subst h2
      exact hc.ret
    · cases h
  | _ => simp only [cleanStep, plainOp, Bool.false_and, Bool.false_eq_true] at hcs

theorem frame_setReg (st : PackedIrState) (dst : Reg) (v : UInt64) (pc : Nat) :
    (st.setReg dst v pc).vm.cu = st.vm.cu ∧ (st.setReg dst v pc).vm.faultVaddr = st.vm.faultVaddr ∧
    (st.setReg dst v pc).vm.faultLen = st.vm.faultLen ∧
    (st.setReg dst v pc).vm.faultKind = st.vm.faultKind ∧
    (st.setReg dst v pc).vm.returnData = st.vm.returnData ∧
    (st.setReg dst v pc).vm.returnProgramId = st.vm.returnProgramId ∧
    (st.win0 = none → st.win1 = none →
      (st.setReg dst v pc).win0 = none ∧ (st.setReg dst v pc).win1 = none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h0 h1 => by
    simp only [PackedIrState.setReg, PackedIrState.invalidateWin, h0, h1, and_self]⟩

/-- What a plain step leaves alone: one compute unit is debited, the fault and return-data
    fields are untouched, and absent window capabilities stay absent. -/
theorem plainOp_frame (P : PackedIrProg) (sys : SyscallHandler) (op : IrOpView)
    (s s' : PackedIrState) (hp : plainOp op = true)
    (h : stepOpView P sys op s false = .cont s') :
    s'.vm.cu = s.vm.cu - 1 ∧ s'.vm.faultVaddr = s.vm.faultVaddr ∧
    s'.vm.faultLen = s.vm.faultLen ∧ s'.vm.faultKind = s.vm.faultKind ∧
    s'.vm.returnData = s.vm.returnData ∧ s'.vm.returnProgramId = s.vm.returnProgramId ∧
    (s.win0 = none → s.win1 = none → s'.win0 = none ∧ s'.win1 = none) := by
  cases op with
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ | ldx _ _ _ _ =>
    simp only [stepOpView] at h
    split at h
    · cases h
    · injection h with h; subst h
      exact frame_setReg _ _ _ _
  | endian _ _ | lddw _ _ =>
    simp only [stepOpView] at h
    injection h with h; subst h
    exact frame_setReg _ _ _ _
  | stx _ _ _ _ | stImm _ _ _ _ =>
    simp only [stepOpView] at h
    split at h
    · cases h
    · injection h with h; subst h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h0 h1 => ⟨h0, h1⟩⟩
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView] at h
    injection h with h; subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | callImm _ =>
    simp only [stepOpView] at h
    split at h
    · cases h
    · split at h
      · cases h
      · injection h with h; subst h
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | exit =>
    simp only [stepOpView] at h
    split at h
    · injection h with h; subst h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ⟨rfl, rfl⟩⟩ <;>
        simp only [PackedIrState.clearWins, VmState.setReg]
    · cases h
  | _ => simp only [plainOp, Bool.false_eq_true] at hp

theorem storeAt_frame (m m' : GuestMem) (rid : MemRegionId) (o : Nat) (w : MemWidth) (v : UInt64)
    (h : storeAt m rid o w v = some m') :
    m'.rodata = m.rodata ∧ m'.extRegions = m.extRegions ∧ (rid ≠ .input → m'.input = m.input) := by
  cases rid <;> simp only [storeAt] at h
  · split at h
    · injection h with h; subst h; exact ⟨rfl, rfl, fun _ => rfl⟩
    · cases h
  · split at h
    · injection h with h; subst h; exact ⟨rfl, rfl, fun hne => absurd rfl hne⟩
    · cases h
  · split at h
    · injection h with h; subst h; exact ⟨rfl, rfl, fun _ => rfl⟩
    · cases h
  · cases h

theorem storeAtAll_frame (m m' : GuestMem) (loc : SlotLoc) (o : Nat) (w : MemWidth) (v : UInt64)
    (h : storeAtAll m loc o w v = some m')
    (hloc : loc = .flat .stack ∨ loc = .flat .heap) :
    m'.input = m.input ∧ m'.rodata = m.rodata ∧ m'.extRegions = m.extRegions := by
  rcases hloc with rfl | rfl
  · obtain ⟨hro, hex, hin⟩ := storeAt_frame m m' .stack o w v h
    exact ⟨hin (by decide), hro, hex⟩
  · obtain ⟨hro, hex, hin⟩ := storeAt_frame m m' .heap o w v h
    exact ⟨hin (by decide), hro, hex⟩

/-- A clean step leaves the input region, `.rodata` and the external regions alone. -/
theorem cleanStep_mem (M : SysModel) (P : PackedIrProg) (sys : SyscallHandler) (op : IrOpView)
    (s : PackedIrState) (t : VmState) (T : Marks) (t' : VmState) (T' : Marks)
    (hrel : PrefixRel T s.vm t) (hcs : cleanStep P op t T = true)
    (h : cstepOp M P op t T = some (t', T')) (s' : PackedIrState)
    (hs : stepOpView P sys op s false = .cont s') :
    s'.vm.mem.input = s.vm.mem.input ∧ s'.vm.mem.rodata = s.vm.mem.rodata ∧
    s'.vm.mem.extRegions = s.vm.mem.extRegions := by
  cases op with
  | stx w dst src off =>
    simp only [cstepOp] at h
    split at h
    rotate_left
    · cases h
    rename_i hdst
    split at h
    · cases h
    rename_i loc o hl
    simp only [cleanStep, plainOp, hl, Bool.true_and] at hcs
    simp only [stepOpView] at hs
    split at hs
    · cases hs
    rename_i mem' hst
    injection hs with hs; subst hs
    have haddr : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt =
        t.getReg dst + sextInt64 off.toInt := by rw [hrel.getReg_eq dst hdst]
    rw [haddr, storeWithCfg_eq_locateAll P.cfg _ w _ _] at hst
    have hlA : locateAll P.cfg ({ s.vm with cu := s.vm.cu - 1 } : VmState).mem w.bytes
        (t.getReg dst + sextInt64 off.toInt) = some (loc, o) := by
      show locateAll P.cfg s.vm.mem _ _ = _
      rw [hrel.mem.locateAll_eq]; exact hl
    rw [hlA] at hst
    refine storeAtAll_frame _ _ loc o w _ hst ?_
    cases loc with
    | flat rid => cases rid <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hcs
    | ext _ => cases hcs
  | stImm w dst off imm =>
    simp only [cstepOp] at h
    split at h
    rotate_left
    · cases h
    rename_i hdst
    split at h
    · cases h
    rename_i loc o hl
    simp only [cleanStep, plainOp, hl, Bool.true_and] at hcs
    simp only [stepOpView] at hs
    split at hs
    · cases hs
    rename_i mem' hst
    injection hs with hs; subst hs
    have haddr : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt =
        t.getReg dst + sextInt64 off.toInt := by rw [hrel.getReg_eq dst hdst]
    rw [haddr, storeWithCfg_eq_locateAll P.cfg _ w _ _] at hst
    have hlA : locateAll P.cfg ({ s.vm with cu := s.vm.cu - 1 } : VmState).mem w.bytes
        (t.getReg dst + sextInt64 off.toInt) = some (loc, o) := by
      show locateAll P.cfg s.vm.mem _ _ = _
      rw [hrel.mem.locateAll_eq]; exact hl
    rw [hlA] at hst
    refine storeAtAll_frame _ _ loc o w _ hst ?_
    cases loc with
    | flat rid => cases rid <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hcs
    | ext _ => cases hcs
  | _ =>
    first
      | (simp only [cleanStep, plainOp, Bool.false_and, Bool.false_eq_true] at hcs; done)
      | (simp only [stepOpView] at hs
         (repeat' split at hs) <;>
          first
            | (injection hs with hs; subst hs; exact ⟨rfl, rfl, rfl⟩)
            | cases hs)

/-! ## 3. The clean run and the resumed state -/

/-- `n` clean template steps. -/
def cleanRun (M : SysModel) (P : PackedIrProg) : Nat → VmState → Marks → Option (VmState × Marks)
  | 0, t, T => some (t, T)
  | n + 1, t, T =>
    if t.pc < P.numSlots ∧ cleanStep P (P.getSlot t.pc) t T = true then
      match cstepOp M P (P.getSlot t.pc) t T with
      | none => none
      | some (t', T') => cleanRun M P n t' T'
    else none

/-- `c` with `n` single compute units debited. For `0 ≤ n ≤ c` this is `c - n`. -/
def subOnes : Nat → Int64 → Int64
  | 0, c => c
  | n + 1, c => subOnes n c - 1

/-- The state a call `st` is in after the `j` clean steps that lead the template to `tj`. -/
def resumeState (st tj : VmState) (j : Nat) : VmState :=
  { st with
    regs := tj.regs, pc := tj.pc, cu := subOnes j st.cu, frames := tj.frames,
    mem := { st.mem with stack := tj.mem.stack, heap := tj.mem.heap } }

theorem byteArray_ext_get! (a b : ByteArray) (hsz : a.size = b.size)
    (h : ∀ i, i < b.size → a.get! i = b.get! i) : a = b := by
  apply ByteArray.ext
  apply Array.ext
  · exact hsz
  · intro i h1 h2
    have := h i h2
    have ea : a.get! i = a.data[i] := getElem!_pos a.data i h1
    have eb : b.get! i = b.data[i] := getElem!_pos b.data i h2
    rw [ea, eb] at this
    exact this

theorem RegionRel.eq_of_clean {mk : ByteArray} {a t : MemRegion} (h : RegionRel mk a t)
    (hc : ∀ i, mk.get! i = 0) : a = t := by
  obtain ⟨va, da, wa⟩ := a
  obtain ⟨vt, dt, wt⟩ := t
  have h1 : va = vt := h.vaddr
  have h2 : wa = wt := h.writable
  have h3 : da = dt := byteArray_ext_get! da dt h.size (fun i hi => h.bytes i hi (hc i))
  subst h1; subst h2; subst h3; rfl

theorem RegsRel.eq_of_clean {T : Marks} {sr tr : Array UInt64} (h : RegsRel T sr tr)
    (hc : T.Clean) (hsz : tr.size ≤ 256) : sr = tr := by
  apply Array.ext
  · exact h.size
  · intro i h1 h2
    have hi : i < 256 := by omega
    have hr := h.vals i.toUInt8 (hc.reg _)
    have hn : i.toUInt8.toNat = i := by
      simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hi]
    rw [hn, getElem!_pos sr i h1, getElem!_pos tr i h2] at hr
    exact hr

/-- Invariant of the clean run: `s` is the call `st` after `i` clean steps. -/
structure ResumeInv (st : VmState) (i : Nat) (s : PackedIrState) (t : VmState) (T : Marks) :
    Prop where
  rel    : PrefixRel T s.vm t
  clean  : T.Clean
  warm   : s.coldMidBlock = false
  win0   : s.win0 = none
  win1   : s.win1 = none
  cu     : s.vm.cu = subOnes i st.cu
  input  : s.vm.mem.input = st.mem.input
  rodata : s.vm.mem.rodata = st.mem.rodata
  ext    : s.vm.mem.extRegions = st.mem.extRegions
  fv     : s.vm.faultVaddr = st.faultVaddr
  fl     : s.vm.faultLen = st.faultLen
  fk     : s.vm.faultKind = st.faultKind
  rd     : s.vm.returnData = st.returnData
  rp     : s.vm.returnProgramId = st.returnProgramId

/-- The invariant pins the state down completely. -/
theorem ResumeInv.state_eq {st : VmState} {i : Nat} {s : PackedIrState} {t : VmState} {T : Marks}
    (h : ResumeInv st i s t T) (hsz : t.regs.size ≤ 256) :
    s = { vm := resumeState st t i } := by
  obtain ⟨⟨regs, pc, cu, frames, ⟨ro, stk, hp, inp, ext⟩, fv, fl, fk, rd, rp⟩, w0, w1, cold⟩ := s
  have e1 : regs = t.regs := h.rel.regs.eq_of_clean h.clean hsz
  have e2 : pc = t.pc := h.rel.pc
  have e3 : frames = t.frames := h.rel.frames.eq_of_clean h.clean.fm
  have e4 : stk = t.mem.stack := h.rel.mem.stack.eq_of_clean h.clean.stack
  have e5 : hp = t.mem.heap := h.rel.mem.heap.eq_of_clean h.clean.heap
  have e6 : cu = subOnes i st.cu := h.cu
  have e7 : inp = st.mem.input := h.input
  have e8 : ro = st.mem.rodata := h.rodata
  have e9 : ext = st.mem.extRegions := h.ext
  have f1 : fv = st.faultVaddr := h.fv
  have f2 : fl = st.faultLen := h.fl
  have f3 : fk = st.faultKind := h.fk
  have f4 : rd = st.returnData := h.rd
  have f5 : rp = st.returnProgramId := h.rp
  have g0 : w0 = none := h.win0
  have g1 : w1 = none := h.win1
  have g2 : cold = false := h.warm
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9 f1 f2 f3 f4 f5 g0 g1 g2
  rfl

/-- One clean step of the actual run. -/
theorem cleanStep_run (M : SysModel) (P : PackedIrProg) (sys : SyscallHandler) (st : VmState)
    (i : Nat) (s : PackedIrState) (t : VmState) (T : Marks) (t' : VmState) (T' : Marks)
    (hinv : ResumeInv st i s t T) (hlt : t.pc < P.numSlots)
    (hcs : cleanStep P (P.getSlot t.pc) t T = true)
    (hstep : cstepOp M P (P.getSlot t.pc) t T = some (t', T'))
    (hcu : ¬ subOnes i st.cu ≤ 0) :
    ∃ s', stepPackedIr P sys s = .cont s' ∧ ResumeInv st (i + 1) s' t' T' := by
  have hpc : s.vm.pc = t.pc := hinv.rel.pc
  have hcu' : ¬ s.vm.cu ≤ 0 := by rw [hinv.cu]; exact hcu
  have hge : ¬ s.vm.pc ≥ P.numSlots := by rw [hpc]; exact Nat.not_le.mpr hlt
  have hcoldb : (s.coldMidBlock && !P.isLeader s.vm.pc) = false := by rw [hinv.warm]; rfl
  have hB : stepPackedIr P sys s =
      stepOpView P sys (P.getSlot s.vm.pc) { s with coldMidBlock := false } false := by
    simp only [stepPackedIr, hcu', hge, hcoldb, ↓reduceIte, Bool.false_eq_true]
  have hplain : plainOp (P.getSlot t.pc) = true := by
    unfold cleanStep at hcs
    simp only [Bool.and_eq_true] at hcs
    exact hcs.1
  have hns : ∀ hash, P.getSlot t.pc ≠ .callSyscall hash := by
    intro hash he
    rw [he] at hplain
    cases hplain
  have hrel0 : PrefixRel T ({ s with coldMidBlock := false } : PackedIrState).vm t := hinv.rel
  obtain ⟨s', hs', hrel', hw'⟩ := cstepOp_plain M P sys (P.getSlot t.pc)
    { s with coldMidBlock := false } t T t' T' hrel0 hns (hinv.clean.mayStop _) hstep
  obtain ⟨f0, f1, f2, f3, f4, f5, fw⟩ := plainOp_frame P sys (P.getSlot t.pc)
    { s with coldMidBlock := false } s' hplain hs'
  obtain ⟨m1, m2, m3⟩ := cleanStep_mem M P sys (P.getSlot t.pc) { s with coldMidBlock := false }
    t T t' T' hrel0 hcs hstep s' hs'
  obtain ⟨w0, w1⟩ := fw hinv.win0 hinv.win1
  refine ⟨s', by rw [hB, hpc]; exact hs', ?_⟩
  exact
    { rel := hrel'
      clean := cstepOp_clean M P _ t T t' T' hinv.clean hcs hstep
      warm := hw'
      win0 := w0
      win1 := w1
      cu := by rw [f0]; show s.vm.cu - 1 = subOnes i st.cu - 1; rw [hinv.cu]
      input := m1.trans hinv.input
      rodata := m2.trans hinv.rodata
      ext := m3.trans hinv.ext
      fv := f1.trans hinv.fv
      fl := f2.trans hinv.fl
      fk := f3.trans hinv.fk
      rd := f4.trans hinv.rd
      rp := f5.trans hinv.rp }

/-- The clean run, step for step, in the actual semantics. -/
theorem cleanRun_run (M : SysModel) (P : PackedIrProg) (sys : SyscallHandler) (st : VmState) :
    ∀ (n i : Nat) (s : PackedIrState) (t : VmState) (T : Marks) (tj : VmState) (Tj : Marks),
      cleanRun M P n t T = some (tj, Tj) → ResumeInv st i s t T →
      (∀ k, k < n → ¬ subOnes (i + k) st.cu ≤ 0) →
      ∃ sj, ResumeInv st (i + n) sj tj Tj ∧
        ∀ m, packedSemantics.runState P sys (n + m) s = packedSemantics.runState P sys m sj
  | 0, i, s, t, T, tj, Tj, hrun, hinv, _ => by
    simp only [cleanRun] at hrun
    injection hrun with hrun; injection hrun with h1 h2; subst h1; subst h2
    exact ⟨s, hinv, fun m => by rw [Nat.zero_add]⟩
  | n + 1, i, s, t, T, tj, Tj, hrun, hinv, hcu => by
    simp only [cleanRun] at hrun
    split at hrun
    rotate_left
    · cases hrun
    rename_i hg
    split at hrun
    · cases hrun
    rename_i t' T' hstep
    obtain ⟨s', hs', hinv'⟩ := cleanStep_run M P sys st i s t T t' T' hinv hg.1 hg.2 hstep
      (by have := hcu 0 (by omega); simpa using this)
    obtain ⟨sj, hj, hrunj⟩ := cleanRun_run M P sys st n (i + 1) s' t' T' tj Tj hrun hinv'
      (fun k hk => by
        have := hcu (k + 1) (by omega)
        have e : i + (k + 1) = i + 1 + k := by omega
        rw [e] at this; exact this)
    refine ⟨sj, by have e : i + (n + 1) = i + 1 + n := by omega
                   rw [e]; exact hj, fun m => ?_⟩
    have e : n + 1 + m = (n + m) + 1 := by omega
    rw [e, runState_succ_cont P sys (n + m) s s' hs']
    exact hrunj m

/-- **Snapshot resume.** After `j` clean template steps ending in `tj`, a matching call `st`
    whose budget covers those steps runs, at every fuel `j + n`, exactly as the original
    program started in `resumeState st tj j` runs at fuel `n`. The resumed state matches the
    environment `(tj, Tj)`, so a residual specialized for that environment applies to it. -/
theorem snapshotResume_sound (M : SysModel) (P : PackedIrProg) (sys : SyscallHandler)
    (T0 : Marks) (hclean : T0.Clean) (j : Nat) (t0 tj : VmState) (Tj : Marks)
    (hrun : cleanRun M P j t0 T0 = some (tj, Tj)) (hsz : tj.regs.size ≤ 256)
    (st : VmState) (hm : PrefixRel T0 st t0)
    (hcu : ∀ k, k < j → ¬ subOnes k st.cu ≤ 0) :
    PrefixRel Tj (resumeState st tj j) tj ∧
    ∀ n, packedSemantics.runFuel P sys (j + n) st =
      packedSemantics.runState P sys n { vm := resumeState st tj j } := by
  have hinv0 : ResumeInv st 0 { vm := st } t0 T0 :=
    { rel := hm, clean := hclean, warm := rfl, win0 := rfl, win1 := rfl, cu := rfl,
      input := rfl, rodata := rfl, ext := rfl, fv := rfl, fl := rfl, fk := rfl, rd := rfl,
      rp := rfl }
  obtain ⟨sj, hj, hrunj⟩ := cleanRun_run M P sys st j 0 { vm := st } t0 T0 tj Tj hrun hinv0
    (fun k hk => by rw [Nat.zero_add]; exact hcu k hk)
  rw [Nat.zero_add] at hj
  have heq := hj.state_eq hsz
  subst heq
  exact ⟨hj.rel, fun n => hrunj n⟩

#trjitt_verify_axioms cstepOp_clean
#trjitt_verify_axioms snapshotResume_sound

end Trjitt.Ir.SlotSpec
