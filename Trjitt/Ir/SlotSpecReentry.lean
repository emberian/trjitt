-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.SlotSpecSkip

/-!
# Starting behind the common prefix (`Trjitt.Ir.SlotSpec`)

`skipRun` follows the template from its start as far as every matching call goes the same way: through calls and returns, indirect calls, stores to the input
and the system calls of `sysSkip`, up to the first operation that depends on a per-call value. `skipRun_run`: a matching call that can pay for it gets there, and
the state it is in is the template's but for bytes copied from its own input.

A host cannot simply put a call into that state, which may lie inside nested calls. So the residual program begins with a few instructions of its own, that
load the copied bytes and make the calls anew. They are checked with `skipRun` as well: if both runs end in states that `agree`, then the call is in one and the
same state after either (`agree_sound`).
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Backend
open Trjitt.Decompile.FissionCert (byteOf word_ext)
set_option linter.deprecated false

/-! ## 1. The run -/

/-- The template, its marks, the sources of its bytes and the compute units it has taken. -/
structure Trail where
  t : VmState
  T : Marks
  S : Prov
  k : Nat := 0
  deriving Inhabited

def skipStep (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (P : PackedIrProg) (a : Trail) : Option Trail :=
  match a with
  | ⟨t, T, S, k⟩ =>
    if t.pc < P.numSlots then
      match P.getSlot t.pc with
      | .callSyscall h =>
        if allow h then
          match sysSkip c h { t with pc := t.pc + 1 } T S with
          | none => none
          | some (n, S') => (M h { t with pc := t.pc + 1 } T).map fun p => ⟨p.1, p.2, S', k + 1 + n.toNat⟩
        else none
      | op =>
        if mayStop T op then none
        else
          let S' := provStep P op t T S
          (cstepOp M P op t T).map fun p => ⟨p.1, p.2, S', k + 1⟩
    else none

def skipRun (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (P : PackedIrProg) : Nat → Trail → Option Trail
  | 0, a => some a
  | n + 1, a => (skipStep c allow M P a).bind (skipRun c allow M P n)

/-- What a host asserts of the system calls it lets a call skip: they do what the reference handler does, for its price. -/
def Exact (c : SyscallCfg) (allow : UInt32 → Bool) (sys : SyscallHandler) : Prop :=
  ∀ h s s', allow h = true → slotHandler c h s = .cont s' → sys h s = .cont s'

/-- The call `st` is in state `s` when the template has got to `a`. The sources of `a` name bytes of `I`. -/
structure On (I : ByteArray) (st : VmState) (s : PackedIrState) (a : Trail) : Prop where
  rel  : PrefixRel a.T s.vm a.t
  copy : Copy a.S I s.vm
  warm : s.coldMidBlock = false
  win0 : s.win0 = none
  win1 : s.win1 = none
  cu   : s.vm.cu.toInt = st.cu.toInt - a.k
  fv   : s.vm.faultVaddr = st.faultVaddr
  fl   : s.vm.faultLen = st.faultLen
  fk   : s.vm.faultKind = st.faultKind
  rd   : s.vm.returnData = st.returnData
  rp   : s.vm.returnProgramId = st.returnProgramId
  ro   : s.vm.mem.rodata = st.mem.rodata
  ext  : extMeta s.vm.mem = extMeta st.mem

theorem sub_one_toInt {c : Int64} (h : 0 < c.toInt) : (c - 1).toInt = c.toInt - 1 := by
  have h1 : (1 : Int64).toInt = 1 := rfl
  have := Int64.toInt_lt c
  rw [Int64.toInt_sub, h1, Int.bmod_eq_of_le (by omega) (by omega)]

theorem store_rest_all {cfg : AgaveConfig} {m m' : GuestMem} {w : MemWidth} {a v : UInt64}
    (h : m.storeWithCfg cfg w a v = some m') :
    m'.rodata = m.rodata ∧ extMeta m' = extMeta m := by
  rw [storeWithCfg_eq_locateAll] at h
  obtain ⟨⟨loc, o⟩, hl, hs⟩ := Option.bind_eq_some_iff.mp h
  cases loc with
  | flat rid =>
    obtain ⟨h1, h2, -⟩ := storeAt_frame _ _ _ _ _ _ hs
    exact ⟨h1, by unfold extMeta; rw [h2]⟩
  | ext idx =>
    obtain ⟨_, hlB⟩ := locateAll_bound cfg m w.bytes a (.ext idx) o hl
    have hidx : idx < m.extRegions.size := hlB idx rfl
    simp only [storeAtAll] at hs
    split at hs
    rotate_left
    · cases hs
    cases hs
    exact ⟨rfl, extMeta_set! m idx _ hidx (writeBytesLE_size' _ _ _ _)⟩

/-- What an operation the template follows leaves alone. -/
theorem plain_rest {M : SysModel} {P : PackedIrProg} {sys : SyscallHandler} {op : IrOpView} {s s' : PackedIrState} {t : VmState} {T : Marks} {r : VmState × Marks}
    (hns : ∀ h, op ≠ .callSyscall h) (h : cstepOp M P op t T = some r) (h0 : s.win0 = none) (h1 : s.win1 = none)
    (hs : stepOpView P sys op s false = .cont s') :
    s'.vm.cu = s.vm.cu - 1 ∧ s'.win0 = none ∧ s'.win1 = none ∧ s'.vm.faultVaddr = s.vm.faultVaddr ∧ s'.vm.faultLen = s.vm.faultLen ∧ s'.vm.faultKind = s.vm.faultKind ∧
      s'.vm.returnData = s.vm.returnData ∧ s'.vm.returnProgramId = s.vm.returnProgramId ∧ s'.vm.mem.rodata = s.vm.mem.rodata ∧ extMeta s'.vm.mem = extMeta s.vm.mem := by
  have put : ∀ (st : PackedIrState) (d : Reg) (v : UInt64) (n : Nat), st.vm = { s.vm with cu := s.vm.cu - 1 } → st.win0 = none → st.win1 = none →
      (st.setReg d v n).vm.cu = s.vm.cu - 1 ∧ (st.setReg d v n).win0 = none ∧ (st.setReg d v n).win1 = none ∧ (st.setReg d v n).vm.faultVaddr = s.vm.faultVaddr ∧
      (st.setReg d v n).vm.faultLen = s.vm.faultLen ∧ (st.setReg d v n).vm.faultKind = s.vm.faultKind ∧ (st.setReg d v n).vm.returnData = s.vm.returnData ∧
      (st.setReg d v n).vm.returnProgramId = s.vm.returnProgramId ∧ (st.setReg d v n).vm.mem.rodata = s.vm.mem.rodata ∧ extMeta (st.setReg d v n).vm.mem = extMeta s.vm.mem := by
    intro st d v n e e0 e1
    simp only [PackedIrState.setReg, PackedIrState.invalidateWin, VmState.setReg, e, e0, e1, and_self]
  cases op with
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ | ldx _ _ _ _ =>
    simp only [stepOpView] at hs
    split at hs
    · cases hs
    · cases hs; exact put _ _ _ _ rfl h0 h1
  | endian _ _ | lddw _ _ => simp only [stepOpView] at hs; cases hs; exact put _ _ _ _ rfl h0 h1
  | stx _ _ _ _ | stImm _ _ _ _ =>
    simp only [stepOpView] at hs
    split at hs
    · cases hs
    · rename_i m' hm; cases hs
      obtain ⟨e1, e2⟩ := store_rest_all hm
      exact ⟨rfl, h0, h1, rfl, rfl, rfl, rfl, rfl, e1, e2⟩
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView] at hs; cases hs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | callImm _ =>
    simp only [stepOpView] at hs
    split at hs
    · cases hs
    split at hs
    · cases hs
    cases hs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | callReg _ =>
    simp only [stepOpView] at hs
    split at hs
    · cases hs
    split at hs
    · cases hs
    split at hs
    · cases hs
    cases hs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | exit =>
    simp only [stepOpView] at hs
    split at hs
    · cases hs
      refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [PackedIrState.clearWins, VmState.setReg]
    · cases hs
  | callSyscall _ => exact absurd rfl (hns _)
  | _ => simp only [cstepOp] at h; cases h

section
variable {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {P : PackedIrProg} {sys : SyscallHandler} {st : VmState} {I : ByteArray}

/-- **One step** of a call that can pay for it. -/
theorem skipStep_run (hM : M.Sound sys) (hX : Exact c allow sys) {s : PackedIrState} {a b : Trail} (h : On I st s a) (hk : skipStep c allow M P a = some b)
    (hb : (b.k : Int) ≤ st.cu.toInt) : ∃ s', stepPackedIr P sys s = .cont s' ∧ On I st s' b := by
  obtain ⟨t, T, S, k⟩ := a
  unfold skipStep at hk
  dsimp only at hk
  split at hk
  rotate_left
  · cases hk
  rename_i hlt
  have hpc : s.vm.pc = t.pc := h.rel.pc
  have hcu := h.cu
  have hB : 0 < s.vm.cu.toInt → stepPackedIr P sys s = stepOpView P sys (P.getSlot t.pc) { s with coldMidBlock := false } false := fun hp => by
    have h1 : ¬ s.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ s.vm.cu.toInt ≤ 0; omega
    have h2 : ¬ s.vm.pc ≥ P.numSlots := by rw [hpc]; exact Nat.not_le.mpr hlt
    have h3 : (s.coldMidBlock && !P.isLeader s.vm.pc) = false := by rw [h.warm]; rfl
    simp only [stepPackedIr, h1, h2, h3, ↓reduceIte, Bool.false_eq_true]
    rw [hpc]
  split at hk
  · -- a system call
    rename_i hash hop
    split at hk
    rotate_left
    · cases hk
    rename_i hal
    split at hk
    · cases hk
    rename_i n S' hs
    rw [Option.map_eq_some_iff] at hk
    obtain ⟨⟨t', T'⟩, hm, rfl⟩ := hk
    dsimp only at hb hcu
    have hp : 0 < s.vm.cu.toInt := by omega
    have hrel1 : PrefixRel T { s.vm with cu := s.vm.cu - 1, pc := s.vm.pc + 1 } { t with pc := t.pc + 1 } := PrefixRel.jump (T := T) (t := t) h.rel (s.vm.cu - 1) _ _ (congrArg (· + 1) hpc)
    have hc1 : Copy S I { s.vm with cu := s.vm.cu - 1, pc := s.vm.pc + 1 } := h.copy.congr rfl rfl rfl
    have h1 := sub_one_toInt hp
    obtain ⟨v, hv, hcv, hcu', q⟩ := sysSkip_sound hrel1 hc1 hs (by show _ ≤ (s.vm.cu - 1).toInt; omega)
    have hv := hX _ _ _ hal hv
    refine ⟨PackedIrState.clearWins v false, ?_, ?_⟩
    · rw [hB hp, hop]
      simp only [stepOpView]
      have : sys hash { s.vm with cu := s.vm.cu - 1, pc := s.vm.pc + IrOpView.slotSpan (.callSyscall hash) } = .cont v := hv
      rw [this]; rfl
    · have hcu' : v.cu.toInt = (s.vm.cu - 1).toInt - n.toNat := hcu'
      exact ⟨hM.step hash _ _ T t' T' hrel1 hm v hv, hcv, rfl, rfl, rfl, by show v.cu.toInt = _; rw [hcu', h1, hcu]; dsimp only; omega,
        q.fv.trans h.fv, q.fl.trans h.fl, q.fk.trans h.fk, q.rd.trans h.rd, q.rp.trans h.rp, q.ro.trans h.ro, q.ext.trans h.ext⟩
  · rename_i hns
    split at hk
    · cases hk
    rename_i hms_raw
    have hms : mayStop T (P.getSlot t.pc) = false := by
      cases hm0 : mayStop T (P.getSlot t.pc)
      · rfl
      · simp [hm0] at hms_raw
    rw [Option.map_eq_some_iff] at hk
    obtain ⟨⟨t', T'⟩, hm, rfl⟩ := hk
    dsimp only at hb hcu
    have hp : 0 < s.vm.cu.toInt := by omega
    obtain ⟨s', hs', hrel', hw'⟩ := cstepOp_plain M P sys (P.getSlot t.pc) { s with coldMidBlock := false } t T t' T' h.rel hns hms hm
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := plain_rest (s := { s with coldMidBlock := false }) hns hm h.win0 h.win1 hs'
    exact ⟨s', (hB hp).trans hs', hrel', h.copy.step (s := { s with coldMidBlock := false }) h.rel hns hm hms hs', hw', r2, r3,
      by rw [r1]; show (s.vm.cu - 1).toInt = _; rw [sub_one_toInt hp, hcu]; dsimp only; omega,
      r4.trans h.fv, r5.trans h.fl, r6.trans h.fk, r7.trans h.rd, r8.trans h.rp, r9.trans h.ro, r10.trans h.ext⟩

theorem skipStep_k {a b : Trail} (hk : skipStep c allow M P a = some b) : a.k ≤ b.k := by
  obtain ⟨t, T, S, k⟩ := a
  unfold skipStep at hk
  dsimp only at hk
  split at hk
  rotate_left
  · cases hk
  split at hk
  · split at hk
    rotate_left
    · cases hk
    split at hk
    · cases hk
    rw [Option.map_eq_some_iff] at hk
    obtain ⟨_, _, rfl⟩ := hk
    dsimp only; omega
  · split at hk
    · cases hk
    rw [Option.map_eq_some_iff] at hk
    obtain ⟨_, _, rfl⟩ := hk
    dsimp only; omega

theorem skipRun_k : ∀ (n : Nat) (a b : Trail), skipRun c allow M P n a = some b → a.k ≤ b.k
  | 0, a, b, h => by cases h; exact Nat.le_refl _
  | n + 1, a, b, h => by
    obtain ⟨a', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact Nat.le_trans (skipStep_k h1) (skipRun_k n a' b h2)

/-- **The way every matching call goes.** -/
theorem skipRun_run (hM : M.Sound sys) (hX : Exact c allow sys) : ∀ (n : Nat) (a b : Trail) (s : PackedIrState), skipRun c allow M P n a = some b → On I st s a → (b.k : Int) ≤ st.cu.toInt →
    ∃ s', On I st s' b ∧ ∀ m, packedSemantics.runState P sys (n + m) s = packedSemantics.runState P sys m s'
  | 0, a, b, s, h, hs, _ => by cases h; exact ⟨s, hs, fun m => by rw [Nat.zero_add]⟩
  | n + 1, a, b, s, h, hs, hb => by
    obtain ⟨a', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s1, e1, hs1⟩ := skipStep_run hM hX hs h1 (by have := skipRun_k n a' b h2; omega)
    obtain ⟨s2, hs2, e2⟩ := skipRun_run hM hX n a' b s1 h2 hs1 hb
    exact ⟨s2, hs2, fun m => by rw [show n + 1 + m = (n + m) + 1 by omega, runState_succ_cont P sys (n + m) s s1 e1]; exact e2 m⟩

end

/-! ## 2. Two ways to one state -/

/-- The source of a byte: its value where the template knows it. -/
def srcAt (marked : Bool) (x : Nat) (b : UInt8) : Nat := if marked then x else b.toNat + 1

/-- Both have a source, and it is the same. -/
def same (x y : Nat) : Bool := x != 0 && x == y

theorem same_sound {I : ByteArray} {x y : Nat} {a b : UInt8} (h : same x y = true) (ha : SrcOk I x a) (hb : SrcOk I y b) : a = b := by
  simp only [same, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨h1, rfl⟩ := h
  exact ha.eq h1 hb

theorem srcAt_ok {I : ByteArray} {m : Bool} {x : Nat} {a b : UInt8} (h1 : m = false → a = b) (h2 : SrcOk I x a) : SrcOk I (srcAt m x b) a := by
  unfold srcAt
  cases m with
  | true => exact h2
  | false => rw [h1 rfl]; exact SrcOk.known

def sameWord (m1 : Bool) (a1 : Srcs) (v1 : UInt64) (m2 : Bool) (a2 : Srcs) (v2 : UInt64) : Bool :=
  allBelow (fun i => same (srcAt m1 (a1.getD i 0) (byteOf v1 i)) (srcAt m2 (a2.getD i 0) (byteOf v2 i))) 8

theorem sameWord_sound {I : ByteArray} {m1 m2 : Bool} {a1 a2 : Srcs} {v1 v2 x1 x2 : UInt64} (h : sameWord m1 a1 v1 m2 a2 v2 = true) (e1 : m1 = false → x1 = v1) (e2 : m2 = false → x2 = v2)
    (h1 : RegOk I a1 x1) (h2 : RegOk I a2 x2) : x1 = x2 :=
  word_ext fun i hi => same_sound (allBelow_spec _ _ h i hi) (srcAt_ok (fun e => by rw [e1 e]) (h1 i hi)) (srcAt_ok (fun e => by rw [e2 e]) (h2 i hi))

def sameBytes (m1 : ByteArray) (a1 : Array Nat) (r1 : MemRegion) (m2 : ByteArray) (a2 : Array Nat) (r2 : MemRegion) : Bool :=
  decide (r1.vaddr = r2.vaddr) && decide (r1.writable = r2.writable) && decide (r1.data.size = r2.data.size) &&
    allBelow (fun i => same (srcAt (m1.get! i != 0) (a1.getD i 0) (r1.data.get! i)) (srcAt (m2.get! i != 0) (a2.getD i 0) (r2.data.get! i))) r1.data.size

theorem sameBytes_sound {I : ByteArray} {m1 m2 : ByteArray} {a1 a2 : Array Nat} {r1 r2 x1 x2 : MemRegion} (h : sameBytes m1 a1 r1 m2 a2 r2 = true)
    (e1 : RegionRel m1 x1 r1) (e2 : RegionRel m2 x2 r2) (h1 : MemOk I a1 x1.data) (h2 : MemOk I a2 x2.data) : x1 = x2 := by
  simp only [sameBytes, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := h
  have hs1 := e1.size
  have hs2 := e2.size
  have hd : x1.data = x2.data := byteArray_ext_get! _ _ (by omega) fun i hi =>
    same_sound (allBelow_spec _ _ g4 i (by omega)) (srcAt_ok (fun e => e1.bytes i (by omega) (by simpa using e)) (h1 i (by omega)))
      (srcAt_ok (fun e => e2.bytes i (by omega) (by simpa using e)) (h2 i (by omega)))
  have hv : x1.vaddr = x2.vaddr := by rw [e1.vaddr, e2.vaddr, g1]
  have hw : x1.writable = x2.writable := by rw [e1.writable, e2.writable, g2]
  cases x1; cases x2; simp only at hd hv hw; subst hd hv hw; rfl

def sameFrame (a b : Trail) (k : Nat) : Bool :=
  let f := a.t.frames[k]!; let g := b.t.frames[k]!
  let m := a.T.fm[k]!; let n := b.T.fm[k]!
  let x := a.S.fr[k]!; let y := b.S.fr[k]!
  decide (f.returnPc = g.returnPc) && decide (f.savedR10 = g.savedR10) && sameWord m.m6 x.1 f.savedR6 n.m6 y.1 g.savedR6 && sameWord m.m7 x.2.1 f.savedR7 n.m7 y.2.1 g.savedR7 &&
    sameWord m.m8 x.2.2.1 f.savedR8 n.m8 y.2.2.1 g.savedR8 && sameWord m.m9 x.2.2.2 f.savedR9 n.m9 y.2.2.2 g.savedR9

/-- The two trails leave every call in one state (including direct-mapped `extRegions`). -/
def agree (a b : Trail) : Bool :=
  decide (a.t.pc = b.t.pc) && decide (a.t.regs.size = 11) && decide (b.t.regs.size = 11) &&
  allBelow (fun r => sameWord (a.T.regs.get! r != 0) (a.S.regs.getD r #[]) a.t.regs[r]! (b.T.regs.get! r != 0) (b.S.regs.getD r #[]) b.t.regs[r]!) 11 &&
  decide (a.t.frames.size = b.t.frames.size) && allBelow (sameFrame a b) a.t.frames.size &&
  sameBytes a.T.stack a.S.stack a.t.mem.stack b.T.stack b.S.stack b.t.mem.stack &&
  sameBytes a.T.heap a.S.heap a.t.mem.heap b.T.heap b.S.heap b.t.mem.heap &&
  sameBytes a.T.input a.S.input a.t.mem.input b.T.input b.S.input b.t.mem.input &&
  decide (a.t.mem.extRegions.size = b.t.mem.extRegions.size) &&
  allBelow (fun idx =>
    sameBytes (a.T.ext[idx]!) (a.S.ext.getD idx #[]) (a.t.mem.extRegions[idx]!)
              (b.T.ext[idx]!) (b.S.ext.getD idx #[]) (b.t.mem.extRegions[idx]!))
    a.t.mem.extRegions.size

theorem agree_sound {I : ByteArray} {st su : VmState} {s u : PackedIrState} {a b : Trail} (h : agree a b = true) (hs : On I st s a) (hu : On I su u b) (hro : su.mem.rodata = st.mem.rodata) (hcu : st.cu.toInt - a.k = su.cu.toInt - b.k) (hfv : su.faultVaddr = st.faultVaddr) (hfl : su.faultLen = st.faultLen)
    (hfk : su.faultKind = st.faultKind) (hrd : su.returnData = st.returnData) (hrp : su.returnProgramId = st.returnProgramId) : u = s := by
  simp only [agree, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g2'⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩ := h
  have hcu2 := hu.copy
  have regs : s.vm.regs = u.vm.regs := by
    have z1 := hs.rel.regs.size
    have z2 := hu.rel.regs.size
    apply Array.ext (by omega)
    intro i h1 h2
    have hi : i < 11 := by omega
    have e : i.toUInt8.toNat = i := by simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show i < 256 by omega)]
    have := sameWord_sound (allBelow_spec _ _ g3 i hi)
      (fun m => by have := hs.rel.regs.vals i.toUInt8 (by unfold Marks.reg; rw [e]; exact m); rwa [e] at this)
      (fun m => by have := hu.rel.regs.vals i.toUInt8 (by unfold Marks.reg; rw [e]; exact m); rwa [e] at this) (hs.copy.regs i hi) (hcu2.regs i hi)
    rwa [getElem!_pos s.vm.regs i h1, getElem!_pos u.vm.regs i h2] at this
  have frames : s.vm.frames = u.vm.frames := by
    have z1 := hs.rel.frames.size
    have z2 := hu.rel.frames.size
    apply Array.ext (by omega)
    intro i h1 h2
    have hf := allBelow_spec _ _ g5 i (by omega)
    simp only [sameFrame, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩ := hf
    have r1 := hs.rel.frames.rel i (by omega)
    have r2 := hu.rel.frames.rel i (by omega)
    obtain ⟨c1, c2, c3, c4⟩ := hs.copy.fr i h1
    obtain ⟨d1, d2, d3, d4⟩ := hcu2.fr i h2
    have k1 := sameWord_sound f3 r1.r6 r2.r6 c1 d1
    have k2 := sameWord_sound f4 r1.r7 r2.r7 c2 d2
    have k3 := sameWord_sound f5 r1.r8 r2.r8 c3 d3
    have k4 := sameWord_sound f6 r1.r9 r2.r9 c4 d4
    have k5 : s.vm.frames[i]!.savedR10 = u.vm.frames[i]!.savedR10 := by rw [r1.r10, r2.r10, f2]
    have k6 : s.vm.frames[i]!.returnPc = u.vm.frames[i]!.returnPc := by rw [r1.ret, r2.ret, f1]
    rw [getElem!_pos s.vm.frames i h1, getElem!_pos u.vm.frames i h2] at k1 k2 k3 k4 k5 k6
    cases hx : s.vm.frames[i]; cases hy : u.vm.frames[i]
    rw [hx, hy] at k1 k2 k3 k4 k5 k6
    simp only at k1 k2 k3 k4 k5 k6
    subst k1 k2 k3 k4 k5 k6; rfl
  have m1 := sameBytes_sound g6 hs.rel.mem.stack hu.rel.mem.stack hs.copy.stack hcu2.stack
  have m2 := sameBytes_sound g7 hs.rel.mem.heap hu.rel.mem.heap hs.copy.heap hcu2.heap
  have m3 := sameBytes_sound g8 hs.rel.mem.input hu.rel.mem.input hs.copy.input hcu2.input
  have m4 : s.vm.mem.rodata = u.vm.mem.rodata := by rw [hs.ro, hu.ro, hro]
  have m5 : s.vm.mem.extRegions = u.vm.mem.extRegions := by
    have zs := hs.rel.mem.extSize
    have zu := hu.rel.mem.extSize
    apply Array.ext (by omega)
    intro idx h1 h2
    have hidxA : idx < a.t.mem.extRegions.size := by omega
    have hidxB : idx < b.t.mem.extRegions.size := by omega
    have hsb := allBelow_spec _ _ g10 idx hidxA
    have eq := sameBytes_sound hsb (hs.rel.mem.ext idx hidxA) (hu.rel.mem.ext idx hidxB)
      (hs.copy.ext idx h1) (hcu2.ext idx h2)
    rwa [getElem!_pos s.vm.mem.extRegions idx h1, getElem!_pos u.vm.mem.extRegions idx h2] at eq
  have n1 : s.vm.pc = u.vm.pc := by rw [hs.rel.pc, hu.rel.pc, g1]
  have n2 : s.vm.cu = u.vm.cu := Int64.toInt_inj.mp (by rw [hs.cu, hu.cu, hcu])
  have o1 := hs.fv.trans (hfv.symm.trans hu.fv.symm)
  have o2 := hs.fl.trans (hfl.symm.trans hu.fl.symm)
  have o3 := hs.fk.trans (hfk.symm.trans hu.fk.symm)
  have o4 := hs.rd.trans (hrd.symm.trans hu.rd.symm)
  have o5 := hs.rp.trans (hrp.symm.trans hu.rp.symm)
  have p1 := hs.win0.trans hu.win0.symm
  have p2 := hs.win1.trans hu.win1.symm
  have p3 := hs.warm.trans hu.warm.symm
  obtain ⟨⟨a1, a2, a3, a4, ⟨b1, b2, b3, b4, b5⟩, a6, a7, a8, a9, a10⟩, w1, w2, w3⟩ := s
  obtain ⟨⟨c1, c2, c3, c4, ⟨d1, d2, d3, d4, d5⟩, c6, c7, c8, c9, c10⟩, x1, x2, x3⟩ := u
  simp only at regs frames m1 m2 m3 m4 m5 n1 n2 o1 o2 o3 o4 o5 p1 p2 p3
  subst regs frames m1 m2 m3 m4 m5 n1 n2 o1 o2 o3 o4 o5 p1 p2 p3
  rfl

/-! ## 3. Where the two begin -/

/-- Before the first operation only the marked bytes of `input` and `extRegions` have sources, each its own. -/
def Prov.start (t : VmState) (T : Marks) : Prov where
  regs := Array.replicate 11 #[]
  stack := Array.replicate t.mem.stack.data.size 0
  heap := Array.replicate t.mem.heap.data.size 0
  input := (Array.range t.mem.input.data.size).map fun i => if T.input.get! i = 0 then 0 else 257 + i
  ext := (Array.range t.mem.extRegions.size).map fun idx =>
    let base := extSrcBase t.mem idx
    let sz := (t.mem.extRegions[idx]!).data.size
    let mk := T.ext[idx]!
    (Array.range sz).map fun i => if mk.get! i = 0 then 0 else 257 + base + i

theorem Copy.startAll {t s : VmState} {T : Marks} (hm : MemRel T s.mem t.mem) (hf : s.frames.size = 0) :
    Copy (.start t T) (srcBytes s.mem) s := by
  have z : ∀ n i : Nat, (Array.replicate n 0).getD i 0 = 0 := fun n i => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
  refine ⟨fun r _ i _ => ?_, fun i _ => ?_, fun i _ => ?_, fun i hi => ?_, hf.symm, fun k hk => by omega, fun idx hidx i hi => ?_⟩
  · have : (Prov.start t T).regs.getD r #[] = #[] := by
      show (Array.replicate 11 #[]).getD r #[] = _
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
    rw [this]; exact SrcOk.none
  · show SrcOk _ ((Array.replicate _ 0).getD i 0) _; rw [z]; exact SrcOk.none
  · show SrcOk _ ((Array.replicate _ 0).getD i 0) _; rw [z]; exact SrcOk.none
  · show SrcOk _ (((Array.range _).map _).getD i 0) _
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]
    split
    · show SrcOk _ (if _ then 0 else 257 + i) _
      split
      · exact SrcOk.none
      · exact .inr (.inr ⟨Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 257 i),
          by rw [Nat.add_sub_cancel_left, srcBytes_input_get! s.mem i hi]⟩)
    · exact SrcOk.none
  · have hidxT : idx < t.mem.extRegions.size := by rw [← hm.extSize]; exact hidx
    have hextD : (Prov.start t T).ext.getD idx #[] =
        ((Array.range (t.mem.extRegions[idx]!).data.size).map fun j =>
          if (T.ext[idx]!).get! j = 0 then 0 else 257 + extSrcBase t.mem idx + j) := by
      show ((Array.range t.mem.extRegions.size).map _).getD idx #[] = _
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos hidxT]
      rfl
    rw [hextD]
    have hiT : i < (t.mem.extRegions[idx]!).data.size := by rw [← (hm.ext idx hidxT).size]; exact hi
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos hiT]
    show SrcOk _ (if _ then 0 else 257 + extSrcBase t.mem idx + i) _
    split
    · exact SrcOk.none
    · rw [← hm.extSrcBase_eq idx, Nat.add_assoc]
      exact .inr (.inr ⟨Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 257 _),
        by rw [Nat.add_sub_cancel_left, srcBytes_ext_get! s.mem idx i hidx hi]⟩)

theorem Copy.start {t s : VmState} {T : Marks} (hf : s.frames.size = 0) (he : s.mem.extRegions = #[]) :
    Copy (.start t T) s.mem.input.data s := by
  have z : ∀ n i : Nat, (Array.replicate n 0).getD i 0 = 0 := fun n i => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
  refine ⟨fun r _ i _ => ?_, fun i _ => ?_, fun i _ => ?_, fun i _ => ?_, hf.symm, fun k hk => by omega, fun idx hidx => by rw [he] at hidx; exact absurd hidx (Nat.not_lt_zero _)⟩
  · have : (Prov.start t T).regs.getD r #[] = #[] := by
      show (Array.replicate 11 #[]).getD r #[] = _
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
    rw [this]; exact SrcOk.none
  · show SrcOk _ ((Array.replicate _ 0).getD i 0) _; rw [z]; exact SrcOk.none
  · show SrcOk _ ((Array.replicate _ 0).getD i 0) _; rw [z]; exact SrcOk.none
  · show SrcOk _ (((Array.range _).map _).getD i 0) _
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]
    split
    · show SrcOk _ (if _ then 0 else 257 + i) _
      split
      · exact SrcOk.none
      · exact .inr (.inr ⟨Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 257 i), by rw [Nat.add_sub_cancel_left]⟩)
    · exact SrcOk.none

/-- The marks at re-entry: only the call's own input and external accounts may differ. -/
def Marks.onlyInput (T : Marks) (t : VmState) : Marks where
  regs := ⟨Array.replicate 16 0⟩
  stack := ⟨Array.replicate t.mem.stack.data.size 0⟩
  heap := ⟨Array.replicate t.mem.heap.data.size 0⟩
  input := T.input
  ext := T.ext

/-- The state a host enters the residual in: the snapshot `t`, with the call's own input/accounts and budget `cu`. -/
def reentryState (st t : VmState) (cu : Int64) : VmState :=
  { st with regs := t.regs, pc := t.pc, cu := cu, frames := #[], mem := { st.mem with stack := t.mem.stack, heap := t.mem.heap } }

theorem get!_zeros (n i : Nat) : (⟨Array.replicate n 0⟩ : ByteArray).get! i = 0 := by
  show (Array.replicate n (0 : UInt8))[i]! = 0
  by_cases h : i < n
  · rw [getElem!_pos _ i (by simpa using h)]; simp
  · rw [getElem!_neg _ i (by simpa using h)]; rfl

/-- **Starting behind the prefix (across flat and direct-mapped `extRegions`).**
    `a` is where the template gets, in the units `a.k`, `b` where the snapshot `u` gets with the program `R`, and both agree.
    A matching call that can pay `a.k` units is in one state after the prefix and after `R` from the snapshot, if the host debits `a.k - b.k` units. -/
theorem reentry_run {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {P R : PackedIrProg} {sys : SyscallHandler} (hM : M.Sound sys) (hX : Exact c allow sys)
    {t u : VmState} {T : Marks} {n m : Nat} {a b : Trail} (ha : skipRun c allow M P n ⟨t, T, .start t T, 0⟩ = some a)
    (hb : skipRun c allow M R m ⟨u, T.onlyInput u, .start u T, 0⟩ = some b) (hab : agree a b = true) (hle : b.k ≤ a.k) (hf : t.frames.size = 0) (huf : u.frames = #[]) (hur : u.regs.size = 11)
    (hui : u.mem.input = t.mem.input) (hro : u.mem.rodata = t.mem.rodata) (hue : u.mem.extRegions = t.mem.extRegions) {st : VmState} (hm : PrefixRel T st t) (hcu : (a.k : Int) ≤ st.cu.toInt) {cu : Int64} (hd : cu.toInt = st.cu.toInt - (a.k - b.k : Nat)) :
    ∃ s : VmState, PrefixRel a.T s a.t ∧ (∀ f, packedSemantics.runFuel P sys (n + f) st = packedSemantics.runFuel P sys f s) ∧
      ∀ f, packedSemantics.runFuel R sys (m + f) (reentryState st u cu) = packedSemantics.runFuel R sys f s := by
  have h1 : On (srcBytes st.mem) st { vm := st } ⟨t, T, .start t T, 0⟩ :=
    ⟨hm, .startAll hm.mem (by rw [hm.frames.size]; exact hf), rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdd : (reentryState st u cu).cu.toInt = st.cu.toInt - (a.k - b.k : Nat) := hd
  obtain ⟨s1, o1, r1⟩ := skipRun_run hM hX n _ a _ ha h1 hcu
  have hrel : PrefixRel (T.onlyInput u) (reentryState st u cu) u := by
    refine ⟨rfl, ⟨by rw [huf]; rfl, by rw [huf]; rfl, fun i hi => by rw [huf] at hi; exact absurd hi (Nat.not_lt_zero _)⟩, ⟨rfl, by rw [hur]; decide, rfl, fun _ _ => rfl⟩,
      ⟨⟨rfl, rfl, rfl, Array.size_replicate, fun _ _ _ => rfl⟩, by rw [hui]; exact hm.mem.input,
       ⟨rfl, rfl, rfl, Array.size_replicate, fun _ _ _ => rfl⟩, hm.mem.rodata.trans hro.symm,
       by show st.mem.extRegions.size = u.mem.extRegions.size; rw [hue]; exact hm.mem.extSize,
       by show T.ext.size = u.mem.extRegions.size; rw [hue]; exact hm.mem.mkExt,
       fun idx hidx => by show RegionRel (T.ext[idx]!) (st.mem.extRegions[idx]!) (u.mem.extRegions[idx]!); rw [hue] at hidx ⊢; exact hm.mem.ext idx hidx⟩⟩
  have hsrcEq : srcBytes (reentryState st u cu).mem = srcBytes st.mem := srcBytes_congr rfl rfl
  have hstEq : Prov.start u (T.onlyInput u) = Prov.start u T := rfl
  have h2 : On (srcBytes st.mem) (reentryState st u cu) { vm := reentryState st u cu } ⟨u, T.onlyInput u, .start u T, 0⟩ :=
    ⟨hrel, hstEq ▸ hsrcEq ▸ Copy.startAll hrel.mem (s := reentryState st u cu) rfl, rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s2, o2, r2⟩ := skipRun_run hM hX m _ b _ hb h2 (by rw [hdd]; omega)
  have e := agree_sound hab o1 o2 rfl (by rw [hdd]; omega) rfl rfl rfl rfl rfl
  subst e
  have es : s2 = { vm := s2.vm } := by
    have a1 := o2.win0; have a2 := o2.win1; have a3 := o2.warm
    obtain ⟨v, w0, w1, w⟩ := s2
    simp only at a1 a2 a3; subst a1 a2 a3; rfl
  exact ⟨s2.vm, o1.rel, fun f => by rw [es] at r1; exact r1 f, fun f => by rw [es] at r2; exact r2 f⟩

#trjitt_verify_axioms skipRun_run
#trjitt_verify_axioms agree_sound
#trjitt_verify_axioms reentry_run

end Trjitt.Ir.SlotSpec
