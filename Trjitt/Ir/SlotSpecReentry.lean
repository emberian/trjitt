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

private theorem baReadU64LE_eq_readU64LE (b : ByteArray) (o : Nat) (h : o + 8 ≤ b.size) :
    FastByteSlab.baReadU64LE b o = readU64LE b o := by
  unfold FastByteSlab.baReadU64LE FastByteSlab.baReadU32LE readU64LE readU32LE
  simp only [h, show o + 4 ≤ b.size by omega, ↓reduceIte]

private theorem byteOf_baReadU64LE (b : ByteArray) (o k : Nat) (h : o + 8 ≤ b.size) (hk : k < 8) :
    byteOf (FastByteSlab.baReadU64LE b o) k = b.get! (o + k) := by
  rw [baReadU64LE_eq_readU64LE b o h]
  have hr := read_byte ⟨0, b, false⟩ .b8 o hk
  rw [bytes_toNat_b8, if_pos hk] at hr
  exact hr

private theorem byteOf_zero (k : Nat) : byteOf 0 k = 0 := by
  unfold byteOf
  simp

@[inline] private def sameByteAt (m1 : @& ByteArray) (a1 : @& Array Nat) (d1 : @& ByteArray)
    (m2 : @& ByteArray) (a2 : @& Array Nat) (d2 : @& ByteArray) (i : Nat) : Bool :=
  let b1 := m1.get! i != 0
  let b2 := m2.get! i != 0
  if !b1 && !b2 then
    d1.get! i == d2.get! i
  else
    let x := if b1 then a1.getD i 0 else (d1.get! i).toNat + 1
    let y := if b2 then a2.getD i 0 else (d2.get! i).toNat + 1
    x != 0 && x == y

private theorem sameByteAt_eq (m1 : ByteArray) (a1 : Array Nat) (d1 : ByteArray)
    (m2 : ByteArray) (a2 : Array Nat) (d2 : ByteArray) (i : Nat) :
    sameByteAt m1 a1 d1 m2 a2 d2 i =
      same (srcAt (m1.get! i != 0) (a1.getD i 0) (d1.get! i))
           (srcAt (m2.get! i != 0) (a2.getD i 0) (d2.get! i)) := by
  unfold sameByteAt same srcAt
  cases h1 : (m1.get! i != 0) <;> cases h2 : (m2.get! i != 0)
  · simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Bool.false_eq_true]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Nat.add_right_cancel_iff]
    exact ⟨fun h => ⟨Nat.succ_ne_zero _, by rw [h]⟩, fun h => UInt8.toNat.inj h.2⟩
  · rfl
  · rfl
  · rfl

/-- `f` holds for the next `k` places before `n`. -/
@[specialize] private def runAll (f : Nat → Bool) (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, i => if i < n then if f i then runAll f n k (i + 1) else false else true

/-- `f` holds for all places from `i` to `n`. Before `lim`, `quiet i` settles 32 of them at once: most of a stack is untouched. -/
@[specialize] private def strideAll (quiet f : Nat → Bool) (lim n i : Nat) : Bool :=
  if i < n then
    if decide (i + 32 ≤ lim) && quiet i then strideAll quiet f lim n (i + 32)
    else if runAll f n 8 i then strideAll quiet f lim n (i + 8) else false
  else true
termination_by n - i

private theorem runAll_iff (f : Nat → Bool) (n : Nat) : ∀ k i, runAll f n k i = true ↔ ∀ j, i ≤ j → j < i + k → j < n → f j = true
  | 0, i => ⟨fun _ j h1 h2 _ => by omega, fun _ => rfl⟩
  | k + 1, i => by
    unfold runAll
    split
    · rename_i hi
      split
      · rename_i hf
        rw [runAll_iff f n k (i + 1)]
        constructor
        · intro h j h1 h2 h3
          by_cases e : j = i
          · rw [e]; exact hf
          · exact h j (by omega) (by omega) h3
        · intro h j h1 h2 h3; exact h j (by omega) (by omega) h3
      · rename_i hf
        exact ⟨(fun h => by cases h), fun h => absurd (h i (Nat.le_refl _) (by omega) hi) hf⟩
    · exact ⟨fun _ j h1 _ h3 => by omega, fun _ => rfl⟩

private theorem strideAll_iff {quiet f : Nat → Bool} {lim : Nat} (n : Nat) (hq : ∀ i, i + 32 ≤ lim → quiet i = true → ∀ j, i ≤ j → j < i + 32 → f j = true) :
    ∀ rem i, n - i ≤ rem → (strideAll quiet f lim n i = true ↔ ∀ j, i ≤ j → j < n → f j = true)
  | 0, i, hr => by
    unfold strideAll
    rw [ite_of_not (by omega : ¬ i < n)]
    exact ⟨fun _ j h1 h2 => by omega, fun _ => rfl⟩
  | rem + 1, i, hr => by
    unfold strideAll
    split
    · split
      · rename_i h
        rw [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hl, h⟩ := h
        rw [strideAll_iff n hq rem (i + 32) (by omega)]
        constructor
        · intro g j h1 h2
          by_cases e : j < i + 32
          · exact hq i hl h j h1 e
          · exact g j (by omega) h2
        · intro g j h1 h2; exact g j (by omega) h2
      · split
        · rename_i h
          rw [runAll_iff] at h
          rw [strideAll_iff n hq rem (i + 8) (by omega)]
          constructor
          · intro g j h1 h2
            by_cases e : j < i + 8
            · exact h j h1 e h2
            · exact g j (by omega) h2
          · intro g j h1 h2; exact g j (by omega) h2
        · rename_i h
          refine ⟨(fun g => by cases g), fun g => absurd ((runAll_iff f n 8 i).mpr fun j h1 _ h3 => g j h1 h3) h⟩
    · exact ⟨fun _ j h1 h2 => by omega, fun _ => rfl⟩

/-- The 32 bytes at `i` are zero. -/
@[inline] private def zero32 (m : @& ByteArray) (i : Nat) : Bool :=
  (FastByteSlab.baReadU64LE m i ||| FastByteSlab.baReadU64LE m (i + 8) ||| FastByteSlab.baReadU64LE m (i + 16) ||| FastByteSlab.baReadU64LE m (i + 24)) == 0

private theorem word_get {m : ByteArray} {o j : Nat} (h : o + 8 ≤ m.size) (h1 : o ≤ j) (h2 : j < o + 8) : m.get! j = byteOf (FastByteSlab.baReadU64LE m o) (j - o) := by
  rw [byteOf_baReadU64LE m o (j - o) h (by omega), show o + (j - o) = j by omega]

private theorem zero32_get {m : ByteArray} {i : Nat} (hm : i + 32 ≤ m.size) (h : zero32 m i = true) {j : Nat} (h1 : i ≤ j) (h2 : j < i + 32) : m.get! j = 0 := by
  simp only [zero32, beq_iff_eq, UInt64.or_eq_zero_iff] at h
  obtain ⟨⟨⟨g0, g1⟩, g2⟩, g3⟩ := h
  by_cases e0 : j < i + 8
  · rw [word_get (o := i) (by omega) h1 e0, g0, byteOf_zero]
  by_cases e1 : j < i + 16
  · rw [word_get (o := i + 8) (by omega) (by omega) (by omega), g1, byteOf_zero]
  by_cases e2 : j < i + 24
  · rw [word_get (o := i + 16) (by omega) (by omega) (by omega), g2, byteOf_zero]
  · rw [word_get (o := i + 24) (by omega) (by omega) (by omega), g3, byteOf_zero]

/-- Where marks and bytes are the same: every marked byte has one source on both sides. -/
@[inline] private def sameSrcAt (m : @& ByteArray) (a1 a2 : @& Array Nat) (i : Nat) : Bool :=
  if m.get! i == 0 then true else let x := a1.getD i 0; if x == 0 then false else x == a2.getD i 0

private def sameSrcs (m : @& ByteArray) (a1 a2 : @& Array Nat) (n : Nat) : Bool :=
  strideAll (zero32 m ·) (sameSrcAt m a1 a2 ·) m.size n 0

/-- One word of both sides: unmarked, and the same. -/
@[inline] private def diffWord (m1 d1 m2 d2 : @& ByteArray) (i : Nat) : UInt64 :=
  FastByteSlab.baReadU64LE m1 i ||| FastByteSlab.baReadU64LE m2 i ||| (FastByteSlab.baReadU64LE d1 i ^^^ FastByteSlab.baReadU64LE d2 i)

private def sameStride (m1 : @& ByteArray) (a1 : @& Array Nat) (d1 : @& ByteArray)
    (m2 : @& ByteArray) (a2 : @& Array Nat) (d2 : @& ByteArray) (n : Nat) : Bool :=
  strideAll (fun i => (diffWord m1 d1 m2 d2 i ||| diffWord m1 d1 m2 d2 (i + 8) ||| diffWord m1 d1 m2 d2 (i + 16) ||| diffWord m1 d1 m2 d2 (i + 24)) == 0)
    (sameByteAt m1 a1 d1 m2 a2 d2 ·) (min (min m1.size m2.size) (min d1.size d2.size)) n 0

/-- Untouched regions share their marks and bytes with the template, so both comparisons are one of pointers there, and otherwise one `memcmp`. -/
def sameBytesFast (m1 : ByteArray) (a1 : Array Nat) (r1 : MemRegion)
    (m2 : ByteArray) (a2 : Array Nat) (r2 : MemRegion) : Bool :=
  decide (r1.vaddr = r2.vaddr) && decide (r1.writable = r2.writable) &&
  decide (r1.data.size = r2.data.size) &&
    if m1 = m2 ∧ r1.data = r2.data then sameSrcs m1 a1 a2 r1.data.size
    else sameStride m1 a1 r1.data m2 a2 r2.data r1.data.size

private theorem allBelow_iff_forall (f : Nat → Bool) :
    ∀ n, allBelow f n = true ↔ ∀ i, i < n → f i = true
  | 0 => ⟨fun _ _ hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩
  | n + 1 => by
    constructor
    · intro h i hi
      exact allBelow_spec f (n + 1) h i hi
    · intro h
      rw [allBelow]
      have hn : f n = true := h n (Nat.lt_succ_self n)
      rw [if_pos hn]
      exact (allBelow_iff_forall f n).mpr fun i hi => h i (Nat.lt_succ_of_lt hi)

private theorem diffWord_zero {m1 d1 m2 d2 : ByteArray} {o j : Nat} (h : diffWord m1 d1 m2 d2 o = 0) (hm1 : o + 8 ≤ m1.size) (hd1 : o + 8 ≤ d1.size) (hm2 : o + 8 ≤ m2.size)
    (hd2 : o + 8 ≤ d2.size) (a1 a2 : Array Nat) (h1 : o ≤ j) (h2 : j < o + 8) : sameByteAt m1 a1 d1 m2 a2 d2 j = true := by
  simp only [diffWord, UInt64.or_eq_zero_iff, UInt64.xor_eq_zero_iff] at h
  obtain ⟨⟨g1, g2⟩, g3⟩ := h
  have e1 : m1.get! j = 0 := by rw [word_get hm1 h1 h2, g1, byteOf_zero]
  have e2 : m2.get! j = 0 := by rw [word_get hm2 h1 h2, g2, byteOf_zero]
  have e3 : d1.get! j = d2.get! j := by rw [word_get hd1 h1 h2, word_get hd2 h1 h2, g3]
  unfold sameByteAt
  simp [e1, e2, e3]

private theorem sameStride_iff (m1 : ByteArray) (a1 : Array Nat) (d1 : ByteArray) (m2 : ByteArray) (a2 : Array Nat) (d2 : ByteArray) (n : Nat) :
    sameStride m1 a1 d1 m2 a2 d2 n = true ↔ ∀ j, j < n → sameByteAt m1 a1 d1 m2 a2 d2 j = true := by
  unfold sameStride
  rw [strideAll_iff n _ n 0 (by omega)]
  · exact ⟨fun h j hj => h j (Nat.zero_le _) hj, fun h j _ hj => h j hj⟩
  · intro i hl h j h1 h2
    simp only [beq_iff_eq, UInt64.or_eq_zero_iff] at h
    obtain ⟨⟨⟨g0, g1⟩, g2⟩, g3⟩ := h
    by_cases e0 : j < i + 8
    · exact diffWord_zero g0 (by omega) (by omega) (by omega) (by omega) a1 a2 h1 e0
    by_cases e1 : j < i + 16
    · exact diffWord_zero g1 (by omega) (by omega) (by omega) (by omega) a1 a2 (by omega) (by omega)
    by_cases e2 : j < i + 24
    · exact diffWord_zero g2 (by omega) (by omega) (by omega) (by omega) a1 a2 (by omega) (by omega)
    · exact diffWord_zero g3 (by omega) (by omega) (by omega) (by omega) a1 a2 (by omega) (by omega)

private theorem sameSrcAt_eq (m : ByteArray) (a1 a2 : Array Nat) (d : ByteArray) (i : Nat) : sameSrcAt m a1 a2 i = sameByteAt m a1 d m a2 d i := by
  unfold sameSrcAt sameByteAt
  by_cases h : m.get! i = 0
  · simp [h]
  · have h' : (m.get! i == 0) = false := by simpa using h
    have h'' : (m.get! i != 0) = true := by simpa using h
    simp only [h', h'', Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.and_self]
    show _ = (!(a1.getD i 0 == 0) && _)
    cases a1.getD i 0 == 0 <;> rfl

private theorem sameSrcs_iff (m : ByteArray) (a1 a2 : Array Nat) (d : ByteArray) (n : Nat) : sameSrcs m a1 a2 n = true ↔ ∀ j, j < n → sameByteAt m a1 d m a2 d j = true := by
  unfold sameSrcs
  rw [strideAll_iff n _ n 0 (by omega)]
  · simp only [sameSrcAt_eq m a1 a2 d]
    exact ⟨fun h j hj => h j (Nat.zero_le _) hj, fun h j _ hj => h j hj⟩
  · intro i hl h j h1 h2
    simp [sameSrcAt, zero32_get hl h h1 h2]

@[csimp] theorem sameBytes_eq_fast : @sameBytes = @sameBytesFast := by
  funext m1 a1 r1 m2 a2 r2
  unfold sameBytes sameBytesFast
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [allBelow_iff_forall]
  simp only [← sameByteAt_eq]
  split
  · rename_i h
    rw [sameSrcs_iff m1 a1 a2 r1.data, ← h.1, ← h.2]
  · rw [sameStride_iff]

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

/-- Before the first operation only the marked bytes of `input` and `extRegions` have sources, each its own.
    Stack and heap carry an implicit zero suffix (see `putSrc_pad_getD`). -/
def Prov.start (t : VmState) (T : Marks) : Prov where
  regs := Array.replicate 11 #[]
  stack := #[]
  heap := #[]
  input := (Array.range t.mem.input.data.size).map fun i => if T.input.get! i = 0 then 0 else 257 + i
  ext := (Array.range t.mem.extRegions.size).map fun idx =>
    let base := extSrcBase t.mem idx
    let sz := (t.mem.extRegions[idx]!).data.size
    let mk := T.ext[idx]!
    (Array.range sz).map fun i => if mk.get! i = 0 then 0 else 257 + base + i

private def initMarkedSrcLoop (mk : @& ByteArray) (base sz i : Nat) (acc : Array Nat) : Array Nat :=
  if h : i < sz then
    let v := if mk.get! i == 0 then 0 else base + i
    initMarkedSrcLoop mk base sz (i + 1) (acc.push v)
  else acc
termination_by sz - i

/-- `initMarkedSrcLoop`, 32 unmarked bytes at a time. -/
private def markedSrcGo (mk : @& ByteArray) (base sz lim i : Nat) (acc : Array Nat) : Array Nat :=
  if i < sz then
    if decide (i + 32 ≤ lim) && zero32 mk i then markedSrcGo mk base sz lim (i + 32) (pushZeros 32 acc)
    else markedSrcGo mk base sz lim (i + 1) (acc.push (if mk.get! i == 0 then 0 else base + i))
  else acc
termination_by sz - i

private theorem initMarkedSrcLoop_zeros (mk : ByteArray) (base sz : Nat) : ∀ (k i : Nat) (acc : Array Nat), i + k ≤ sz → (∀ j, i ≤ j → j < i + k → mk.get! j = 0) →
    initMarkedSrcLoop mk base sz i acc = initMarkedSrcLoop mk base sz (i + k) (pushZeros k acc)
  | 0, _, _, _, _ => rfl
  | k + 1, i, acc, h, hz => by
    rw [initMarkedSrcLoop, dif_pos (by omega : i < sz)]
    simp only [hz i (Nat.le_refl _) (by omega), beq_self_eq_true, ↓reduceIte]
    rw [initMarkedSrcLoop_zeros mk base sz k (i + 1) (acc.push 0) (by omega) fun j h1 h2 => hz j (by omega) (by omega), show i + 1 + k = i + (k + 1) by omega]
    rfl

private theorem markedSrcGo_eq (mk : ByteArray) (base sz lim : Nat) (h1 : lim ≤ sz) (h2 : lim ≤ mk.size) : ∀ (rem i : Nat) (acc : Array Nat), sz - i ≤ rem →
    markedSrcGo mk base sz lim i acc = initMarkedSrcLoop mk base sz i acc
  | 0, i, acc, hr => by rw [markedSrcGo, ite_of_not (by omega : ¬ i < sz), initMarkedSrcLoop, dif_neg (by omega : ¬ i < sz)]
  | rem + 1, i, acc, hr => by
    rw [markedSrcGo]
    split
    · rename_i hi
      split
      · rename_i h
        rw [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hl, h⟩ := h
        rw [markedSrcGo_eq mk base sz lim h1 h2 rem (i + 32) _ (by omega)]
        exact (initMarkedSrcLoop_zeros mk base sz 32 i acc (by omega) fun j k1 k2 => zero32_get (by omega) h k1 k2).symm
      · rw [markedSrcGo_eq mk base sz lim h1 h2 rem (i + 1) _ (by omega)]
        conv => rhs; rw [initMarkedSrcLoop, dif_pos hi]
    · rename_i hi
      rw [initMarkedSrcLoop, dif_neg hi]

/-- `base + i` for every marked byte `i`, and 0 for the others. -/
def initMarkedSrcFast (mk : @& ByteArray) (base sz : Nat) : Array Nat :=
  markedSrcGo mk base sz (Nat.min sz mk.size) 0 (Array.emptyWithCapacity sz)

private def initExtSrcLoop (m : @& GuestMem) (extMks : @& Array ByteArray) (idx base : Nat)
    (acc : Array (Array Nat)) : Array (Array Nat) :=
  if h : idx < m.extRegions.size then
    let sz := (m.extRegions[idx]!).data.size
    let mk := extMks[idx]!
    initExtSrcLoop m extMks (idx + 1) (base + sz) (acc.push (initMarkedSrcFast mk (257 + base) sz))
  else acc
termination_by m.extRegions.size - idx

/-- Single-allocation, `O(N)` incremental-base implementation of `Prov.start` (zero `Array.range`,
    zero closure calls, zero `O(k²)` `extSrcBase` recomputation). -/
def Prov.startFast (t : VmState) (T : Marks) : Prov where
  regs := Array.replicate 11 #[]
  stack := #[]
  heap := #[]
  input := initMarkedSrcFast T.input 257 t.mem.input.data.size
  ext := initExtSrcLoop t.mem T.ext 0 t.mem.input.data.size (Array.emptyWithCapacity t.mem.extRegions.size)

private theorem initMarkedSrcLoop_eq (mk : ByteArray) (base sz : Nat) :
    ∀ (rem i : Nat) (acc : Array Nat) (_hrem : sz - i ≤ rem) (_hle : i ≤ sz) (hsz : acc.size = i),
      (∀ k (hk : k < i), acc[k]'(hsz ▸ hk) = if mk.get! k = 0 then 0 else base + k) →
      initMarkedSrcLoop mk base sz i acc =
        (Array.range sz).map (fun k => if mk.get! k = 0 then 0 else base + k)
  | 0, i, acc, hrem, hle, hsz, hinv => by
    have heq : i = sz := by omega
    subst heq
    rw [initMarkedSrcLoop, dif_neg (Nat.lt_irrefl _)]
    apply Array.ext
    · rw [Array.size_map, Array.size_range, hsz]
    · intro k h1 h2
      rw [Array.getElem_map, Array.getElem_range]
      exact hinv k (by omega)
  | rem + 1, i, acc, hrem, hle, hsz, hinv => by
    by_cases hlt : i < sz
    · rw [initMarkedSrcLoop, dif_pos hlt]
      refine initMarkedSrcLoop_eq mk base sz rem (i + 1) _ (by omega) (by omega)
        (by rw [Array.size_push, hsz]) (fun k hk => ?_)
      by_cases hki : k < i
      · rw [Array.getElem_push_lt (hsz ▸ hki)]
        exact hinv k hki
      · have hkeq : k = i := by omega
        subst hkeq
        have hidx : k = acc.size := by omega
        simp only [hidx, Array.getElem_push_eq]
        rw [← hidx]
        cases hc : (mk.get! k == 0)
        · have hne : mk.get! k ≠ 0 := by intro he; rw [he] at hc; cases hc
          simp [hne]
        · have heq : mk.get! k = 0 := beq_iff_eq.mp hc
          simp [heq]
    · have heq : i = sz := by omega
      subst heq
      rw [initMarkedSrcLoop, dif_neg (Nat.lt_irrefl _)]
      apply Array.ext
      · rw [Array.size_map, Array.size_range, hsz]
      · intro k h1 h2
        rw [Array.getElem_map, Array.getElem_range]
        exact hinv k (by omega)

theorem initMarkedSrcFast_eq (mk : ByteArray) (base sz : Nat) :
    initMarkedSrcFast mk base sz =
      (Array.range sz).map (fun k => if mk.get! k = 0 then 0 else base + k) :=
  (markedSrcGo_eq mk base sz _ (Nat.min_le_left _ _) (Nat.min_le_right _ _) sz 0 _ (by omega)).trans <|
    initMarkedSrcLoop_eq mk base sz sz 0 (Array.emptyWithCapacity sz) (by omega) (Nat.zero_le _)
      rfl (fun _ hk => absurd hk (Nat.not_lt_zero _))

private theorem initExtSrcLoop_eq (m : GuestMem) (extMks : Array ByteArray) :
    ∀ (rem idx base : Nat) (acc : Array (Array Nat))
      (_hrem : m.extRegions.size - idx ≤ rem) (_hle : idx ≤ m.extRegions.size)
      (_hbase : base = extSrcBase m idx) (hsz : acc.size = idx),
      (∀ k (hk : k < idx), acc[k]'(hsz ▸ hk) =
        (Array.range (m.extRegions[k]!).data.size).map
          (fun j => if (extMks[k]!).get! j = 0 then 0 else 257 + extSrcBase m k + j)) →
      initExtSrcLoop m extMks idx base acc =
        (Array.range m.extRegions.size).map fun k =>
          let b := extSrcBase m k
          let sz := (m.extRegions[k]!).data.size
          let mk := extMks[k]!
          (Array.range sz).map fun j => if mk.get! j = 0 then 0 else 257 + b + j
  | 0, idx, base, acc, hrem, hle, hbase, hsz, hinv => by
    have heq : idx = m.extRegions.size := by omega
    subst heq
    rw [initExtSrcLoop, dif_neg (Nat.lt_irrefl _)]
    apply Array.ext
    · rw [Array.size_map, Array.size_range, hsz]
    · intro k h1 h2
      rw [Array.getElem_map, Array.getElem_range]
      exact hinv k (by omega)
  | rem + 1, idx, base, acc, hrem, hle, hbase, hsz, hinv => by
    by_cases hlt : idx < m.extRegions.size
    · rw [initExtSrcLoop, dif_pos hlt]
      refine initExtSrcLoop_eq m extMks rem (idx + 1) (base + (m.extRegions[idx]!).data.size) _
        (by omega) (by omega) (by simp only [extSrcBase, hlt, ↓reduceIte, hbase])
        (by rw [Array.size_push, hsz]) (fun k hk => ?_)
      by_cases hki : k < idx
      · rw [Array.getElem_push_lt (hsz ▸ hki)]
        exact hinv k hki
      · have hkeq : k = idx := by omega
        subst hkeq
        have hidx : k = acc.size := by omega
        simp only [hidx, Array.getElem_push_eq]
        rw [← hidx, hbase, initMarkedSrcFast_eq]
    · have heq : idx = m.extRegions.size := by omega
      subst heq
      rw [initExtSrcLoop, dif_neg (Nat.lt_irrefl _)]
      apply Array.ext
      · rw [Array.size_map, Array.size_range, hsz]
      · intro k h1 h2
        rw [Array.getElem_map, Array.getElem_range]
        exact hinv k (by omega)

@[csimp] theorem provStart_eq_fast : @Prov.start = @Prov.startFast := by
  funext t T
  unfold Prov.start Prov.startFast
  congr 1
  · exact (initMarkedSrcFast_eq T.input 257 t.mem.input.data.size).symm
  · exact (initExtSrcLoop_eq t.mem T.ext t.mem.extRegions.size 0 t.mem.input.data.size
      (Array.emptyWithCapacity t.mem.extRegions.size) (by omega) (Nat.zero_le _) rfl
      rfl (fun _ hk => absurd hk (Nat.not_lt_zero _))).symm

theorem Copy.startAll {t s : VmState} {T : Marks} (hm : MemRel T s.mem t.mem) (hf : s.frames.size = 0) :
    Copy (.start t T) (srcBytes s.mem) s := by
  have z : ∀ i : Nat, (#[] : Array Nat).getD i 0 = 0 := fun i => by simp [Array.getD_eq_getD_getElem?]
  refine ⟨fun r _ i _ => ?_, fun i _ => ?_, fun i _ => ?_, fun i hi => ?_, hf.symm, fun k hk => by omega, fun idx hidx i hi => ?_⟩
  · have : (Prov.start t T).regs.getD r #[] = #[] := by
      show (Array.replicate 11 #[]).getD r #[] = _
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
    rw [this]; exact SrcOk.none
  · show SrcOk _ ((#[] : Array Nat).getD i 0) _; rw [z]; exact SrcOk.none
  · show SrcOk _ ((#[] : Array Nat).getD i 0) _; rw [z]; exact SrcOk.none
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
  have z : ∀ i : Nat, (#[] : Array Nat).getD i 0 = 0 := fun i => by simp [Array.getD_eq_getD_getElem?]
  refine ⟨fun r _ i _ => ?_, fun i _ => ?_, fun i _ => ?_, fun i _ => ?_, hf.symm, fun k hk => by omega, fun idx hidx => by rw [he] at hidx; exact absurd hidx (Nat.not_lt_zero _)⟩
  · have : (Prov.start t T).regs.getD r #[] = #[] := by
      show (Array.replicate 11 #[]).getD r #[] = _
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
    rw [this]; exact SrcOk.none
  · show SrcOk _ ((#[] : Array Nat).getD i 0) _; rw [z]; exact SrcOk.none
  · show SrcOk _ ((#[] : Array Nat).getD i 0) _; rw [z]; exact SrcOk.none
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
    refine ⟨rfl, ⟨by rw [huf]; rfl, by rw [huf]; rfl, fun i hi => by rw [huf] at hi; exact absurd hi (Nat.not_lt_zero _)⟩, ⟨rfl, by rw [hur]; decide, by change 11 ≤ 16; decide, fun _ _ => rfl⟩,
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

#trjitt_verify_axioms sameBytes_eq_fast
#trjitt_verify_axioms provStart_eq_fast
#trjitt_verify_axioms skipRun_run
#trjitt_verify_axioms agree_sound
#trjitt_verify_axioms reentry_run

end Trjitt.Ir.SlotSpec
