import Trjitt.Decompile.Fetch
import Trjitt.SvmSyscalls
import Trjitt.Ir.ByteFrame

/-!
# Callee contracts

A syscall or cross-program invocation is a parameter of the reference
semantics (`SyscallHandler`). A contract states what any such callee may
do to the caller's machine in one invocation: which physical bytes of each
writable region it may replace, whether it may change `r0` and the return
data, and that it cannot refund compute units. Everything else is framed,
on the continuing and on the aborting outcome alike. A contract makes no
promise that the callee continues.

The per-syscall theorems show that `solanaBuiltinSyscallHandler` meets a
precise contract for the logging and memory syscalls, including the exact
written bytes, the result register and the CU charge.
-/

namespace Trjitt.Decompile.Contract
open Sbpf SvmSyscalls

/-! ## Footprints and effects -/

/-- Physical byte offsets of each writable canonical region, and of each further input region
(`ext i`: the bytes of `GuestMem.extRegions[i]`). -/
structure Footprint where
  stack : Nat → Prop := fun _ => False
  heap : Nat → Prop := fun _ => False
  input : Nat → Prop := fun _ => False
  ext : Nat → Nat → Prop := fun _ _ => False

def Footprint.empty : Footprint := {}

abbrev span (off len i : Nat) : Prop := off ≤ i ∧ i < off + len

/-- The footprint of `len` bytes at offset `off` of the region `d` names. -/
def place (d : SliceDst) (off len : Nat) : Footprint :=
  match d with
  | .stack => { stack := span off len }
  | .input => { input := span off len }
  | .heap => { heap := span off len }
  | .ext i => { ext := fun i' k => i' = i ∧ span off len k }

/-- The bytes that a syscall's write of `len` bytes at `vaddr` lands on: the place
`locateWrite` finds (the order of the slice writers). -/
def image (cfg : AgaveConfig) (m : GuestMem) (vaddr len : UInt64) : Footprint :=
  if len = 0 then {} else
  match locateWrite cfg m vaddr len with
  | some (d, off) => place d off len.toNat
  | none => {}

/-- `m'`'s further input regions are `m`'s, as many and laid out alike, and each byte `fp`
does not name is kept. -/
structure ExtKeeps (m m' : GuestMem) (fp : Nat → Nat → Prop) : Prop where
  size : m'.extRegions.size = m.extRegions.size
  vaddr : ∀ i : Nat, (m'.extRegions[i]!).vaddr = (m.extRegions[i]!).vaddr
  dsize : ∀ i : Nat, (m'.extRegions[i]!).data.size = (m.extRegions[i]!).data.size
  writable : ∀ i : Nat, (m'.extRegions[i]!).writable = (m.extRegions[i]!).writable
  bytes : ∀ (i k : Nat), ¬fp i k → (m'.extRegions[i]!).data.get! k = (m.extRegions[i]!).data.get! k

theorem ExtKeeps.of_eq {m m' : GuestMem} {fp : Nat → Nat → Prop}
    (h : m'.extRegions = m.extRegions) : ExtKeeps m m' fp :=
  ⟨by rw [h], fun _ => by rw [h], fun _ => by rw [h], fun _ => by rw [h], fun _ _ _ => by rw [h]⟩

theorem ExtKeeps.refl (m : GuestMem) (fp : Nat → Nat → Prop) : ExtKeeps m m fp := .of_eq rfl

structure Effects where
  writes : Footprint
  /-- Whether `r0` may change. The other registers never do. -/
  result : Prop
  /-- Whether the return data and its program ID may change. -/
  returns : Prop

/-- `t` differs from `s` only as `e` permits. The PC, call frames, fault
fields, read-only data and the layout of every region are fixed. -/
structure Within (e : Effects) (s t : VmState) : Prop where
  shape : t = { s with regs := t.regs, cu := t.cu, mem := t.mem,
                       returnData := t.returnData, returnProgramId := t.returnProgramId }
  size : t.regs.size = s.regs.size
  regs : ∀ i, i ≠ 0 → t.regs[i]! = s.regs[i]!
  result : ¬e.result → t.regs[0]! = s.regs[0]!
  budget : t.cu ≤ s.cu
  layout : MemLayoutEq s.mem t.mem
  rodata : t.mem.rodata = s.mem.rodata
  ext : ExtKeeps s.mem t.mem e.writes.ext
  stack : ∀ i, ¬e.writes.stack i → t.mem.stack.data.get! i = s.mem.stack.data.get! i
  heap : ∀ i, ¬e.writes.heap i → t.mem.heap.data.get! i = s.mem.heap.data.get! i
  input : ∀ i, ¬e.writes.input i → t.mem.input.data.get! i = s.mem.input.data.get! i
  returns : ¬e.returns → t.returnData = s.returnData ∧ t.returnProgramId = s.returnProgramId

def after : StepOutcome → VmState
  | .cont t | .halt _ t => t

/-- `sys` meets the contract for `hash` at states satisfying `pre`. `ok`
constrains a continuing result further, for example its exact bytes. -/
structure Meets (sys : SyscallHandler) (hash : UInt32) (pre : VmState → Prop)
    (eff : VmState → Effects) (ok : VmState → VmState → Prop) : Prop where
  within : ∀ s, pre s → Within (eff s) s (after (sys hash s))
  result : ∀ s t, pre s → sys hash s = .cont t → ok s t

/-! ## The syscall instruction -/

/-- The reference step of a metered syscall instruction: the callee sees the
state after the CU charge and PC increment, and a halt reports the call PC. -/
def invoke (sys : SyscallHandler) (h : UInt32) (s : VmState) : StepOutcome :=
  match sys h { s with pc := s.pc + 1, cu := s.cu - 1 } with
  | .cont t => .cont t
  | .halt c t => .halt c { t with pc := s.pc }

def args (s : VmState) : VmState := { s with pc := s.pc + 1, cu := s.cu - 1 }

theorem step_syscall {p : VerifiedProgram} {sys : SyscallHandler} {s : VmState} {h : UInt32}
    (hf : Fetch p s.pc (.callSyscall h)) (hcu : ¬s.cu ≤ 0) :
    stepInsn p sys s = invoke sys h s := by
  rw [stepInsn, ite_eq_right hcu, ite_eq_right (Nat.not_le.mpr hf.1), hf.2]
  rfl

theorem run_syscall {p : VerifiedProgram} {sys : SyscallHandler} {s : VmState} {h : UInt32}
    (hf : Fetch p s.pc (.callSyscall h)) (hcu : ¬s.cu ≤ 0) (n : Nat) :
    runFuel p sys (n + 1) s =
      match sys h (args s) with
      | .cont t => runFuel p sys n t
      | .halt c t => .halt c { t with pc := s.pc } := by
  simp only [runFuel, step_syscall hf hcu, invoke, args]
  cases sys h { s with pc := s.pc + 1, cu := s.cu - 1 } <;> rfl

/-- At a call site, the callee sees nonnegative CU: the instruction charged
one unit from a positive meter. -/
theorem args_cu {s : VmState} (hcu : ¬s.cu ≤ 0) : 0 ≤ (args s).cu := by
  have hl := s.cu.toInt_lt
  have hg : 0 < s.cu.toInt := by
    have := mt Int64.le_iff_toInt_le.mpr hcu
    change ¬s.cu.toInt ≤ 0 at this
    omega
  rw [Int64.le_iff_toInt_le]
  change (0 : Int) ≤ (s.cu - 1).toInt
  rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl,
    Int.bmod_eq_of_le (by omega) (by omega)]
  omega

/-! ## Byte laws of the slice writers -/

theorem get!_eq (b : ByteArray) (i : Nat) : b.get! i = b.data[i]?.getD 0 := by
  cases b with
  | mk d =>
    simp only [ByteArray.get!, getElem!_def]
    cases d[i]? <;> rfl

theorem size_eq (b : ByteArray) : b.data.size = b.size := rfl

theorem blit_get! (dst : ByteArray) (dstOff : Nat) (src : ByteArray) (srcOff len : Nat)
    (hs : srcOff + len ≤ src.size) (hd : dstOff + len ≤ dst.size) (i : Nat) :
    (blitBytesSlice dst dstOff src srcOff len).get! i =
      if span dstOff len i then src.get! (srcOff + (i - dstOff)) else dst.get! i := by
  unfold blitBytesSlice
  rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hs, hd⟩)]
  simp only [ByteArray.copySlice, get!_eq]
  have hmin : min len (src.data.size - srcOff) = len := by rw [size_eq]; omega
  rw [hmin]
  unfold span
  have hds := size_eq dst
  have hss := size_eq src
  by_cases h1 : i < dstOff
  · rw [ite_eq_right (by omega), Array.getElem?_append_left (by simp; omega),
      Array.getElem?_append_left (by simp; omega), Array.getElem?_extract,
      ite_eq_left (by omega), Nat.zero_add]
  by_cases h2 : i < dstOff + len
  · rw [ite_eq_left (by omega), Array.getElem?_append_left (by simp; omega),
      Array.getElem?_append_right (by simp; omega), Array.getElem?_extract]
    simp only [Array.size_extract]
    rw [ite_eq_left (by omega)]
    congr 3
    omega
  · rw [ite_eq_right (by omega), Array.getElem?_append_right (by simp; omega), Array.getElem?_extract]
    simp only [Array.size_append, Array.size_extract]
    by_cases h3 : i < dst.size
    · rw [ite_eq_left (by omega)]
      congr 2
      omega
    · rw [ite_eq_right (by omega), Array.getElem?_eq_none (by omega)]

theorem set!_get! (b : ByteArray) (j i : Nat) (v : UInt8) :
    (b.set! j v).get! i = if j = i ∧ i < b.size then v else b.get! i := by
  simp only [get!_eq, ByteArray.set!, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : j = i
  · subst h
    by_cases hl : j < b.size
    · simp [hl]
    · simp only [true_and, hl, ↓reduceIte]
      rw [ite_eq_right (by rw [size_eq]; exact hl), Array.getElem?_eq_none (by rw [size_eq]; omega)]
  · simp [h]

theorem fill_go_get! (off : Nat) (val : UInt8) :
    ∀ k (acc : ByteArray) i, (fillBytesSpec.go off val k acc).get! i =
      if span off k i ∧ i < acc.size then val else acc.get! i := by
  intro k
  induction k with
  | zero =>
    intro acc i
    exact (ite_eq_right (by omega)).symm
  | succ j ih =>
    intro acc i
    simp only [fillBytesSpec.go]
    rw [ih, ByteArray.size_set!, set!_get!]
    unfold span
    by_cases h : off + j = i
    · subst h; by_cases hl : off + j < acc.size <;> simp [hl]
    · by_cases hs : off ≤ i ∧ i < off + j
      · simp only [hs, and_self, true_and, h, false_and, ↓reduceIte,
          show off ≤ i ∧ i < off + (j + 1) from ⟨hs.1, by omega⟩]
      · simp only [hs, false_and, ↓reduceIte, h]
        have : ¬(off ≤ i ∧ i < off + (j + 1)) := by omega
        simp [this]

theorem fill_get! (dst : ByteArray) (off len : Nat) (val : UInt8) (i : Nat) :
    (fillBytes dst off len val).get! i =
      if span off len i ∧ i < dst.size then val else dst.get! i :=
  fill_go_get! off val len dst i

/-! ## Region writes -/

theorem image_eq {cfg : AgaveConfig} {m : GuestMem} {vaddr len : UInt64} {d : SliceDst} {off : Nat}
    (hl : locateWrite cfg m vaddr len = some (d, off)) (hz : len ≠ 0) :
    image cfg m vaddr len = place d off len.toNat := by
  unfold image
  rw [ite_eq_right hz, hl]

/-- Facts about a size-preserving rewrite of one region's bytes. -/
structure Rewrites (m m' : GuestMem) (fp : Footprint) : Prop where
  layout : MemLayoutEq m m'
  rodata : m'.rodata = m.rodata
  ext : ExtKeeps m m' fp.ext
  stack : ∀ i, ¬fp.stack i → m'.stack.data.get! i = m.stack.data.get! i
  heap : ∀ i, ¬fp.heap i → m'.heap.data.get! i = m.heap.data.get! i
  input : ∀ i, ¬fp.input i → m'.input.data.get! i = m.input.data.get! i

theorem Rewrites.refl (m : GuestMem) (fp : Footprint) : Rewrites m m fp :=
  ⟨memLayoutEq_refl m, rfl, ExtKeeps.refl _ _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem set!_getElem! (a : Array MemRegion) (i j : Nat) (x : MemRegion) :
    (a.set! i x)[j]! = if i = j ∧ i < a.size then x else a[j]! := by
  simp only [Array.set!, getElem!_def, Array.getElem?_setIfInBounds]
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : i < a.size <;> simp [h2]
  · simp [h1]

theorem rewrites_setData (m : GuestMem) (dst : SliceDst) {off len : Nat}
    (d : ByteArray) (hsz : d.size = (dst.region m).data.size)
    (hout : ∀ i, ¬span off len i → d.get! i = (dst.region m).data.get! i) :
    Rewrites m (m.setSlice dst d) (place dst off len) := by
  cases dst with
  | stack => exact ⟨by simp [MemLayoutEq, GuestMem.setSlice, hsz, SliceDst.region], rfl,
      .of_eq rfl, hout, fun _ _ => rfl, fun _ _ => rfl⟩
  | input => exact ⟨by simp [MemLayoutEq, GuestMem.setSlice, hsz, SliceDst.region], rfl,
      .of_eq rfl, fun _ _ => rfl, fun _ _ => rfl, hout⟩
  | heap => exact ⟨by simp [MemLayoutEq, GuestMem.setSlice, hsz, SliceDst.region], rfl,
      .of_eq rfl, fun _ _ => rfl, hout, fun _ _ => rfl⟩
  | ext i =>
    have hg := fun k => set!_getElem! m.extRegions i k { m.extRegions[i]! with data := d }
    refine ⟨by simp [MemLayoutEq, GuestMem.setSlice], rfl, ⟨by simp [GuestMem.setSlice], fun k => ?_,
      fun k => ?_, fun k => ?_, fun k b hb => ?_⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · simp only [GuestMem.setSlice, hg]; split
      · rename_i h; obtain ⟨rfl, -⟩ := h; rfl
      · rfl
    · simp only [GuestMem.setSlice, hg]; split
      · rename_i h; obtain ⟨rfl, -⟩ := h; exact hsz
      · rfl
    · simp only [GuestMem.setSlice, hg]; split
      · rename_i h; obtain ⟨rfl, -⟩ := h; rfl
      · rfl
    · simp only [GuestMem.setSlice, hg]; split
      · rename_i h; obtain ⟨rfl, -⟩ := h
        exact hout b (fun hs => hb ⟨rfl, hs⟩)
      · rfl

theorem offsetOf_fit {r : MemRegion} {vaddr len : UInt64} {off : Nat}
    (h : r.offsetOf vaddr len = some off) : off + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOf at h
  split at h
  · dsimp only at h
    split at h
    · cases h; assumption
    · cases h
  · cases h

/-- A located write lands inside its region's bytes: on the stack at its `sliceOffset`,
elsewhere at its `offsetOf`. -/
theorem locate_some {cfg : AgaveConfig} {m : GuestMem} {vaddr len : UInt64} {d : SliceDst}
    {off : Nat} (h : locateWrite cfg m vaddr len = some (d, off)) :
    off + len.toNat ≤ (d.region m).data.size ∧
      (d = .stack → m.stack.sliceOffset cfg vaddr len = some off) ∧
      (d ≠ .stack → (d.region m).offsetOf vaddr len = some off) := by
  unfold locateWrite at h
  split at h
  · cases h; rename_i hs
    exact ⟨MemRegion.sliceOffset_fit hs, fun _ => hs, fun h => absurd rfl h⟩
  · split at h
    · cases h; rename_i hs; exact ⟨offsetOf_fit hs, fun h => (nomatch h), fun _ => hs⟩
    · split at h
      · cases h; rename_i hs; exact ⟨offsetOf_fit hs, fun h => (nomatch h), fun _ => hs⟩
      · split at h
        · cases h
        · cases hf : findExtRegionIdx m.extRegions vaddr len with
          | none => rw [hf] at h; cases h
          | some p =>
            obtain ⟨i, o⟩ := p
            rw [hf] at h; cases h
            have hs := (findExtRegionIdx_bounds hf).2.1
            exact ⟨offsetOf_fit hs, fun h => (nomatch h), fun _ => hs⟩

/-- A slice copy into writable memory rewrites exactly the located bytes. -/
theorem blit_spec {cfg : AgaveConfig} {m m' : GuestMem} {vaddr : UInt64} {src : ByteArray}
    {srcOff : Nat} {len : UInt64} (hz : len ≠ 0)
    (h : blitGuestSliceFrom cfg m vaddr src srcOff len = some m') :
    ∃ d off, locateWrite cfg m vaddr len = some (d, off) ∧ (d.region m).writable = true ∧
      m' = m.setSlice d (blitBytesSlice (d.region m).data off src srcOff len.toNat) := by
  unfold blitGuestSliceFrom at h
  rw [ite_eq_right (by simpa using hz)] at h
  split at h
  · rename_i d off hl
    split at h
    · cases h; rename_i hw; exact ⟨d, off, hl, hw, rfl⟩
    · cases h
  · cases h

theorem fill_spec {cfg : AgaveConfig} {m m' : GuestMem} {vaddr len : UInt64} {val : UInt8}
    (hz : len ≠ 0) (h : fillGuestSlice cfg m vaddr len val = some m') :
    ∃ d off, locateWrite cfg m vaddr len = some (d, off) ∧ (d.region m).writable = true ∧
      m' = m.setSlice d (fillBytes (d.region m).data off len.toNat val) := by
  unfold fillGuestSlice at h
  rw [ite_eq_right (by simpa using hz)] at h
  split at h
  · rename_i d off hl
    split at h
    · cases h; rename_i hw; exact ⟨d, off, hl, hw, rfl⟩
    · cases h
  · cases h

theorem Rewrites.mono {m m' : GuestMem} {fp fp' : Footprint} (h : Rewrites m m' fp)
    (hs : ∀ i, fp.stack i → fp'.stack i) (hh : ∀ i, fp.heap i → fp'.heap i)
    (hi : ∀ i, fp.input i → fp'.input i) (he : ∀ i k, fp.ext i k → fp'.ext i k) :
    Rewrites m m' fp' :=
  ⟨h.layout, h.rodata, ⟨h.ext.size, h.ext.vaddr, h.ext.dsize, h.ext.writable,
      fun i k n => h.ext.bytes i k (mt (he i k) n)⟩,
    fun i n => h.stack i (mt (hs i) n), fun i n => h.heap i (mt (hh i) n),
    fun i n => h.input i (mt (hi i) n)⟩

/-- A located rewrite that keeps every byte outside the written span. -/
theorem rewrites_located {cfg : AgaveConfig} {m : GuestMem} {vaddr len : UInt64} {dst : SliceDst}
    {off : Nat} (hl : locateWrite cfg m vaddr len = some (dst, off)) (hz : len ≠ 0) (d : ByteArray)
    (hsz : d.size = (dst.region m).data.size)
    (hout : ∀ i, ¬span off len.toNat i → d.get! i = (dst.region m).data.get! i) :
    Rewrites m (m.setSlice dst d) (image cfg m vaddr len) := by
  rw [image_eq hl hz]
  exact rewrites_setData m dst d hsz hout

/-! ## Compute units -/

theorem consume_some {s s1 : VmState} {c : UInt64} (h : consumeCu s c = some s1) :
    s1 = { s with cu := s1.cu } ∧ 0 ≤ s1.cu.toInt ∧ s1.cu.toInt = s.cu.toInt - c.toNat := by
  unfold consumeCu at h
  split at h
  · cases h
  · rename_i hok
    injection h with h
    subst h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
    have hge0 : 0 ≤ s.cu.toInt := by
      have h0 : ¬ (s.cu.toInt < (0 : Int64).toInt) := by
        simpa [Int64.lt_iff_toInt_lt] using hok.1
      change ¬ (s.cu.toInt < 0) at h0
      omega
    have hleU : c.toNat ≤ s.cu.toUInt64.toNat := by
      have hgt : ¬ (s.cu.toUInt64.toNat < c.toNat) := by
        simpa [UInt64.lt_iff_toNat_lt] using hok.2
      omega
    have hbv : s.cu.toBitVec.toNat = s.cu.toUInt64.toNat := rfl
    have hcuInt : s.cu.toInt = s.cu.toBitVec.toInt := rfl
    have hcond := BitVec.toInt_eq_toNat_cond s.cu.toBitVec
    have hltHalf : 2 * s.cu.toBitVec.toNat < 2 ^ 64 := by
      by_cases hlt : 2 * s.cu.toBitVec.toNat < 2 ^ 64
      · exact hlt
      · simp only [hlt, ↓reduceIte] at hcond
        have hbound : s.cu.toBitVec.toNat < 2 ^ 64 := s.cu.toBitVec.isLt
        omega
    have hstEq : s.cu.toInt = (s.cu.toUInt64.toNat : Int) := by
      rw [hcuInt, hcond]
      simp only [hltHalf, ↓reduceIte]
      rw [hbv]
    have hsubNat : (s.cu.toUInt64 - c).toNat = s.cu.toUInt64.toNat - c.toNat :=
      UInt64.toNat_sub_of_le s.cu.toUInt64 c (by rw [UInt64.le_iff_toNat_le]; exact hleU)
    have hsubBv : (Int64.ofUInt64 (s.cu.toUInt64 - c)).toBitVec.toNat =
        s.cu.toUInt64.toNat - c.toNat := by
      change (s.cu.toUInt64 - c).toNat = _
      exact hsubNat
    have hlt2 : 2 * (Int64.ofUInt64 (s.cu.toUInt64 - c)).toBitVec.toNat < 2 ^ 64 := by
      rw [hsubBv]; omega
    have hnewEq : (Int64.ofUInt64 (s.cu.toUInt64 - c)).toInt =
        ((s.cu.toUInt64.toNat - c.toNat : Nat) : Int) := by
      change (Int64.ofUInt64 (s.cu.toUInt64 - c)).toBitVec.toInt = _
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [hlt2, ↓reduceIte]
      rw [hsubBv]
    refine ⟨rfl, ?_, ?_⟩
    · dsimp only; rw [hnewEq]; omega
    · dsimp only; rw [hnewEq, hstEq]; omega

theorem cu_le {a b : Int64} (h : a.toInt ≤ b.toInt) : a ≤ b := Int64.le_iff_toInt_le.mpr h

/-! ## Contract construction -/

theorem within_mk {e : Effects} {s : VmState} {regs : Array UInt64} {cu : Int64} {mem : GuestMem}
    (hsize : regs.size = s.regs.size) (hregs : ∀ i, i ≠ 0 → regs[i]! = s.regs[i]!)
    (hr0 : ¬e.result → regs[0]! = s.regs[0]!) (hcu : cu ≤ s.cu)
    (hmem : Rewrites s.mem mem e.writes) :
    Within e s { s with regs, cu, mem } :=
  ⟨rfl, hsize, hregs, hr0, hcu, hmem.layout, hmem.rodata, hmem.ext, hmem.stack, hmem.heap,
    hmem.input, fun _ => ⟨rfl, rfl⟩⟩

theorem within_cu {e : Effects} {s : VmState} {cu : Int64} (hcu : cu ≤ s.cu) :
    Within e s { s with cu } :=
  within_mk (regs := s.regs) (mem := s.mem) rfl (fun _ _ => rfl) (fun _ => rfl) hcu
    (Rewrites.refl _ _)

theorem set0_size (r : Array UInt64) (v : UInt64) : (r.set! 0 v).size = r.size :=
  array_set_bang_size _ _ _

theorem set0_other (r : Array UInt64) (v : UInt64) (i : Nat) (h : i ≠ 0) :
    (r.set! 0 v)[i]! = r[i]! :=
  getElem_bang_set_bang_ne _ _ _ _ (Ne.symm h)

/-- Footprint-free effects: the callee may set `r0` only. -/
def readOnly : Effects := { writes := {}, result := True, returns := False }

/-- A located write: the callee may set `r0` and the given bytes. -/
def writing (fp : Footprint) : Effects := { writes := fp, result := True, returns := False }

def Clean (s : VmState) : Prop := 0 ≤ s.cu

/-- Every outcome that only charges CU, halting or not, is within any effects. -/
theorem within_charge {e : Effects} {s s1 : VmState} {c : UInt64}
    (h : consumeCu s c = some s1) : Within e s s1 := by
  obtain ⟨h1, -, h3⟩ := consume_some h
  rw [h1]
  exact within_cu (cu_le (by omega))

theorem within_exhaust {e : Effects} {s : VmState} (hc : Clean s) :
    Within e s { s with cu := -1 } :=
  within_cu (cu_le (by have := Int64.le_iff_toInt_le.mp hc; change (0 : Int) ≤ _ at this
                       change (-1 : Int) ≤ _; omega))

theorem within_result {e : Effects} {s s1 : VmState} {c : UInt64} (hr : e.result) (v : UInt64)
    (h : consumeCu s c = some s1) : Within e s (s1.setReg 0 v) := by
  obtain ⟨h1, -, h3⟩ := consume_some h
  rw [h1]
  exact within_mk (mem := s.mem) (set0_size _ _) (set0_other _ _) (fun n => absurd hr n)
    (cu_le (by dsimp only; omega)) (Rewrites.refl _ _)

/-! ## `sol_log_` -/

def logCost (s : VmState) : UInt64 := if s.getReg 2 ≥ 100 then s.getReg 2 else 100

/-- A continuing log changes nothing but `r0`, which becomes zero, and the
exact charge `max(100, r2)`. Its message slice was readable UTF-8. -/
def LogOk (cfg : AgaveConfig) (s t : VmState) : Prop :=
  t = { s with regs := s.regs.set! 0 0, cu := t.cu } ∧
    t.cu.toInt = s.cu.toInt - (logCost s).toNat ∧
    ∃ buf off, resolveReadSlice cfg s.mem (s.getReg 1) (s.getReg 2) = some (buf, off) ∧
      isValidUtf8Slice buf off (s.getReg 2).toNat = true

private theorem builtin_log (c : SyscallCfg) (s : VmState) : solanaBuiltinSyscallHandler c SYS_SOL_LOG s =
    match consumeCu s (logCost s) with
    | none => .halt .outOfCompute { s with cu := -1 }
    | some s1 =>
      match resolveReadSlice c.vm s1.mem (s.getReg 1) (s.getReg 2) with
      | none => .halt .accessViolation s1
      | some (buf, off) =>
        if !isValidUtf8Slice buf off (s.getReg 2).toNat then .halt .syscallAbort s1
        else .cont (s1.setReg 0 0) := rfl

theorem log_meets (c : SyscallCfg) :
    Meets (solanaBuiltinSyscallHandler c) SYS_SOL_LOG Clean (fun _ => readOnly) (LogOk c.vm) := by
  refine ⟨fun s hc => ?_, fun s t _ h => ?_⟩
  · rw [builtin_log]
    cases h1 : consumeCu s (logCost s) with
    | none => exact within_exhaust hc
    | some s1 =>
      dsimp only
      cases h2 : resolveReadSlice c.vm s1.mem (s.getReg 1) (s.getReg 2) with
      | none => exact within_charge h1
      | some x =>
        obtain ⟨buf, off⟩ := x
        dsimp only
        split
        · exact within_charge h1
        · exact within_result trivial 0 h1
  · rw [builtin_log] at h
    cases h1 : consumeCu s (logCost s) with
    | none => rw [h1] at h; cases h
    | some s1 =>
      rw [h1] at h
      dsimp only at h
      obtain ⟨e1, -, e3⟩ := consume_some h1
      have hm : s1.mem = s.mem := by rw [e1]
      cases h2 : resolveReadSlice c.vm s1.mem (s.getReg 1) (s.getReg 2) with
      | none => rw [h2] at h; cases h
      | some x =>
        obtain ⟨buf, off⟩ := x
        rw [h2] at h
        dsimp only at h
        split at h
        · cases h
        · rename_i hv
          cases h
          refine ⟨by rw [e1]; rfl, e3, buf, off, hm ▸ h2, by simpa using hv⟩

/-! ## Memory syscalls -/

theorem region_setSlice {m : GuestMem} {dst : SliceDst} {off : Nat}
    (hpos : off < (dst.region m).data.size) (d : ByteArray) :
    (dst.region (m.setSlice dst d)).data = d := by
  cases dst with
  | stack => rfl
  | input => rfl
  | heap => rfl
  | ext i =>
    have hi : i < m.extRegions.size := by
      rcases Nat.lt_or_ge i m.extRegions.size with h | h
      · exact h
      · have e : m.extRegions[i]! = default := by simp [getElem!_def, Array.getElem?_eq_none h]
        simp only [SliceDst.region, e] at hpos
        exact absurd hpos (Nat.not_lt_zero _)
    simp [SliceDst.region, GuestMem.setSlice, hi]

theorem resolve_fit {cfg : AgaveConfig} {m : GuestMem} {vaddr len : UInt64} {buf : ByteArray}
    {off : Nat} (hz : len ≠ 0) (h : resolveReadSlice cfg m vaddr len = some (buf, off)) :
    off + len.toNat ≤ buf.size := by
  unfold resolveReadSlice at h
  rw [ite_eq_right (by simpa using hz)] at h
  split at h
  · cases h; exact MemRegion.sliceOffset_fit (by assumption)
  · split at h
    · cases h; exact offsetOf_fit (by assumption)
    · split at h
      · cases h; exact offsetOf_fit (by assumption)
      · split at h
        · cases h; exact offsetOf_fit (by assumption)
        · split at h
          · cases h
            exact offsetOf_fit (findExtRegionIdx_bounds (by assumption)).2.1
          · cases h

/-- Effects of a callee that writes `len` bytes at `vaddr` and sets `r0`. -/
def writes (cfg : AgaveConfig) (s : VmState) (vaddr len : UInt64) : Effects :=
  writing (image cfg s.mem vaddr len)

theorem within_write {cfg : AgaveConfig} {s s1 : VmState} {c : UInt64} {mem : GuestMem}
    {vaddr len : UInt64} (h : consumeCu s c = some s1) (hm : Rewrites s.mem mem (image cfg s.mem vaddr len)) :
    Within (writes cfg s vaddr len) s ({ s1 with mem }.setReg 0 0) := by
  obtain ⟨h1, -, h3⟩ := consume_some h
  rw [h1]
  exact within_mk (set0_size _ _) (set0_other _ _) (fun n => absurd trivial n)
    (cu_le (by dsimp only; omega)) hm

/-- A charge followed by a rewrite of memory that leaves every register as it was: the first
of two writes a callee makes before it sets `r0`. -/
theorem within_mem {e : Effects} {s s1 : VmState} {c : UInt64} {mem : GuestMem}
    (h : consumeCu s c = some s1) (hm : Rewrites s.mem mem e.writes) :
    Within e s { s1 with mem } := by
  obtain ⟨h1, -, h3⟩ := consume_some h
  rw [h1]
  exact within_mk (regs := s.regs) rfl (fun _ _ => rfl) (fun _ => rfl)
    (cu_le (by dsimp only; omega)) hm

/-- A rewrite of memory that sets `r0` to zero and charges nothing more: the last of two writes. -/
theorem within_write_last {cfg : AgaveConfig} {s : VmState} {mem : GuestMem} {vaddr len : UInt64}
    (hm : Rewrites s.mem mem (image cfg s.mem vaddr len)) :
    Within (writes cfg s vaddr len) s ({ s with mem }.setReg 0 0) :=
  within_mk (set0_size _ _) (set0_other _ _) (fun n => absurd trivial n) (cu_le (Int.le_refl _)) hm

/-- Fill result: the located bytes all equal the fill byte. -/
theorem fill_rewrites {cfg : AgaveConfig} {m m' : GuestMem} {vaddr len : UInt64} {val : UInt8}
    (h : fillGuestSlice cfg m vaddr len val = some m') :
    Rewrites m m' (image cfg m vaddr len) ∧ (len ≠ 0 → ∃ rid off, locateWrite cfg m vaddr len = some (rid, off) ∧
      ∀ j < len.toNat, (rid.region m').data.get! (off + j) = val) := by
  by_cases hz : len = 0
  · subst hz
    unfold fillGuestSlice at h
    cases h
    exact ⟨Rewrites.refl _ _, fun h => absurd rfl h⟩
  obtain ⟨rid, off, hl, -, rfl⟩ := fill_spec hz h
  have hfit := (locate_some hl).1
  refine ⟨rewrites_located hl hz _ (fillBytes_size ..) (fun i hi => ?_), fun _ => ⟨rid, off, hl, ?_⟩⟩
  · rw [fill_get!, ite_eq_right (fun h => hi h.1)]
  · intro j hj
    rw [region_setSlice (off := off) (by omega), fill_get!, ite_eq_left ⟨⟨by omega, by omega⟩, by omega⟩]

/-- Copy result: the located bytes equal the given source bytes. -/
theorem blit_rewrites {cfg : AgaveConfig} {m m' : GuestMem} {vaddr len : UInt64} {src : ByteArray}
    {srcOff : Nat} (hs : len ≠ 0 → srcOff + len.toNat ≤ src.size)
    (h : blitGuestSliceFrom cfg m vaddr src srcOff len = some m') :
    Rewrites m m' (image cfg m vaddr len) ∧ (len ≠ 0 → ∃ rid off, locateWrite cfg m vaddr len = some (rid, off) ∧
      ∀ j < len.toNat, (rid.region m').data.get! (off + j) = src.get! (srcOff + j)) := by
  by_cases hz : len = 0
  · subst hz
    unfold blitGuestSliceFrom at h
    cases h
    exact ⟨Rewrites.refl _ _, fun h => absurd rfl h⟩
  obtain ⟨rid, off, hl, -, rfl⟩ := blit_spec hz h
  have hfit := (locate_some hl).1
  refine ⟨rewrites_located hl hz _ (blitBytesSlice_size ..) (fun i hi => ?_),
    fun _ => ⟨rid, off, hl, ?_⟩⟩
  · rw [blit_get! _ _ _ _ _ (hs hz) hfit, ite_eq_right hi]
  · intro j hj
    rw [region_setSlice (off := off) (by omega), blit_get! _ _ _ _ _ (hs hz) hfit, ite_eq_left ⟨by omega, by omega⟩]
    congr 2
    omega

def memCost (s : VmState) : UInt64 := memOpCuCost (s.getReg 3)

/-- `sol_memset_(dst = r1, byte = r2, n = r3)`. -/
def SetOk (cfg : AgaveConfig) (s t : VmState) : Prop :=
  t = { s with regs := s.regs.set! 0 0, cu := t.cu, mem := t.mem } ∧
    t.cu.toInt = s.cu.toInt - (memCost s).toNat ∧
    (s.getReg 3 ≠ 0 → ∃ rid off, locateWrite cfg s.mem (s.getReg 1) (s.getReg 3) = some (rid, off) ∧
      ∀ j < (s.getReg 3).toNat, (rid.region t.mem).data.get! (off + j) = (s.getReg 2).toUInt8)

private theorem builtin_memset (c : SyscallCfg) (s : VmState) :
    solanaBuiltinSyscallHandler c SYS_SOL_MEMSET s =
    match consumeCu s (memCost s) with
    | none => .halt .outOfCompute { s with cu := -1 }
    | some s1 =>
      match fillGuestSlice c.vm s1.mem (s.getReg 1) (s.getReg 3) (s.getReg 2).toUInt8 with
      | none => .halt .accessViolation s1
      | some mem' => .cont ({ s1 with mem := mem' }.setReg 0 0) := rfl

theorem memset_meets (c : SyscallCfg) : Meets (solanaBuiltinSyscallHandler c) SYS_SOL_MEMSET Clean
    (fun s => writes c.vm s (s.getReg 1) (s.getReg 3)) (SetOk c.vm) := by
  refine ⟨fun s hc => ?_, fun s t _ h => ?_⟩
  · rw [builtin_memset]
    cases h1 : consumeCu s (memCost s) with
    | none => exact within_exhaust hc
    | some s1 =>
      have hm : s1.mem = s.mem := by rw [(consume_some h1).1]
      dsimp only
      cases h2 : fillGuestSlice c.vm s1.mem (s.getReg 1) (s.getReg 3) (s.getReg 2).toUInt8 with
      | none => exact within_charge h1
      | some mem' => rw [hm] at h2; exact within_write h1 (fill_rewrites h2).1
  · rw [builtin_memset] at h
    cases h1 : consumeCu s (memCost s) with
    | none => rw [h1] at h; cases h
    | some s1 =>
      rw [h1] at h
      obtain ⟨e1, -, e3⟩ := consume_some h1
      have hm : s1.mem = s.mem := by rw [e1]
      dsimp only at h
      cases h2 : fillGuestSlice c.vm s1.mem (s.getReg 1) (s.getReg 3) (s.getReg 2).toUInt8 with
      | none => rw [h2] at h; cases h
      | some mem' =>
        rw [h2] at h
        cases h
        rw [hm] at h2
        exact ⟨by rw [e1]; rfl, e3, (fill_rewrites h2).2⟩

/-- `sol_memcpy_(dst = r1, src = r2, n = r3)`: nonoverlapping, and the
destination bytes equal the source bytes of the pre-state. -/
def CopyOk (cfg : AgaveConfig) (s t : VmState) : Prop :=
  t = { s with regs := s.regs.set! 0 0, cu := t.cu, mem := t.mem } ∧
    t.cu.toInt = s.cu.toInt - (memCost s).toNat ∧
    (s.getReg 3 ≠ 0 → s.getReg 3 ≤ absDiffU64 (s.getReg 1) (s.getReg 2) ∧
      ∃ buf o rid off, resolveReadSlice cfg s.mem (s.getReg 2) (s.getReg 3) = some (buf, o) ∧
        locateWrite cfg s.mem (s.getReg 1) (s.getReg 3) = some (rid, off) ∧
        ∀ j < (s.getReg 3).toNat, (rid.region t.mem).data.get! (off + j) = buf.get! (o + j))

/-- `sol_memmove_`: the same as `CopyOk` without the overlap requirement. -/
def MoveOk (cfg : AgaveConfig) (s t : VmState) : Prop :=
  t = { s with regs := s.regs.set! 0 0, cu := t.cu, mem := t.mem } ∧
    t.cu.toInt = s.cu.toInt - (memCost s).toNat ∧
    (s.getReg 3 ≠ 0 →
      ∃ buf o rid off, resolveReadSlice cfg s.mem (s.getReg 2) (s.getReg 3) = some (buf, o) ∧
        locateWrite cfg s.mem (s.getReg 1) (s.getReg 3) = some (rid, off) ∧
        ∀ j < (s.getReg 3).toNat, (rid.region t.mem).data.get! (off + j) = buf.get! (o + j))

private def copyTail (cfg : AgaveConfig) (s s1 : VmState) : StepOutcome :=
  match resolveReadSlice cfg s1.mem (s.getReg 2) (s.getReg 3) with
  | none => .halt .accessViolation s1
  | some (srcBuf, srcOff) =>
    match blitGuestSliceFrom cfg s1.mem (s.getReg 1) srcBuf srcOff (s.getReg 3) with
    | none => .halt .accessViolation s1
    | some mem' => .cont ({ s1 with mem := mem' }.setReg 0 0)

private theorem builtin_memcpy (c : SyscallCfg) (s : VmState) :
    solanaBuiltinSyscallHandler c SYS_SOL_MEMCPY s =
    match consumeCu s (memCost s) with
    | none => .halt .outOfCompute { s with cu := -1 }
    | some s1 =>
      if s.getReg 3 > 0 && absDiffU64 (s.getReg 1) (s.getReg 2) < s.getReg 3 then
        .halt .syscallAbort s1
      else copyTail c.vm s s1 := rfl

private theorem builtin_memmove (c : SyscallCfg) (s : VmState) :
    solanaBuiltinSyscallHandler c SYS_SOL_MEMMOVE s =
    match consumeCu s (memCost s) with
    | none => .halt .outOfCompute { s with cu := -1 }
    | some s1 => copyTail c.vm s s1 := rfl

private theorem copyTail_within {cfg : AgaveConfig} {s s1 : VmState} (h1 : consumeCu s (memCost s) = some s1) :
    Within (writes cfg s (s.getReg 1) (s.getReg 3)) s (after (copyTail cfg s s1)) := by
  have hm : s1.mem = s.mem := by rw [(consume_some h1).1]
  unfold copyTail
  cases h2 : resolveReadSlice cfg s1.mem (s.getReg 2) (s.getReg 3) with
  | none => exact within_charge h1
  | some x =>
    obtain ⟨buf, o⟩ := x
    dsimp only
    cases h3 : blitGuestSliceFrom cfg s1.mem (s.getReg 1) buf o (s.getReg 3) with
    | none => exact within_charge h1
    | some mem' =>
      rw [hm] at h2 h3
      exact within_write h1 (blit_rewrites (fun hz => resolve_fit hz h2) h3).1

private theorem copyTail_ok {cfg : AgaveConfig} {s s1 t : VmState} (h1 : consumeCu s (memCost s) = some s1)
    (h : copyTail cfg s s1 = .cont t) :
    t = { s with regs := s.regs.set! 0 0, cu := t.cu, mem := t.mem } ∧
    t.cu.toInt = s.cu.toInt - (memCost s).toNat ∧
    (s.getReg 3 ≠ 0 →
      ∃ buf o rid off, resolveReadSlice cfg s.mem (s.getReg 2) (s.getReg 3) = some (buf, o) ∧
        locateWrite cfg s.mem (s.getReg 1) (s.getReg 3) = some (rid, off) ∧
        ∀ j < (s.getReg 3).toNat, (rid.region t.mem).data.get! (off + j) = buf.get! (o + j)) := by
  obtain ⟨e1, -, e3⟩ := consume_some h1
  have hm : s1.mem = s.mem := by rw [e1]
  unfold copyTail at h
  cases h2 : resolveReadSlice cfg s1.mem (s.getReg 2) (s.getReg 3) with
  | none => rw [h2] at h; cases h
  | some x =>
    obtain ⟨buf, o⟩ := x
    rw [h2] at h
    dsimp only at h
    cases h3 : blitGuestSliceFrom cfg s1.mem (s.getReg 1) buf o (s.getReg 3) with
    | none => rw [h3] at h; cases h
    | some mem' =>
      rw [h3] at h
      cases h
      rw [hm] at h2 h3
      refine ⟨by rw [e1]; rfl, e3, fun hz => ?_⟩
      obtain ⟨rid, off, hl, hc⟩ := (blit_rewrites (fun hz => resolve_fit hz h2) h3).2 hz
      exact ⟨buf, o, rid, off, h2, hl, hc⟩

theorem memcpy_meets (c : SyscallCfg) : Meets (solanaBuiltinSyscallHandler c) SYS_SOL_MEMCPY Clean
    (fun s => writes c.vm s (s.getReg 1) (s.getReg 3)) (CopyOk c.vm) := by
  refine ⟨fun s hc => ?_, fun s t _ h => ?_⟩
  · rw [builtin_memcpy]
    cases h1 : consumeCu s (memCost s) with
    | none => exact within_exhaust hc
    | some s1 =>
      dsimp only
      split
      · exact within_charge h1
      · exact copyTail_within h1
  · rw [builtin_memcpy] at h
    cases h1 : consumeCu s (memCost s) with
    | none => rw [h1] at h; cases h
    | some s1 =>
      rw [h1] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hov
        obtain ⟨a, b, c⟩ := copyTail_ok h1 h
        refine ⟨a, b, fun hz => ⟨?_, c hz⟩⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hov
        have hp : s.getReg 3 > 0 := by
          show 0 < s.getReg 3
          rw [UInt64.lt_iff_toNat_lt]
          have : (s.getReg 3).toNat ≠ 0 := fun h0 => hz (UInt64.toNat_inj.mp h0)
          simp only [UInt64.toNat_zero] at this ⊢
          omega
        exact UInt64.not_lt.mp (hov hp)

theorem memmove_meets (c : SyscallCfg) : Meets (solanaBuiltinSyscallHandler c) SYS_SOL_MEMMOVE Clean
    (fun s => writes c.vm s (s.getReg 1) (s.getReg 3)) (MoveOk c.vm) := by
  refine ⟨fun s hc => ?_, fun s t _ h => ?_⟩
  · rw [builtin_memmove]
    cases h1 : consumeCu s (memCost s) with
    | none => exact within_exhaust hc
    | some s1 => exact copyTail_within h1
  · rw [builtin_memmove] at h
    cases h1 : consumeCu s (memCost s) with
    | none => rw [h1] at h; cases h
    | some s1 => rw [h1] at h; exact copyTail_ok h1 h

/-- `sol_memcmp_(a = r1, b = r2, n = r3, out = r4)`: the four bytes at `out`
receive the first signed byte difference, little-endian, and `out` passed the
runtime's alignment check. -/
def CmpOk (c : SyscallCfg) (s t : VmState) : Prop :=
  t = { s with regs := s.regs.set! 0 0, cu := t.cu, mem := t.mem } ∧
    t.cu.toInt = s.cu.toInt - (memCost s).toNat ∧
    hostAligned c s.mem (s.getReg 4) 4 4 = true ∧
    ∃ b1 o1 b2 o2 rid off,
      resolveReadSlice c.vm s.mem (s.getReg 1) (s.getReg 3) = some (b1, o1) ∧
      resolveReadSlice c.vm s.mem (s.getReg 2) (s.getReg 3) = some (b2, o2) ∧
      locateWrite c.vm s.mem (s.getReg 4) 4 = some (rid, off) ∧
      ∀ j < 4, (rid.region t.mem).data.get! (off + j) =
        (le32Bytes (compareBytesDiffAt b1 o1 b2 o2 (s.getReg 3).toNat).toUInt32).get! j

private def cmpTail (c : SyscallCfg) (s s1 : VmState) : StepOutcome :=
  match resolveReadSlice c.vm s1.mem (s.getReg 1) (s.getReg 3) with
  | none => .halt .accessViolation s1
  | some (b1, off1) =>
    match resolveReadSlice c.vm s1.mem (s.getReg 2) (s.getReg 3) with
    | none => .halt .accessViolation s1
    | some (b2, off2) =>
      let diff := compareBytesDiffAt b1 off1 b2 off2 (s.getReg 3).toNat
      match writeGuestSlice c.vm s1.mem (s.getReg 4) (le32Bytes diff.toUInt32) with
      | none => .halt .accessViolation s1
      | some mem' =>
        if !hostAligned c s1.mem (s.getReg 4) 4 4 then .halt .syscallAbort s1
        else .cont ({ s1 with mem := mem' }.setReg 0 0)

private theorem builtin_memcmp (c : SyscallCfg) (s : VmState) :
    solanaBuiltinSyscallHandler c SYS_SOL_MEMCMP s =
    match consumeCu s (memCost s) with
    | none => .halt .outOfCompute { s with cu := -1 }
    | some s1 => cmpTail c s s1 := rfl

theorem le32Bytes_size (v : UInt32) : (le32Bytes v).size = 4 := rfl

theorem writeGuestSlice_le32 (cfg : AgaveConfig) (m : GuestMem) (vaddr : UInt64) (v : UInt32) :
    writeGuestSlice cfg m vaddr (le32Bytes v) = blitGuestSliceFrom cfg m vaddr (le32Bytes v) 0 4 := by
  unfold writeGuestSlice
  rw [le32Bytes_size]
  rfl

theorem memcmp_meets (c : SyscallCfg) : Meets (solanaBuiltinSyscallHandler c) SYS_SOL_MEMCMP Clean
    (fun s => writes c.vm s (s.getReg 4) 4) (CmpOk c) := by
  have hsrc : ∀ v : UInt32, (4 : UInt64) ≠ 0 → 0 + (4 : UInt64).toNat ≤ (le32Bytes v).size :=
    fun v _ => by rw [le32Bytes_size]; decide
  refine ⟨fun s hc => ?_, fun s t hc h => ?_⟩
  · rw [builtin_memcmp]
    cases h1 : consumeCu s (memCost s) with
    | none => exact within_exhaust hc
    | some s1 =>
      have hm : s1.mem = s.mem := by rw [(consume_some h1).1]
      dsimp only
      unfold cmpTail
      cases h2 : resolveReadSlice c.vm s1.mem (s.getReg 1) (s.getReg 3) with
      | none => exact within_charge h1
      | some x =>
        obtain ⟨b1, o1⟩ := x
        dsimp only
        cases h3 : resolveReadSlice c.vm s1.mem (s.getReg 2) (s.getReg 3) with
        | none => exact within_charge h1
        | some y =>
          obtain ⟨b2, o2⟩ := y
          dsimp only
          split
          · exact within_charge h1
          · rename_i mem' h4
            split
            · exact within_charge h1
            · rw [hm, writeGuestSlice_le32] at h4
              exact within_write h1 (blit_rewrites (hsrc _) h4).1
  · rw [builtin_memcmp] at h
    cases h1 : consumeCu s (memCost s) with
    | none => rw [h1] at h; cases h
    | some s1 =>
      rw [h1] at h
      obtain ⟨e1, -, e3⟩ := consume_some h1
      have hm : s1.mem = s.mem := by rw [e1]
      dsimp only at h
      unfold cmpTail at h
      cases h2 : resolveReadSlice c.vm s1.mem (s.getReg 1) (s.getReg 3) with
      | none => rw [h2] at h; cases h
      | some x =>
        obtain ⟨b1, o1⟩ := x
        rw [h2] at h
        dsimp only at h
        cases h3 : resolveReadSlice c.vm s1.mem (s.getReg 2) (s.getReg 3) with
        | none => rw [h3] at h; cases h
        | some y =>
          obtain ⟨b2, o2⟩ := y
          rw [h3] at h
          dsimp only at h
          split at h
          · cases h
          · rename_i mem' h4
            split at h
            · cases h
            · rename_i hal
              cases h
              rw [hm] at h2 h3 h4 hal
              rw [writeGuestSlice_le32] at h4
              obtain ⟨rid, off, hl, hd⟩ := (blit_rewrites (hsrc _) h4).2 (by decide)
              exact ⟨by rw [e1]; rfl, e3, by simpa using hal, b1, o1, b2, o2, rid, off, h2, h3, hl,
                fun j hj => by simpa [VmState.setReg] using hd j hj⟩

/-! ## Cross-program invocation -/

abbrev invokeRust : UInt32 := 0xd7449092
abbrev invokeC : UInt32 := 0xa22b9c85

theorem invoke_hashes :
    invokeRust = ElfReloc.murmur3_32_str "sol_invoke_signed_rust" ∧
    invokeC = ElfReloc.murmur3_32_str "sol_invoke_signed_c" := by
  decide +kernel

/-- What a CPI callee may do: replace any byte of `W`, set `r0` and the
return data, and spend CU. `W` must contain every writable alias. -/
def cpi (W : Footprint) : Effects := { writes := W, result := True, returns := True }

/-- A CPI contract over an arbitrary callee. The CPI runtime's checks and
the callee's program are not modeled; only their effect on this machine. -/
def CpiContract (sys : SyscallHandler) (hash : UInt32) (W : VmState → Footprint) : Prop :=
  Meets sys hash Clean (fun s => cpi (W s)) (fun _ _ => True)

/-- trjitt's built-in handler implements no CPI: both entry points abort
without effects, so it meets every CPI contract and never continues. -/
theorem builtin_invoke (c : SyscallCfg) (s : VmState) :
    solanaBuiltinSyscallHandler c invokeRust s = .halt .syscallAbort s ∧
    solanaBuiltinSyscallHandler c invokeC s = .halt .syscallAbort s := by
  constructor <;>
  · simp only [solanaBuiltinSyscallHandler, handleMainnetSyscall, handleSysvarSyscall]
    rfl

theorem builtin_cpi (c : SyscallCfg) (W : VmState → Footprint) :
    CpiContract (solanaBuiltinSyscallHandler c) invokeRust W ∧
    CpiContract (solanaBuiltinSyscallHandler c) invokeC W := by
  have hr := fun s => (builtin_invoke c s).1
  have hc := fun s => (builtin_invoke c s).2
  constructor <;> refine ⟨fun s _ => ?_, fun s t _ h => ?_⟩
  · rw [hr]; exact within_cu (Int64.le_refl _)
  · rw [hr] at h; cases h
  · rw [hc]; exact within_cu (Int64.le_refl _)
  · rw [hc] at h; cases h

#trjitt_verify_axioms log_meets
#trjitt_verify_axioms memset_meets
#trjitt_verify_axioms memcpy_meets
#trjitt_verify_axioms memmove_meets
#trjitt_verify_axioms memcmp_meets
#trjitt_verify_axioms builtin_cpi
end Trjitt.Decompile.Contract
