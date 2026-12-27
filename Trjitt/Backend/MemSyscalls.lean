-- SPDX-License-Identifier: Apache-2.0
import Trjitt.SvmSyscalls
import Trjitt.Backend.BackwardBuf
import Trjitt.Ir.ByteFrame

/-!
# What the built-in handler answers to a memory system call

`copy_answer`, `fill_answer`, `compare_answer`: a call at the base charge whose slices the handler finds goes on with `r0 = 0`, 10
units less and the new bytes in place. Both backends answer such calls in machine code and end with these theorems.
-/

namespace Trjitt.Backend.MemSyscalls

open BitVec Trjitt.Sbpf Trjitt.Ir Trjitt.SvmSyscalls
open Trjitt.Backend.BackwardBuf (copySlice_inPlace_get!_mid copySlice_inPlace_get!_left copySlice_inPlace_get!_right)

abbrev Byte := BitVec 8

/-- The hashes a routine in the image may answer. -/
def memHashes : List UInt32 := [SYS_SOL_MEMCPY, SYS_SOL_MEMCMP, SYS_SOL_MEMSET, SYS_SOL_MEMMOVE]

/-- Where the built-in handler goes on after a memory system call, this one goes on in the same way. What it does where the built-in one
    stops is its own affair: a host may make an account longer when a call writes past its end. -/
def AnswersMem (sys : SyscallHandler) (cfg : AgaveConfig) : Prop :=
  ∃ c : SyscallCfg, c.vm = cfg ∧ ∀ hash ∈ memHashes, ∀ vm vm', solanaBuiltinSyscallHandler c hash vm = .cont vm' → sys hash vm = .cont vm'

/-- The handler answers them as the built-in one does for a guest without stack-frame gaps. -/
def BuiltinMem (sys : SyscallHandler) : Prop := ∃ cfg : AgaveConfig, cfg.enableStackFrameGaps = false ∧ AnswersMem sys cfg

/-- Reflexivity of `AnswersMem` for the chosen configuration. The separate `BuiltinMem`
    condition requires disabled stack-frame gaps. See `copy_answer`, `fill_answer` and
    `compare_answer` for conditions ensuring a successful call. -/
theorem builtin_answers (c : SyscallCfg) : AnswersMem (solanaBuiltinSyscallHandler c) c.vm := ⟨c, rfl, fun _ _ _ _ h => h⟩

/-- What a compare of `n` bytes gives. -/
def Diff (a b : Nat → Byte) (n : Nat) (r : BitVec 32) : Prop :=
  ((∀ i, i < n → a i = b i) ∧ r = 0) ∨
    ∃ i, i < n ∧ (∀ j, j < i → a j = b j) ∧ a i ≠ b i ∧ r = (a i).setWidth 32 - (b i).setWidth 32

/-! ## Byte arrays -/

theorem blit_size {dst src : ByteArray} {o so n : Nat} : (blitBytesSlice dst o src so n).size = dst.size := blitBytesSlice_size _ _ _ _ _

theorem blit_eq {dst src : ByteArray} {o so n : Nat} (h1 : so + n ≤ src.size) (h2 : o + n ≤ dst.size) :
    blitBytesSlice dst o src so n = src.copySlice so dst o n false := by
  unfold blitBytesSlice; simp [h1, h2]

theorem blit_in {dst src : ByteArray} {o so n i : Nat} (h1 : so + n ≤ src.size) (h2 : o + n ≤ dst.size) (hi : i < n) :
    (blitBytesSlice dst o src so n).get! (o + i) = src.get! (so + i) := by
  rw [blit_eq h1 h2]; exact copySlice_inPlace_get!_mid _ _ _ _ _ _ _ h1 h2 hi

theorem blit_out {dst src : ByteArray} {o so n j : Nat} (h1 : so + n ≤ src.size) (h2 : o + n ≤ dst.size) (hj : j < dst.size)
    (h : j < o ∨ o + n ≤ j) : (blitBytesSlice dst o src so n).get! j = dst.get! j := by
  rw [blit_eq h1 h2]
  rcases h with h | h
  · exact copySlice_inPlace_get!_left _ _ _ _ _ _ _ h1 h2 h
  · exact copySlice_inPlace_get!_right _ _ _ _ _ _ _ h1 h2 h hj

theorem fill_go (o : Nat) (v : UInt8) : ∀ (k : Nat) (acc : ByteArray) (j : Nat), o + k ≤ acc.size →
    (fillBytesSpec.go o v k acc).get! j = if o ≤ j ∧ j < o + k then v else acc.get! j := by
  intro k
  induction k with
  | zero => intro acc j _; rw [fillBytesSpec.go, ite_eq_right (by omega)]
  | succ k ih =>
    intro acc j h
    rw [fillBytesSpec.go, ih _ _ (by rw [ByteArray.size_set!]; omega)]
    by_cases hj : j = o + k
    · subst hj
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact Trjitt.Ir.byteArray_get!_set!_self_pb _ _ _ (by omega)
    · rw [Trjitt.Ir.byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm hj)]
      by_cases h1 : o ≤ j ∧ j < o + k
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]

theorem fill_get {b : ByteArray} {o n j : Nat} {v : UInt8} (h : o + n ≤ b.size) :
    (fillBytes b o n v).get! j = if o ≤ j ∧ j < o + n then v else b.get! j := fill_go o v n b j h

/-! ## The compare -/

theorem cmp_go_eq (b1 b2 : ByteArray) : ∀ (n i1 i2 : Nat), (∀ j, j < n → b1.get! (i1 + j) = b2.get! (i2 + j)) →
    compareBytesDiffAt.go b1 b2 i1 i2 n = 0 := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i1 i2 h
    have h0 := h 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at h0
    unfold compareBytesDiffAt.go
    simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact ih _ _ fun j hj => by have := h (j + 1) (by omega); rwa [show i1 + 1 + j = i1 + (j + 1) by omega, show i2 + 1 + j = i2 + (j + 1) by omega]

theorem cmp_go_ne (b1 b2 : ByteArray) : ∀ (i n i1 i2 : Nat), i < n → (∀ j, j < i → b1.get! (i1 + j) = b2.get! (i2 + j)) →
    b1.get! (i1 + i) ≠ b2.get! (i2 + i) →
    compareBytesDiffAt.go b1 b2 i1 i2 n = Int32.ofUInt32 ((b1.get! (i1 + i)).toUInt32 - (b2.get! (i2 + i)).toUInt32) := by
  intro i
  induction i with
  | zero =>
    intro n i1 i2 hi _ hne
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_zero, Nat.add_zero] at hne ⊢
    unfold compareBytesDiffAt.go
    simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte, Nat.add_zero]
  | succ i ih =>
    intro n i1 i2 hi h hne
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h0 := h 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at h0
    unfold compareBytesDiffAt.go
    simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [ih n (i1 + 1) (i2 + 1) (by omega) (fun j hj => by have := h (j + 1) (by omega); rwa [show i1 + 1 + j = i1 + (j + 1) by omega, show i2 + 1 + j = i2 + (j + 1) by omega])
      (by rwa [show i1 + 1 + i = i1 + (i + 1) by omega, show i2 + 1 + i = i2 + (i + 1) by omega]),
      show i1 + 1 + i = i1 + (i + 1) by omega, show i2 + 1 + i = i2 + (i + 1) by omega]

theorem diff_is {a b : Nat → Byte} {b1 b2 : ByteArray} {o1 o2 n : Nat} {r : BitVec 32} (h : Diff a b n r)
    (ha : ∀ i, i < n → a i = (b1.get! (o1 + i)).toBitVec) (hb : ∀ i, i < n → b i = (b2.get! (o2 + i)).toBitVec) :
    (compareBytesDiffAt b1 o1 b2 o2 n).toUInt32.toBitVec = r := by
  have inj : ∀ {x y : UInt8}, x.toBitVec = y.toBitVec ↔ x = y := fun {x y} => ⟨fun h => UInt8.eq_of_toBitVec_eq h, fun h => by rw [h]⟩
  rcases h with ⟨q, rfl⟩ | ⟨i, hi, q, hne, rfl⟩
  · unfold compareBytesDiffAt
    rw [cmp_go_eq _ _ _ _ _ fun j hj => inj.mp (by rw [← ha j hj, ← hb j hj]; exact q j hj)]
    rfl
  · unfold compareBytesDiffAt
    rw [cmp_go_ne _ _ i _ _ _ hi (fun j hj => inj.mp (by rw [← ha j (by omega), ← hb j (by omega)]; exact q j hj))
      (fun e => hne (by rw [ha i hi, hb i hi, e]))]
    rw [ha i hi, hb i hi]
    rfl

theorem le32_get (v : UInt32) {i : Nat} (hi : i < 4) : ((le32Bytes v).get! i).toBitVec = (v.toBitVec >>> (8 * i)).setWidth 8 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-! ## Offsets -/

section
variable {cfg : AgaveConfig} {va len : UInt64}

theorem offset_hit {r : MemRegion} (h1 : r.vaddr.toNat ≤ va.toNat) (h2 : va.toNat - r.vaddr.toNat + len.toNat ≤ r.data.size) :
    r.offsetOf va len = some (va.toNat - r.vaddr.toNat) := by
  have hge : va ≥ r.vaddr := UInt64.le_iff_toNat_le.mpr h1
  have hs := UInt64.toNat_sub_of_le va r.vaddr hge
  unfold MemRegion.offsetOf
  simp only [hge, ↓reduceIte, hs, h2]

theorem slice_flat (hg : cfg.enableStackFrameGaps = false) (r : MemRegion) : r.sliceOffset cfg va len = r.offsetOf va len := by
  unfold MemRegion.sliceOffset; simp [hg]

end

/-! ## The handler -/

section
variable {c : SyscallCfg} {vm : VmState} {n : Nat}

/-- The guest state after an answered call. -/
def answer (vm : VmState) (m : GuestMem) : VmState := { vm with cu := vm.cu - 10, mem := m }.setReg 0 0

theorem units_ok (hcu : 0 ≤ vm.cu.toInt) (h10 : 10 ≤ vm.cu.toUInt64.toNat) {l : UInt64} (hl : l.toNat < 2750) :
    consumeCu vm (memOpCuCost l) = some { vm with cu := vm.cu - 10 } := by
  have hc : memOpCuCost l = 10 := by
    unfold memOpCuCost
    have h : (l / 250).toNat ≤ 10 := by
      rw [UInt64.toNat_div]
      show l.toNat / 250 ≤ 10
      omega
    dsimp only
    split
    · rename_i h'
      rw [ge_iff_le, UInt64.le_iff_toNat_le] at h'
      exact UInt64.toNat_inj.mp (Nat.le_antisymm h h')
    · rfl
  have h1 : ¬ (vm.cu < 0) := by rw [Int64.lt_iff_toInt_lt]; show ¬ vm.cu.toInt < 0; omega
  have h2 : ¬ ((10 : UInt64) > vm.cu.toUInt64) := by rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; show ¬ _ < 10; omega
  unfold consumeCu
  simp only [hc, h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem not_zero {l : UInt64} (hn : l.toNat = n) (h0 : 0 < n) : (l == 0) = false := by
  rw [beq_eq_false_iff_ne]; intro e; rw [e] at hn; simp at hn; omega

/-- A slice that is found and may be written takes the new bytes. -/
theorem blit_found {cfg : AgaveConfig} {m : GuestMem} {va l : UInt64} {buf : ByteArray} {so off : Nat} {d : SliceDst} (hn : l.toNat = n) (h0 : 0 < n)
    (W : locateWrite cfg m va l = some (d, off)) (hw : (d.region m).writable = true) :
    blitGuestSliceFrom cfg m va buf so l = some (m.setSlice d (blitBytesSlice (d.region m).data off buf so n)) := by
  unfold blitGuestSliceFrom
  rw [not_zero hn h0, W]
  simp only [Bool.false_eq_true, ↓reduceIte, hw, hn]

/-- **`sol_memcpy_` and `sol_memmove_`.** -/
theorem copy_answer {hash : UInt32} (hh : hash = SYS_SOL_MEMCPY ∨ hash = SYS_SOL_MEMMOVE) (hcu : 0 ≤ vm.cu.toInt) (h10 : 10 ≤ vm.cu.toUInt64.toNat)
    (hn : (vm.getReg 3).toNat = n) (h0 : 0 < n) (hlt : n < 2750) (hap : hash = SYS_SOL_MEMCPY → ¬ absDiffU64 (vm.getReg 1) (vm.getReg 2) < vm.getReg 3)
    {buf : ByteArray} {so off : Nat} {d : SliceDst} (R : resolveReadSlice c.vm vm.mem (vm.getReg 2) (vm.getReg 3) = some (buf, so))
    (W : locateWrite c.vm vm.mem (vm.getReg 1) (vm.getReg 3) = some (d, off)) (hw : (d.region vm.mem).writable = true) :
    solanaBuiltinSyscallHandler c hash vm = .cont (answer vm (vm.mem.setSlice d (blitBytesSlice (d.region vm.mem).data off buf so n))) := by
  have hu := units_ok (vm := vm) hcu h10 (by rw [hn]; exact hlt)
  have hb := blit_found (buf := buf) (so := so) hn h0 W hw
  rcases hh with rfl | rfl
  · simp only [solanaBuiltinSyscallHandler, show (SYS_SOL_MEMCPY == SYS_ABORT) = false by decide, show (SYS_SOL_MEMCPY == SYS_SOL_PANIC) = false by decide,
      show (SYS_SOL_MEMCPY == SYS_SOL_LOG) = false by decide, show (SYS_SOL_MEMCPY == SYS_SOL_LOG_64) = false by decide,
      show (SYS_SOL_MEMCPY == SYS_SOL_LOG_COMPUTE_UNITS) = false by decide, BEq.rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hu, hap rfl, decide_false, Bool.and_false, R, hb]
    rfl
  · simp only [solanaBuiltinSyscallHandler, show (SYS_SOL_MEMMOVE == SYS_ABORT) = false by decide, show (SYS_SOL_MEMMOVE == SYS_SOL_PANIC) = false by decide,
      show (SYS_SOL_MEMMOVE == SYS_SOL_LOG) = false by decide, show (SYS_SOL_MEMMOVE == SYS_SOL_LOG_64) = false by decide, show (SYS_SOL_MEMMOVE == SYS_SOL_MEMCPY) = false by decide,
      show (SYS_SOL_MEMMOVE == SYS_SOL_LOG_COMPUTE_UNITS) = false by decide, BEq.rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hu, R, hb]
    rfl

/-- **`sol_memset_`.** -/
theorem fill_answer (hcu : 0 ≤ vm.cu.toInt) (h10 : 10 ≤ vm.cu.toUInt64.toNat) (hn : (vm.getReg 3).toNat = n) (h0 : 0 < n) (hlt : n < 2750) {off : Nat} {d : SliceDst}
    (W : locateWrite c.vm vm.mem (vm.getReg 1) (vm.getReg 3) = some (d, off)) (hw : (d.region vm.mem).writable = true) :
    solanaBuiltinSyscallHandler c SYS_SOL_MEMSET vm = .cont (answer vm (vm.mem.setSlice d (fillBytes (d.region vm.mem).data off n (vm.getReg 2).toUInt8))) := by
  have hu := units_ok (vm := vm) hcu h10 (by rw [hn]; exact hlt)
  have hb : fillGuestSlice c.vm vm.mem (vm.getReg 1) (vm.getReg 3) (vm.getReg 2).toUInt8 =
      some (vm.mem.setSlice d (fillBytes (d.region vm.mem).data off n (vm.getReg 2).toUInt8)) := by
    unfold fillGuestSlice
    rw [not_zero hn h0, W]
    simp only [Bool.false_eq_true, ↓reduceIte, hw, hn]
  simp only [solanaBuiltinSyscallHandler, show (SYS_SOL_MEMSET == SYS_ABORT) = false by decide, show (SYS_SOL_MEMSET == SYS_SOL_PANIC) = false by decide,
    show (SYS_SOL_MEMSET == SYS_SOL_LOG) = false by decide, show (SYS_SOL_MEMSET == SYS_SOL_LOG_64) = false by decide, show (SYS_SOL_MEMSET == SYS_SOL_MEMCPY) = false by decide,
    show (SYS_SOL_MEMSET == SYS_SOL_MEMMOVE) = false by decide,
    show (SYS_SOL_MEMSET == SYS_SOL_LOG_COMPUTE_UNITS) = false by decide, BEq.rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hu, hb]
  rfl

/-- **`sol_memcmp_`** with the result on the stack, at a multiple of four. -/
theorem compare_answer (hg : c.vm.enableStackFrameGaps = false) (hcu : 0 ≤ vm.cu.toInt) (h10 : 10 ≤ vm.cu.toUInt64.toNat) (hn : (vm.getReg 3).toNat = n) (hlt : n < 2750)
    {b1 b2 : ByteArray} {o1 o2 off : Nat} {d : SliceDst} (R1 : resolveReadSlice c.vm vm.mem (vm.getReg 1) (vm.getReg 3) = some (b1, o1))
    (R2 : resolveReadSlice c.vm vm.mem (vm.getReg 2) (vm.getReg 3) = some (b2, o2)) (W : locateWrite c.vm vm.mem (vm.getReg 4) 4 = some (d, off))
    (hw : (d.region vm.mem).writable = true) (hsv : vm.mem.stack.vaddr.toNat = 2 * 2 ^ 32) (h2 : 2 * 2 ^ 32 ≤ (vm.getReg 4).toNat)
    (hin : (vm.getReg 4).toNat - 2 * 2 ^ 32 + 4 ≤ vm.mem.stack.data.size) (h4 : (vm.getReg 4).toNat % 4 = 0) :
    solanaBuiltinSyscallHandler c SYS_SOL_MEMCMP vm =
      .cont (answer vm (vm.mem.setSlice d (blitBytesSlice (d.region vm.mem).data off (le32Bytes (compareBytesDiffAt b1 o1 b2 o2 n).toUInt32) 0 4))) := by
  have hu := units_ok (vm := vm) hcu h10 (by rw [hn]; exact hlt)
  have hs4 : (le32Bytes (compareBytesDiffAt b1 o1 b2 o2 n).toUInt32).size = 4 := rfl
  have hb : writeGuestSlice c.vm vm.mem (vm.getReg 4) (le32Bytes (compareBytesDiffAt b1 o1 b2 o2 (vm.getReg 3).toNat).toUInt32) =
      some (vm.mem.setSlice d (blitBytesSlice (d.region vm.mem).data off (le32Bytes (compareBytesDiffAt b1 o1 b2 o2 n).toUInt32) 0 4)) := by
    rw [hn]
    unfold writeGuestSlice
    rw [hs4]
    simp only [show ((4 : Nat) == 0) = false by decide, show ¬ (4 ≥ UInt64.size) by decide, Bool.false_eq_true, ↓reduceIte]
    exact blit_found (n := 4) rfl (by decide) W hw
  have hal : hostAligned c vm.mem (vm.getReg 4) 4 4 = true := by
    unfold hostAligned hostOffset
    rw [slice_flat hg, offset_hit (r := vm.mem.stack) (len := 4) (by omega) (by show _ + 4 ≤ _; omega)]
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact .inr (by omega)
  simp only [solanaBuiltinSyscallHandler, show (SYS_SOL_MEMCMP == SYS_ABORT) = false by decide, show (SYS_SOL_MEMCMP == SYS_SOL_PANIC) = false by decide,
    show (SYS_SOL_MEMCMP == SYS_SOL_LOG) = false by decide, show (SYS_SOL_MEMCMP == SYS_SOL_LOG_64) = false by decide, show (SYS_SOL_MEMCMP == SYS_SOL_MEMCPY) = false by decide,
    show (SYS_SOL_MEMCMP == SYS_SOL_MEMMOVE) = false by decide, show (SYS_SOL_MEMCMP == SYS_SOL_MEMSET) = false by decide,
    show (SYS_SOL_MEMCMP == SYS_SOL_LOG_COMPUTE_UNITS) = false by decide, BEq.rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hu, R1, R2, hb, hal, Bool.not_true]
  rfl

end

#trjitt_verify_axioms copy_answer
#trjitt_verify_axioms fill_answer
#trjitt_verify_axioms compare_answer
#trjitt_verify_axioms diff_is

end Trjitt.Backend.MemSyscalls
