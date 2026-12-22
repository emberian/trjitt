import Trjitt.AxiomGate
import Trjitt.ElfReloc

/-!
# ELF64 sBPF relocation specification and `applyReloc` soundness

`Elf64Spec` states, over byte images, what each sBPF relocation leaves where. The theorems
below prove the relocation kernel `applyReloc` meets it: every byte outside the patched field
is unchanged, the patched field holds the value the relocation equation gives, and an
out-of-range patch changes nothing.
-/

namespace Trjitt.ElfReloc

/-! ## 1. Byte frames of the little-endian writers -/

theorem get!_eq_getElem! (b : ByteArray) (j : Nat) : b.get! j = b[j]! := by
  by_cases h : j < b.size
  · rw [getElem!_pos b j h]
    show b.data[j]! = b.data[j]
    exact getElem!_pos b.data j h
  · rw [getElem!_neg b j h]
    show b.data[j]! = default
    exact getElem!_neg b.data j h

theorem get!_set!_ne (b : ByteArray) (i j : Nat) (v : UInt8) (h : i ≠ j) :
    (b.set! i v).get! j = b.get! j := by
  rw [get!_eq_getElem!, get!_eq_getElem!]
  exact ByteArray.getElem!_set!_ne b i j v h

theorem get!_set!_self (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) :
    (b.set! i v).get! i = v := by
  rw [get!_eq_getElem!]
  exact ByteArray.getElem!_set!_self b i v h

theorem writeU32LE_get! (b : ByteArray) (off : Nat) (v : UInt32) (j : Nat)
    (h : j < off ∨ off + 4 ≤ j) : (writeU32LE b off v).get! j = b.get! j := by
  unfold writeU32LE
  dsimp only
  rw [get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega),
      get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega)]

theorem writeU64LE_get! (b : ByteArray) (off : Nat) (v : UInt64) (j : Nat)
    (h : j < off ∨ off + 8 ≤ j) : (writeU64LE b off v).get! j = b.get! j := by
  unfold writeU64LE
  dsimp only
  rw [writeU32LE_get! _ _ _ _ (by omega), writeU32LE_get! _ _ _ _ (by omega)]

theorem writeLddw64_get! (b : ByteArray) (off : Nat) (addr : UInt64) (j : Nat)
    (h : ¬ ((off + 4 ≤ j ∧ j < off + 8) ∨ (off + 12 ≤ j ∧ j < off + 16))) :
    (writeLddw64 b off addr).get! j = b.get! j := by
  unfold writeLddw64 packLddw64
  dsimp only
  rw [writeU32LE_get! _ _ _ _ (by omega), writeU32LE_get! _ _ _ _ (by omega)]

theorem readU16LE_congr {a b : ByteArray} {i : Nat}
    (h : ∀ k, k < 2 → a.get! (i + k) = b.get! (i + k)) : readU16LE a i = readU16LE b i := by
  unfold readU16LE
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1]

theorem readU32LE_congr {a b : ByteArray} {i : Nat}
    (h : ∀ k, k < 4 → a.get! (i + k) = b.get! (i + k)) : readU32LE a i = readU32LE b i := by
  unfold readU32LE
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3]

theorem readU64LE_congr {a b : ByteArray} {i : Nat}
    (h : ∀ k, k < 8 → a.get! (i + k) = b.get! (i + k)) : readU64LE a i = readU64LE b i := by
  unfold readU64LE
  rw [readU32LE_congr (a := a) (b := b) (i := i) (fun k hk => h k (by omega)),
      readU32LE_congr (a := a) (b := b) (i := i + 4) (fun k hk => by
        have := h (4 + k) (by omega)
        rwa [← Nat.add_assoc] at this)]

/-! ## 2. `Elf64Spec`: header fields, relocation records, relocation equations -/

/-- First byte position past the field patch `p` rewrites. -/
def RelocPatch.stop : RelocPatch → Nat
  | .bpf64_64 o _ | .bpf64_relativeText o => o + 16
  | .bpf64_relativeData o | .bpf64_32_internal o _ | .bpf64_32_syscall o _ => o + 8

/-- The byte positions patch `p` may write. -/
def RelocPatch.writes : RelocPatch → Nat → Prop
  | .bpf64_64 o _, j | .bpf64_relativeText o, j =>
    (o + 4 ≤ j ∧ j < o + 8) ∨ (o + 12 ≤ j ∧ j < o + 16)
  | .bpf64_relativeData o, j => o ≤ j ∧ j < o + 8
  | .bpf64_32_internal o _, j | .bpf64_32_syscall o _, j =>
    j = o + 1 ∨ (o + 4 ≤ j ∧ j < o + 8)

namespace Elf64Spec

/-- `e_ident[EI_OSABI]`. -/
def eOsabi (elf : ByteArray) : UInt8 := elf.get! 7
def eType (elf : ByteArray) : UInt16 := readU16LE elf 16
def eMachine (elf : ByteArray) : UInt16 := readU16LE elf 18
def eEntry (elf : ByteArray) : UInt64 := readU64LE elf 24
def ePhoff (elf : ByteArray) : Nat := (readU64LE elf 32).toNat
def eShoff (elf : ByteArray) : Nat := (readU64LE elf 40).toNat
def eFlags (elf : ByteArray) : UInt32 := readU32LE elf 48
def ePhentsize (elf : ByteArray) : Nat := (readU16LE elf 54).toNat
def ePhnum (elf : ByteArray) : Nat := (readU16LE elf 56).toNat
def eShentsize (elf : ByteArray) : Nat := (readU16LE elf 58).toNat
def eShnum (elf : ByteArray) : Nat := (readU16LE elf 60).toNat
def eShstrndx (elf : ByteArray) : Nat := (readU16LE elf 62).toNat

/-- The identification and machine fields every loaded image has. -/
structure HeaderOk (elf : ByteArray) : Prop where
  size : 64 ≤ elf.size
  magic : elf.get! 0 = 0x7f ∧ elf.get! 1 = 0x45 ∧ elf.get! 2 = 0x4c ∧ elf.get! 3 = 0x46
  class64 : elf.get! 4 = 2
  littleEndian : elf.get! 5 = 1
  machine : eMachine elf = 247 ∨ eMachine elf = 263
  flags : eFlags elf ≤ 3

/-- An `Elf64_Rel` entry (16 bytes at `p`). -/
structure Rel where
  rOffset : Nat
  rSym : Nat
  rType : UInt32

def Rel.read (elf : ByteArray) (p : Nat) : Rel :=
  { rOffset := (readU64LE elf p).toNat
    rSym := (readU64LE elf (p + 8) >>> 32).toNat
    rType := (readU64LE elf (p + 8) &&& 0xFFFFFFFF).toUInt32 }

/-- The fields of an `Elf64_Sym` entry (24 bytes at `symPos`) relocation reads. `isFunction`:
    `STT_FUNC` with a non-zero `st_value`. -/
structure Sym where
  stName : Nat
  isFunction : Bool
  stValue : UInt64

def Sym.read (elf : ByteArray) (symPos : Nat) : Sym :=
  { stName := (readU32LE elf symPos).toNat
    isFunction := symIsFunction elf symPos
    stValue := readU64LE elf (symPos + 8) }

/-- A region-0 address is moved into the program region at `0x1_0000_0000`. -/
def rebase (a : UInt64) : UInt64 :=
  if a < 0x100000000 then satAddU64 a 0x100000000 else a

/-- `R_BPF_64_64`: symbol value plus the 32-bit addend in the first immediate, rebased. -/
def addr64_64 (stValue : UInt64) (addend : UInt32) : UInt64 :=
  rebase (satAddU64 stValue addend.toUInt64)

/-- `R_BPF_64_RELATIVE` in `.text`: the 64-bit address split over both immediates, rebased. -/
def addrRelativeText (immLo immHi : UInt32) : UInt64 :=
  rebase (unpackLddw64 immLo immHi)

/-- `R_BPF_64_RELATIVE` in data: the 32-bit addend in the upper word of the slot, rebased. -/
def addrRelativeData (addend : UInt32) : UInt64 :=
  0x100000000 + addend.toUInt64

/-- Source-register nibble of the slot at `off`: `1` marks an internal call, `0` a syscall. -/
def srcNibble (b : ByteArray) (off : Nat) : UInt8 := b.get! (off + 1) >>> 4
def dstNibble (b : ByteArray) (off : Nat) : UInt8 := b.get! (off + 1) &&& 0x0F
def imm32 (b : ByteArray) (off : Nat) : UInt32 := readU32LE b (off + 4)

/-- What the field patch `p` targets must hold in `post`, given the image `pre` before it. -/
def FieldEq (pre post : ByteArray) : RelocPatch → Prop
  | .bpf64_64 o stValue => lddwImm post o = addr64_64 stValue (readU32LE pre (o + 4))
  | .bpf64_relativeText o =>
    lddwImm post o = addrRelativeText (readU32LE pre (o + 4)) (readU32LE pre (o + 12))
  | .bpf64_relativeData o => readU64LE post o = addrRelativeData (readU32LE pre (o + 4))
  | .bpf64_32_internal o relImm =>
    srcNibble post o = 1 ∧ dstNibble post o = dstNibble pre o ∧ imm32 post o = relImm
  | .bpf64_32_syscall o hash =>
    srcNibble post o = 0 ∧ dstNibble post o = dstNibble pre o ∧ imm32 post o = hash

/-- `post` is `pre` relocated by `p`: same length, same bytes outside the field `p` writes,
    and the field holds the value of `p`'s relocation equation. -/
structure Relocated (p : RelocPatch) (pre post : ByteArray) : Prop where
  size : post.size = pre.size
  frame : ∀ j, ¬ p.writes j → post.get! j = pre.get! j
  field : FieldEq pre post p

end Elf64Spec

open Elf64Spec

/-! ## 3. `applyReloc` meets the specification -/

theorem applyReloc_out_of_bounds (buf : ByteArray) (p : RelocPatch) (h : buf.size < p.stop) :
    applyReloc buf p = buf := by
  cases p <;> simp only [RelocPatch.stop] at h <;> unfold applyReloc <;> dsimp only <;>
    rw [ite_eq_right (by omega)]

theorem applyReloc_frame (buf : ByteArray) (p : RelocPatch) (j : Nat) (h : ¬ p.writes j) :
    (applyReloc buf p).get! j = buf.get! j := by
  cases p with
  | bpf64_64 o stValue =>
    simp only [RelocPatch.writes] at h
    unfold applyReloc; dsimp only
    split
    · exact writeLddw64_get! _ _ _ _ h
    · rfl
  | bpf64_relativeText o =>
    simp only [RelocPatch.writes] at h
    unfold applyReloc; dsimp only
    split
    · exact writeLddw64_get! _ _ _ _ h
    · rfl
  | bpf64_relativeData o =>
    simp only [RelocPatch.writes] at h
    unfold applyReloc; dsimp only
    split
    · exact writeU64LE_get! _ _ _ _ (by omega)
    · rfl
  | bpf64_32_internal o relImm =>
    simp only [RelocPatch.writes] at h
    unfold applyReloc; dsimp only
    split
    · rw [writeU32LE_get! _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega)]
    · rfl
  | bpf64_32_syscall o hash =>
    simp only [RelocPatch.writes] at h
    unfold applyReloc; dsimp only
    split
    · rw [writeU32LE_get! _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega)]
    · rfl

theorem applyRelocs_frame (buf : ByteArray) (ps : List RelocPatch) (j : Nat)
    (h : ∀ p ∈ ps, ¬ p.writes j) : (applyRelocs buf ps).get! j = buf.get! j := by
  induction ps generalizing buf with
  | nil => rfl
  | cons p ps ih =>
    simp only [applyRelocs]
    rw [ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq)),
        applyReloc_frame _ _ _ (h p List.mem_cons_self)]

theorem src_nibble_internal (x : UInt8) : ((x &&& 0x0F) ||| 0x10) >>> 4 = 1 := by
  revert x; decide

theorem dst_nibble_internal (x : UInt8) : ((x &&& 0x0F) ||| 0x10) &&& 0x0F = x &&& 0x0F := by
  revert x; decide

theorem src_nibble_syscall (x : UInt8) : (x &&& 0x0F) >>> 4 = 0 := by
  revert x; decide

theorem dst_nibble_syscall (x : UInt8) : (x &&& 0x0F) &&& 0x0F = x &&& 0x0F := by
  revert x; decide

theorem satAddU64_program_base (x : UInt32) :
    satAddU64 0x100000000 x.toUInt64 = 0x100000000 + x.toUInt64 := by
  unfold satAddU64
  have hx : x.toUInt64.toNat < 4294967296 := by
    rw [UInt32.toNat_toUInt64]; exact x.toNat_lt
  rw [ite_eq_left]
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le]; show x.toUInt64.toNat ≤ 18446744073709551615; omega)]
  show 4294967296 ≤ 18446744073709551615 - x.toUInt64.toNat
  omega

/-- **`applyReloc_sound`.** An in-range patch relocates the image as `Elf64Spec` says. -/
theorem applyReloc_sound (buf : ByteArray) (p : RelocPatch) (h : p.stop ≤ buf.size) :
    Relocated p buf (applyReloc buf p) := by
  refine ⟨applyReloc_preserves_size buf p, fun j hj => applyReloc_frame buf p j hj, ?_⟩
  cases p with
  | bpf64_64 o stValue =>
    simp only [RelocPatch.stop] at h
    unfold applyReloc FieldEq lddwImm addr64_64 rebase; dsimp only
    rw [ite_eq_left h]
    exact writeLddw64_decode_roundtrip buf o _ h
  | bpf64_relativeText o =>
    simp only [RelocPatch.stop] at h
    unfold applyReloc FieldEq lddwImm addrRelativeText rebase; dsimp only
    rw [ite_eq_left h]
    exact writeLddw64_decode_roundtrip buf o _ h
  | bpf64_relativeData o =>
    simp only [RelocPatch.stop] at h
    unfold applyReloc FieldEq addrRelativeData; dsimp only
    rw [ite_eq_left h, readU64LE_writeU64LE_self buf o _ h, satAddU64_program_base]
  | bpf64_32_internal o relImm =>
    simp only [RelocPatch.stop] at h
    unfold applyReloc FieldEq srcNibble dstNibble imm32; dsimp only
    rw [ite_eq_left h]
    have hs : (buf.set! (o + 1) ((buf.get! (o + 1) &&& 0x0F) ||| 0x10)).size = buf.size :=
      ByteArray.size_set! _ _ _
    refine ⟨?_, ?_, readU32LE_writeU32LE_self _ _ _ (by omega)⟩
    · rw [writeU32LE_get! _ _ _ _ (by omega), get!_set!_self _ _ _ (by omega)]
      exact src_nibble_internal _
    · rw [writeU32LE_get! _ _ _ _ (by omega), get!_set!_self _ _ _ (by omega)]
      exact dst_nibble_internal _
  | bpf64_32_syscall o hash =>
    simp only [RelocPatch.stop] at h
    unfold applyReloc FieldEq srcNibble dstNibble imm32; dsimp only
    rw [ite_eq_left h]
    have hs : (buf.set! (o + 1) (buf.get! (o + 1) &&& 0x0F)).size = buf.size :=
      ByteArray.size_set! _ _ _
    refine ⟨?_, ?_, readU32LE_writeU32LE_self _ _ _ (by omega)⟩
    · rw [writeU32LE_get! _ _ _ _ (by omega), get!_set!_self _ _ _ (by omega)]
      exact src_nibble_syscall _
    · rw [writeU32LE_get! _ _ _ _ (by omega), get!_set!_self _ _ _ (by omega)]
      exact dst_nibble_syscall _

/-! ### 3.1 Slot fields a relocation leaves alone -/

/-- An `lddw` relocation at `o` keeps the opcode, register byte and 16-bit offset of the
    slot at `o`, the same three fields of the slot at `o + 8`, and every 8-byte slot that
    does not overlap `[o, o + 16)`. -/
theorem applyReloc_lddw_slot_fields (buf : ByteArray) (p : RelocPatch) (o : Nat)
    (hp : (∃ st, p = .bpf64_64 o st) ∨ p = .bpf64_relativeText o) :
    let b' := applyReloc buf p
    b'.get! o = buf.get! o ∧ b'.get! (o + 1) = buf.get! (o + 1) ∧
    readU16LE b' (o + 2) = readU16LE buf (o + 2) ∧
    readU32LE b' (o + 8) = readU32LE buf (o + 8) ∧
    ∀ s, s + 8 ≤ o ∨ o + 16 ≤ s → readU64LE b' s = readU64LE buf s := by
  have hw : ∀ j, ¬ ((o + 4 ≤ j ∧ j < o + 8) ∨ (o + 12 ≤ j ∧ j < o + 16)) →
      (applyReloc buf p).get! j = buf.get! j := by
    intro j hj
    refine applyReloc_frame buf p j ?_
    rcases hp with ⟨st, rfl⟩ | rfl <;> simpa only [RelocPatch.writes] using hj
  refine ⟨hw _ (by omega), hw _ (by omega),
    readU16LE_congr fun k hk => hw _ (by omega),
    readU32LE_congr fun k hk => hw _ (by omega),
    fun s hs => readU64LE_congr fun k hk => hw _ (by omega)⟩

/-- A call relocation at `o` keeps the opcode byte and the 16-bit offset of the slot at
    `o`, and every 8-byte slot that does not overlap `[o, o + 8)`. -/
theorem applyReloc_call_slot_fields (buf : ByteArray) (p : RelocPatch) (o : Nat)
    (hp : (∃ r, p = .bpf64_32_internal o r) ∨ (∃ h, p = .bpf64_32_syscall o h)) :
    let b' := applyReloc buf p
    b'.get! o = buf.get! o ∧ readU16LE b' (o + 2) = readU16LE buf (o + 2) ∧
    ∀ s, s + 8 ≤ o ∨ o + 8 ≤ s → readU64LE b' s = readU64LE buf s := by
  have hw : ∀ j, ¬ (j = o + 1 ∨ (o + 4 ≤ j ∧ j < o + 8)) →
      (applyReloc buf p).get! j = buf.get! j := by
    intro j hj
    refine applyReloc_frame buf p j ?_
    rcases hp with ⟨r, rfl⟩ | ⟨h, rfl⟩ <;> simpa only [RelocPatch.writes] using hj
  refine ⟨hw _ (by omega), readU16LE_congr fun k hk => hw _ (by omega),
    fun s hs => readU64LE_congr fun k hk => hw _ (by omega)⟩

/-! ### 3.2 The relocation equations without saturation -/

theorem rebase_of_lt (a : UInt64) (h : a.toNat < 4294967296) :
    rebase a = a + 0x100000000 := by
  unfold rebase satAddU64
  have h1 : a < 0x100000000 := by rw [UInt64.lt_iff_toNat_lt]; exact h
  rw [ite_eq_left h1, ite_eq_left]
  rw [UInt64.le_iff_toNat_le]
  show a.toNat ≤ 18446744073709551615 - 4294967296
  omega

theorem rebase_of_ge (a : UInt64) (h : 4294967296 ≤ a.toNat) : rebase a = a := by
  unfold rebase
  rw [ite_eq_right]
  rw [UInt64.lt_iff_toNat_lt]
  show ¬ a.toNat < 4294967296
  omega

/-- `R_BPF_64_64` on a symbol and addend whose sum is still a region-0 address stores
    `st_value + addend + 0x1_0000_0000`. -/
theorem addr64_64_of_lt (stValue : UInt64) (addend : UInt32)
    (h : stValue.toNat + addend.toNat < 4294967296) :
    addr64_64 stValue addend = stValue + addend.toUInt64 + 0x100000000 := by
  have ha : addend.toUInt64.toNat = addend.toNat := UInt32.toNat_toUInt64 addend
  have hsat : satAddU64 stValue addend.toUInt64 = stValue + addend.toUInt64 := by
    unfold satAddU64
    rw [ite_eq_left]
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le]; show addend.toUInt64.toNat ≤ 18446744073709551615; omega)]
    show stValue.toNat ≤ 18446744073709551615 - addend.toUInt64.toNat
    omega
  unfold addr64_64
  rw [hsat, rebase_of_lt]
  rw [UInt64.toNat_add, ha]
  omega

/-- `R_BPF_64_64` on a symbol already in the program region stores `st_value + addend`. -/
theorem addr64_64_of_ge (stValue : UInt64) (addend : UInt32)
    (hlo : 4294967296 ≤ stValue.toNat + addend.toNat)
    (hhi : stValue.toNat + addend.toNat < 18446744073709551616) :
    addr64_64 stValue addend = stValue + addend.toUInt64 := by
  have ha : addend.toUInt64.toNat = addend.toNat := UInt32.toNat_toUInt64 addend
  have hsat : satAddU64 stValue addend.toUInt64 = stValue + addend.toUInt64 := by
    unfold satAddU64
    rw [ite_eq_left]
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le]; show addend.toUInt64.toNat ≤ 18446744073709551615; omega)]
    show stValue.toNat ≤ 18446744073709551615 - addend.toUInt64.toNat
    omega
  unfold addr64_64
  rw [hsat, rebase_of_ge]
  rw [UInt64.toNat_add, ha]
  omega

/-! ### 3.3 Internal calls and syscalls -/

/-- The relative immediate the loader writes for an internal call decodes back to the
    target: `callPc + 1 + imm = targetPc`, whenever the displacement fits 32 bits (the loader
    refuses a relocation whose displacement does not). -/
theorem internalCall_target (callPc targetPc : Nat)
    (hlo : -2147483648 ≤ (targetPc : Int) - ((callPc : Int) + 1))
    (hhi : (targetPc : Int) - ((callPc : Int) + 1) ≤ 2147483647) :
    (callPc : Int) + 1 +
      (Int32.ofUInt32 (Int32.ofInt ((targetPc : Int) - ((callPc : Int) + 1))).toUInt32).toInt =
      targetPc := by
  show (callPc : Int) + 1 + (Int32.ofInt ((targetPc : Int) - ((callPc : Int) + 1))).toInt = _
  rw [Int32.toInt_ofInt_of_le (by simpa using hlo) (by
    have : (targetPc : Int) - ((callPc : Int) + 1) < 2147483648 := by omega
    simpa using this)]
  omega

/-- After an internal-call relocation the slot reads as a call to `targetPc`. -/
theorem applyReloc_internal_call_target (buf : ByteArray) (o callPc targetPc : Nat)
    (h : o + 8 ≤ buf.size)
    (hlo : -2147483648 ≤ (targetPc : Int) - ((callPc : Int) + 1))
    (hhi : (targetPc : Int) - ((callPc : Int) + 1) ≤ 2147483647) :
    let b' := applyReloc buf
      (.bpf64_32_internal o (Int32.ofInt ((targetPc : Int) - ((callPc : Int) + 1))).toUInt32)
    srcNibble b' o = 1 ∧
    (callPc : Int) + 1 + (Int32.ofUInt32 (imm32 b' o)).toInt = targetPc := by
  have hs := (applyReloc_sound buf
    (.bpf64_32_internal o (Int32.ofInt ((targetPc : Int) - ((callPc : Int) + 1))).toUInt32)
    (by simpa only [RelocPatch.stop] using h)).field
  simp only [FieldEq] at hs
  refine ⟨hs.1, ?_⟩
  rw [hs.2.2]
  exact internalCall_target callPc targetPc hlo hhi

/-- An internal-call slot and a syscall slot never coincide: the source nibble tells a
    decoder which registry the immediate belongs to. -/
theorem applyReloc_call_kinds_disjoint (buf₁ buf₂ : ByteArray) (o : Nat) (relImm hash : UInt32)
    (h₁ : o + 8 ≤ buf₁.size) (h₂ : o + 8 ≤ buf₂.size) :
    srcNibble (applyReloc buf₁ (.bpf64_32_internal o relImm)) o = 1 ∧
    srcNibble (applyReloc buf₂ (.bpf64_32_syscall o hash)) o = 0 ∧
    applyReloc buf₁ (.bpf64_32_internal o relImm) ≠ applyReloc buf₂ (.bpf64_32_syscall o hash) := by
  have hi := (applyReloc_sound buf₁ (.bpf64_32_internal o relImm)
    (by simpa only [RelocPatch.stop] using h₁)).field
  have hy := (applyReloc_sound buf₂ (.bpf64_32_syscall o hash)
    (by simpa only [RelocPatch.stop] using h₂)).field
  simp only [FieldEq] at hi hy
  refine ⟨hi.1, hy.1, fun heq => ?_⟩
  have := hi.1
  rw [heq, hy.1] at this
  exact absurd this (by decide)

#trjitt_verify_axioms applyReloc_out_of_bounds
#trjitt_verify_axioms applyReloc_frame
#trjitt_verify_axioms applyRelocs_frame
#trjitt_verify_axioms applyReloc_sound
#trjitt_verify_axioms applyReloc_lddw_slot_fields
#trjitt_verify_axioms applyReloc_call_slot_fields
#trjitt_verify_axioms addr64_64_of_lt
#trjitt_verify_axioms addr64_64_of_ge
#trjitt_verify_axioms internalCall_target
#trjitt_verify_axioms applyReloc_internal_call_target
#trjitt_verify_axioms applyReloc_call_kinds_disjoint

end Trjitt.ElfReloc
