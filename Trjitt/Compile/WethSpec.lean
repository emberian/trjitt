import Trjitt.Compile.WethTransfer
import Trjitt.Compile.Limbs
import Trjitt.Decompile.Memory

/-!
# What `wethTransfer` does to the serialized input

`wethTransfer inp mem` is written against guest memory. On a memory of the
shape the runtime builds (`InputAt`: the input region starts at `inp`, is
writable, holds at least the 31216 bytes of this program's input, and the
stack lies below it) it is a function of the input bytes alone:

* `wethTransfer_eq`: it equals `toOutcome mem (wethBytes d)` for the input
  bytes `d`. `wethBytes d` is `.error code` or `.ok d'`; the program returns
  `code` and leaves memory alone, or returns zero with `d'` as the input
  region. In particular it never faults on such a memory.
* `wethBytes_ok_iff`, `wethBytes_error`: `wethBytes d = .ok d'` exactly when
  `Accepts d` and `d' = credited d`; otherwise the code is nonzero.
* `credited_src`, `credited_dst`, `credited_frame`: in `credited d` the
  holder's balance is the old balance minus `wad`, the recipient's is the old
  balance plus `wad` modulo `2^256`, and every byte outside the two 32-byte
  balances is unchanged.

`wethTransfer_spec` puts these together. Offsets are those of the table in
`Trjitt.Compile.WethTransfer`. That the runtime's serialization of three such
accounts has those offsets is not stated here: it belongs with the model of
the runtime's serializer, which trjitt does not import.
-/

namespace Trjitt.Compile.Weth
open Trjitt.Sbpf Trjitt.Lcnf Trjitt.Decompile Trjitt.Compile

set_option autoImplicit false

/-! ## Memory whose input region is given -/

/-- `mem` with the bytes of its input region replaced. -/
def setInput (mem : GuestMem) (d : ByteArray) : GuestMem :=
  { mem with input := { mem.input with data := d } }

@[simp] theorem setInput_setInput (mem : GuestMem) (d d' : ByteArray) :
    setInput (setInput mem d) d' = setInput mem d' := rfl

theorem setInput_self (mem : GuestMem) : setInput mem mem.input.data = mem := rfl

/-- The input region of `mem` starts at `inp`, is writable and has room for
    31216 bytes below `2^64`, and the stack region ends at or below `inp`. -/
structure InputAt (mem : GuestMem) (inp : UInt64) : Prop where
  vaddr : mem.input.vaddr = inp
  writable : mem.input.writable = true
  stack : mem.stack.vaddr.toNat + mem.stack.data.size ≤ inp.toNat
  room : inp.toNat + 31216 < 2 ^ 64

theorem offsetOf_below (r : MemRegion) (a len : UInt64)
    (h : r.vaddr.toNat + r.data.size ≤ a.toNat) (hl : 1 ≤ len.toNat) : r.offsetOf a len = none := by
  unfold MemRegion.offsetOf
  split
  · rename_i hge
    have hge' : r.vaddr.toNat ≤ a.toNat := UInt64.le_iff_toNat_le.1 hge
    have : (a - r.vaddr).toNat = a.toNat - r.vaddr.toNat := UInt64.toNat_sub_of_le _ _ hge
    have hn : ¬ ((a - r.vaddr).toNat + len.toNat ≤ r.data.size) := by omega
    simp only [hn, ↓reduceIte]
  · rfl

theorem offsetOf_at (r : MemRegion) (inp k len : UInt64) (hv : r.vaddr = inp)
    (hr : inp.toNat + k.toNat < 2 ^ 64) (hk : k.toNat + len.toNat ≤ r.data.size) :
    r.offsetOf (inp + k) len = some k.toNat := by
  have hadd : (inp + k).toNat = inp.toNat + k.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hr
  have hge : inp + k ≥ r.vaddr := by
    rw [hv]; exact UInt64.le_iff_toNat_le.2 (by omega)
  have hsub : (inp + k - r.vaddr).toNat = k.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hge, hadd, hv]; omega
  unfold MemRegion.offsetOf
  simp only [hge, hsub, hk, ↓reduceIte]

variable {mem : GuestMem} {inp : UInt64}

private theorem stack_none (h : InputAt mem inp) (d : ByteArray) (k len : UInt64)
    (hr : inp.toNat + k.toNat < 2 ^ 64) (hl : 1 ≤ len.toNat) :
    (setInput mem d).stack.offsetOf (inp + k) len = none := by
  apply offsetOf_below _ _ _ _ hl
  have hadd : (inp + k).toNat = inp.toNat + k.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hr
  have := h.stack
  change mem.stack.vaddr.toNat + mem.stack.data.size ≤ (inp + k).toNat
  omega

private theorem input_some (h : InputAt mem inp) (d : ByteArray) (hd : 31216 ≤ d.size)
    (k len : UInt64) (hk : k.toNat + len.toNat ≤ 31216) :
    (setInput mem d).input.offsetOf (inp + k) len = some k.toNat := by
  have := h.room
  exact offsetOf_at _ _ _ _ h.vaddr (by omega) (by change k.toNat + len.toNat ≤ d.size; omega)

/-- An 8-byte load inside the input region reads the input bytes. -/
theorem load8 (h : InputAt mem inp) (d : ByteArray) (hd : 31216 ≤ d.size) (k : UInt64)
    (hk : k.toNat + 8 ≤ 31216) :
    (setInput mem d).load .b8 (inp + k) = some (readU64LE d k.toNat) := by
  have := h.room
  unfold GuestMem.load
  simp only [stack_none h d k MemWidth.b8.bytes (by omega) (by decide),
    input_some h d hd k MemWidth.b8.bytes hk]
  rfl

/-- A 1-byte load inside the input region reads the input byte. -/
theorem load1 (h : InputAt mem inp) (d : ByteArray) (hd : 31216 ≤ d.size) (k : UInt64)
    (hk : k.toNat + 1 ≤ 31216) :
    (setInput mem d).load .b1 (inp + k) = some (d.get! k.toNat).toUInt64 := by
  have := h.room
  unfold GuestMem.load
  simp only [stack_none h d k MemWidth.b1.bytes (by omega) (by decide),
    input_some h d hd k MemWidth.b1.bytes hk]
  rfl

theorem load8_zero (h : InputAt mem inp) (d : ByteArray) (hd : 31216 ≤ d.size) :
    (setInput mem d).load .b8 inp = some (readU64LE d 0) := by
  have := load8 h d hd 0 (by decide)
  rwa [UInt64.add_zero] at this

/-- An 8-byte store inside the input region writes the input bytes and nothing else. -/
theorem store8 (h : InputAt mem inp) (d : ByteArray) (hd : 31216 ≤ d.size) (k v : UInt64)
    (hk : k.toNat + 8 ≤ 31216) :
    (setInput mem d).store .b8 (inp + k) v = some (setInput mem (write64 d k.toNat v)) := by
  have := h.room
  unfold GuestMem.store
  simp only [stack_none h d k MemWidth.b8.bytes (by omega) (by decide),
    input_some h d hd k MemWidth.b8.bytes hk]
  have hw : (setInput mem d).input.writable = true := h.writable
  rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
  rfl

/-! ## The program as a function of the input bytes -/

/-- The input after an accepted transfer: the holder's balance (offset 10464)
    less `wad` (offset 31152), the recipient's (offset 20864) plus `wad`. -/
def credited (d : ByteArray) : ByteArray :=
  let a0 := readU64LE d 10464; let a1 := readU64LE d 10472
  let a2 := readU64LE d 10480; let a3 := readU64LE d 10488
  let w0 := readU64LE d 31152; let w1 := readU64LE d 31160
  let w2 := readU64LE d 31168; let w3 := readU64LE d 31176
  let y0 := readU64LE d 20864; let y1 := readU64LE d 20872
  let y2 := readU64LE d 20880; let y3 := readU64LE d 20888
  let b0 := borrow0 a0 w0
  let b1 := borrowOut a1 w1 b0
  let b2 := borrowOut a2 w2 b1
  let c0 := carry0 y0 w0
  let c1 := carryOut y1 w1 c0
  let c2 := carryOut y2 w2 c1
  write64 (write64 (write64 (write64 (write64 (write64 (write64 (write64 d
    10464 (a0 - w0)) 10472 (a1 - w1 - b0)) 10480 (a2 - w2 - b1)) 10488 (a3 - w3 - b2))
    20864 (y0 + w0)) 20872 (y1 + w1 + c0)) 20880 (y2 + w2 + c1)) 20888 (y3 + w3 + c2)

/-- The program on the input bytes: the return code of a refused call, or the
    input after an accepted one. -/
def wethBytes (d : ByteArray) : Except UInt64 ByteArray :=
  if readU64LE d 0 != 3 then .error 1 else
  if (d.get! 9).toUInt64 == 0 then .error 2 else
  if readU64LE d 88 != 0 then .error 3 else
  if (d.get! 10344).toUInt64 != 255 then .error 4 else
  if readU64LE d 10424 != 64 then .error 5 else
  if (d.get! 20744).toUInt64 != 255 then .error 6 else
  if readU64LE d 20824 != 64 then .error 7 else
  if readU64LE d 31144 != 32 then .error 8 else
  if readU64LE d 16 != readU64LE d 10432 then .error 9 else
  if readU64LE d 24 != readU64LE d 10440 then .error 9 else
  if readU64LE d 32 != readU64LE d 10448 then .error 9 else
  if readU64LE d 40 != readU64LE d 10456 then .error 9 else
  if borrowOut (readU64LE d 10488) (readU64LE d 31176)
      (borrowOut (readU64LE d 10480) (readU64LE d 31168)
        (borrowOut (readU64LE d 10472) (readU64LE d 31160)
          (borrow0 (readU64LE d 10464) (readU64LE d 31152)))) != 0 then .error 10 else
  .ok (credited d)

/-- The outcome on `mem` of a result on the input bytes. -/
def toOutcome (mem : GuestMem) : Except UInt64 ByteArray → LcnfOutcome
  | .error code => .abort code mem
  | .ok d => .ok 0 (setInput mem d)

theorem toOutcome_error (mem : GuestMem) (code : UInt64) :
    toOutcome mem (.error code) = .abort code mem := rfl

theorem toOutcome_ok (mem : GuestMem) (d : ByteArray) :
    toOutcome mem (.ok d) = .ok 0 (setInput mem d) := rfl

theorem read_write_apart (b : ByteArray) (i j : Nat) (v : UInt64) (h : i + 8 ≤ j ∨ j + 8 ≤ i) :
    readU64LE (write64 b i v) j = readU64LE b j :=
  Ir.readU64LE_writeBytesLE_disjoint b i j .b8 v h

/-- An 8-byte load does not see an 8-byte write to bytes apart from it. -/
theorem load8_write (h : InputAt mem inp) (d : ByteArray) (hd : 31216 ≤ d.size) (i : Nat)
    (v k : UInt64) (hk : k.toNat + 8 ≤ 31216) (hapart : i + 8 ≤ k.toNat ∨ k.toNat + 8 ≤ i) :
    (setInput mem (write64 d i v)).load .b8 (inp + k) = (setInput mem d).load .b8 (inp + k) := by
  rw [load8 h _ (by rw [write64_size]; exact hd) k hk, load8 h d hd k hk,
    read_write_apart d i k.toNat v hapart]

/-- Closes `31216 ≤ d'.size` for `d'` the input bytes under any number of `write64`. -/
macro "weth_size" : tactic =>
  `(tactic| first | (simp only [write64_size]; assumption) | assumption)

/-- On a memory whose input region is `d` at `inp`, the program is `wethBytes d`. -/
theorem wethTransfer_setInput (h : InputAt mem inp) (d : ByteArray) (hd : 31216 ≤ d.size) :
    wethTransfer inp (setInput mem d) = toOutcome (setInput mem d) (wethBytes d) := by
  unfold wethTransfer
  -- Each load and store is rewritten where it stands (its address and operands are closed
  -- terms once the matches above it have reduced), then the matches on `some` reduce from
  -- the top. Simplifying the whole term at once would revisit every continuation twice.
  repeat
    first
    | (rw [load8_write h _ ?hd _ _ _ ?hk ?hapart]; (case hd => weth_size); (case hk => decide);
        (case hapart => decide))
    | (rw [load8_zero h _ ?hd]; case hd => weth_size)
    | (rw [load8 h _ ?hd _ ?hk]; (case hd => weth_size); (case hk => decide))
    | (rw [load1 h _ ?hd _ ?hk]; (case hd => weth_size); (case hk => decide))
    | (rw [store8 h _ ?hd _ _ ?hk]; (case hd => weth_size); (case hk => decide))
    | simp only []
  unfold wethBytes
  simp only [apply_ite (toOutcome (setInput mem d)), toOutcome_error, toOutcome_ok,
    setInput_setInput]
  simp only [credited, borrow0, borrowOut, carry0, carryOut, UInt64.reduceToNat]
  rfl

/-! ## What the function of the input bytes computes -/

/-- The 256-bit number at byte offset `k`: four little-endian 64-bit limbs. -/
def u256At (d : ByteArray) (k : Nat) : Nat :=
  val4 (readU64LE d k) (readU64LE d (k + 8)) (readU64LE d (k + 16)) (readU64LE d (k + 24))

/-- The input bytes of a transfer the program accepts. -/
structure Accepts (d : ByteArray) : Prop where
  /-- three accounts -/
  accounts : readU64LE d 0 = 3
  /-- account 0 signed -/
  signed : ¬ (d.get! 9 = 0)
  /-- account 0 has no data -/
  holderEmpty : readU64LE d 88 = 0
  /-- account 1 does not repeat an earlier account -/
  srcFresh : d.get! 10344 = 255
  /-- account 1 holds 64 bytes -/
  srcLen : readU64LE d 10424 = 64
  /-- account 2 does not repeat an earlier account -/
  dstFresh : d.get! 20744 = 255
  /-- account 2 holds 64 bytes -/
  dstLen : readU64LE d 20824 = 64
  /-- the instruction data is 32 bytes -/
  ixLen : readU64LE d 31144 = 32
  /-- the key stored in account 1 is account 0's key (limb 0) -/
  key0 : readU64LE d 16 = readU64LE d 10432
  /-- limb 1 -/
  key1 : readU64LE d 24 = readU64LE d 10440
  /-- limb 2 -/
  key2 : readU64LE d 32 = readU64LE d 10448
  /-- limb 3 -/
  key3 : readU64LE d 40 = readU64LE d 10456
  /-- the balance of account 1 is at least `wad` -/
  funds : u256At d 31152 ≤ u256At d 10464

theorem byte_toUInt64_eq_zero (b : UInt8) : b.toUInt64 = 0 ↔ b = 0 :=
  UInt8.toUInt64_inj (b := 0)

theorem byte_toUInt64_eq_255 (b : UInt8) : b.toUInt64 = 255 ↔ b = 255 :=
  UInt8.toUInt64_inj (b := 255)

theorem funds_iff (d : ByteArray) :
    borrowOut (readU64LE d 10488) (readU64LE d 31176)
      (borrowOut (readU64LE d 10480) (readU64LE d 31168)
        (borrowOut (readU64LE d 10472) (readU64LE d 31160)
          (borrow0 (readU64LE d 10464) (readU64LE d 31152)))) = 0 ↔
      u256At d 31152 ≤ u256At d 10464 :=
  sub4_borrow_eq_zero_iff ..

/-- `wethBytes d` is the credited input when `d` is accepted and a nonzero code otherwise. -/
theorem wethBytes_cases (d : ByteArray) :
    (Accepts d ∧ wethBytes d = .ok (credited d)) ∨
      (¬ Accepts d ∧ ∃ code, code ≠ 0 ∧ wethBytes d = .error code) := by
  by_cases h1 : readU64LE d 0 = 3
  case neg => exact .inr ⟨fun a => h1 a.accounts, 1, by decide, by
    simp only [wethBytes, bne_iff_ne, beq_iff_eq, ne_eq, byte_toUInt64_eq_zero,
      byte_toUInt64_eq_255, funds_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte, h1]⟩
  by_cases h2 : d.get! 9 = 0
  case pos => exact .inr ⟨fun a => a.signed h2, 2, by decide, by
    simp only [wethBytes, bne_iff_ne, beq_iff_eq, ne_eq, byte_toUInt64_eq_zero,
      byte_toUInt64_eq_255, funds_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte, h1, h2]⟩
  by_cases h3 : readU64LE d 88 = 0
  case neg => exact .inr ⟨fun a => h3 a.holderEmpty, 3, by decide, by
    simp only [wethBytes, bne_iff_ne, beq_iff_eq, ne_eq, byte_toUInt64_eq_zero,
      byte_toUInt64_eq_255, funds_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte, h1, h2, h3]⟩
  by_cases h4 : d.get! 10344 = 255
  case neg => exact .inr ⟨fun a => h4 a.srcFresh, 4, by decide, by
    simp only [wethBytes, bne_iff_ne, beq_iff_eq, ne_eq, byte_toUInt64_eq_zero,
      byte_toUInt64_eq_255, funds_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte, h1, h2, h3, h4]⟩
  by_cases h5 : readU64LE d 10424 = 64
  case neg => exact .inr ⟨fun a => h5 a.srcLen, 5, by decide, by
    simp only [wethBytes, bne_iff_ne, beq_iff_eq, ne_eq, byte_toUInt64_eq_zero,
      byte_toUInt64_eq_255, funds_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte, h1, h2, h3, h4, h5]⟩
  by_cases h6 : d.get! 20744 = 255
  case neg => exact .inr ⟨fun a => h6 a.dstFresh, 6, by decide, by
    simp only [wethBytes, bne_iff_ne, beq_iff_eq, ne_eq, byte_toUInt64_eq_zero,
      byte_toUInt64_eq_255, funds_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte, h1, h2, h3, h4, h5, h6]⟩
  by_cases h7 : readU64LE d 20824 = 64
  case neg => exact .inr ⟨fun a => h7 a.dstLen, 7, by decide, by
    simp only [wethBytes, bne_iff_ne, beq_iff_eq, ne_eq, byte_toUInt64_eq_zero,
      byte_toUInt64_eq_255, funds_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte, h1, h2, h3, h4, h5, h6, h7]⟩
  by_cases h8 : readU64LE d 31144 = 32
  case neg => exact .inr ⟨fun a => h8 a.ixLen, 8, by decide, by
    simp only [wethBytes, bne_iff_ne, beq_iff_eq, ne_eq, byte_toUInt64_eq_zero,
      byte_toUInt64_eq_255, funds_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte, h1, h2, h3, h4, h5, h6, h7, h8]⟩
  by_cases h9 : readU64LE d 16 = readU64LE d 10432
  case neg => exact .inr ⟨fun a => h9 a.key0, 9, by decide, by
    simp only [wethBytes, bne_iff_ne, beq_iff_eq, ne_eq, byte_toUInt64_eq_zero,
      byte_toUInt64_eq_255, funds_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte, h1, h2, h3, h4, h5, h6, h7, h8, h9]⟩
  by_cases h10 : readU64LE d 24 = readU64LE d 10440
  case neg => exact .inr ⟨fun a => h10 a.key1, 9, by decide, by
    simp only [wethBytes, bne_iff_ne, beq_iff_eq, ne_eq, byte_toUInt64_eq_zero,
      byte_toUInt64_eq_255, funds_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]⟩
  by_cases h11 : readU64LE d 32 = readU64LE d 10448
  case neg => exact .inr ⟨fun a => h11 a.key2, 9, by decide, by
    simp only [wethBytes, bne_iff_ne, beq_iff_eq, ne_eq, byte_toUInt64_eq_zero,
      byte_toUInt64_eq_255, funds_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]⟩
  by_cases h12 : readU64LE d 40 = readU64LE d 10456
  case neg => exact .inr ⟨fun a => h12 a.key3, 9, by decide, by
    simp only [wethBytes, bne_iff_ne, beq_iff_eq, ne_eq, byte_toUInt64_eq_zero,
      byte_toUInt64_eq_255, funds_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]⟩
  by_cases h13 : u256At d 31152 ≤ u256At d 10464
  case neg => exact .inr ⟨fun a => h13 a.funds, 10, by decide, by
    simp only [wethBytes, bne_iff_ne, beq_iff_eq, ne_eq, byte_toUInt64_eq_zero,
      byte_toUInt64_eq_255, funds_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]⟩
  exact .inl ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, by
    simp only [wethBytes, bne_iff_ne, beq_iff_eq, ne_eq, byte_toUInt64_eq_zero,
      byte_toUInt64_eq_255, funds_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]⟩

theorem wethBytes_ok_iff (d d' : ByteArray) :
    wethBytes d = .ok d' ↔ Accepts d ∧ d' = credited d := by
  rcases wethBytes_cases d with ⟨a, e⟩ | ⟨na, code, _, e⟩
  · rw [e]
    exact Iff.intro (fun h => ⟨a, (Except.ok.inj h).symm⟩) (fun h => by rw [h.2])
  · rw [e]
    exact Iff.intro (fun h => nomatch h) (fun h => absurd h.1 na)

theorem wethBytes_error (d : ByteArray) (code : UInt64) (h : wethBytes d = .error code) :
    code ≠ 0 ∧ ¬ Accepts d := by
  rcases wethBytes_cases d with ⟨_, e⟩ | ⟨na, c, hc, e⟩
  · rw [e] at h; exact nomatch h
  · rw [e] at h
    have hcode : c = code := Except.error.inj h
    exact ⟨hcode ▸ hc, na⟩

/-! ## The credited input -/

@[simp] theorem credited_size (d : ByteArray) : (credited d).size = d.size := by
  simp only [credited, write64_size]

/-- Bytes outside the two balances are unchanged. -/
theorem credited_frame (d : ByteArray) (j : Nat) (hs : ¬ (10464 ≤ j ∧ j < 10496))
    (ht : ¬ (20864 ≤ j ∧ j < 20896)) : (credited d).get! j = d.get! j := by
  simp only [credited]
  repeat rw [write64_outside _ _ (by unfold within64; omega)]

/-- A 64-bit word that does not overlap the two balances is unchanged. -/
theorem credited_read (d : ByteArray) (k : Nat) (hs : k + 8 ≤ 10464 ∨ 10496 ≤ k)
    (ht : k + 8 ≤ 20864 ∨ 20896 ≤ k) : readU64LE (credited d) k = readU64LE d k := by
  simp only [credited]
  repeat rw [read_write_apart _ _ _ _ (by omega)]

/-- Closes the side conditions of reading a limb of `credited d`. -/
macro "weth_limb" : tactic =>
  `(tactic| first | (simp only [write64_size]; omega) | omega)

/-- The holder's balance after an accepted transfer is the balance before less `wad`. -/
theorem credited_src (d : ByteArray) (hd : 31216 ≤ d.size)
    (hf : u256At d 31152 ≤ u256At d 10464) :
    u256At (credited d) 10464 = u256At d 10464 - u256At d 31152 := by
  have e0 : readU64LE (credited d) 10464 = readU64LE d 10464 - readU64LE d 31152 := by
    simp (disch := weth_limb) only [credited, read_write_apart, read64_write64]
  have e1 : readU64LE (credited d) 10472 = readU64LE d 10472 - readU64LE d 31160 -
      borrow0 (readU64LE d 10464) (readU64LE d 31152) := by
    simp (disch := weth_limb) only [credited, read_write_apart, read64_write64]
  have e2 : readU64LE (credited d) 10480 = readU64LE d 10480 - readU64LE d 31168 -
      borrowOut (readU64LE d 10472) (readU64LE d 31160)
        (borrow0 (readU64LE d 10464) (readU64LE d 31152)) := by
    simp (disch := weth_limb) only [credited, read_write_apart, read64_write64]
  have e3 : readU64LE (credited d) 10488 = readU64LE d 10488 - readU64LE d 31176 -
      borrowOut (readU64LE d 10480) (readU64LE d 31168)
        (borrowOut (readU64LE d 10472) (readU64LE d 31160)
          (borrow0 (readU64LE d 10464) (readU64LE d 31152))) := by
    simp (disch := weth_limb) only [credited, read_write_apart, read64_write64]
  unfold u256At
  rw [e0, e1, e2, e3]
  exact sub4_val _ _ _ _ _ _ _ _ hf

/-- The recipient's balance after an accepted transfer is the balance before plus `wad`,
    modulo `2^256`. -/
theorem credited_dst (d : ByteArray) (hd : 31216 ≤ d.size) :
    u256At (credited d) 20864 = (u256At d 20864 + u256At d 31152) % 2 ^ 256 := by
  have e0 : readU64LE (credited d) 20864 = readU64LE d 20864 + readU64LE d 31152 := by
    simp (disch := weth_limb) only [credited, read_write_apart, read64_write64]
  have e1 : readU64LE (credited d) 20872 = readU64LE d 20872 + readU64LE d 31160 +
      carry0 (readU64LE d 20864) (readU64LE d 31152) := by
    simp (disch := weth_limb) only [credited, read_write_apart, read64_write64]
  have e2 : readU64LE (credited d) 20880 = readU64LE d 20880 + readU64LE d 31168 +
      carryOut (readU64LE d 20872) (readU64LE d 31160)
        (carry0 (readU64LE d 20864) (readU64LE d 31152)) := by
    simp (disch := weth_limb) only [credited, read_write_apart, read64_write64]
  have e3 : readU64LE (credited d) 20888 = readU64LE d 20888 + readU64LE d 31176 +
      carryOut (readU64LE d 20880) (readU64LE d 31168)
        (carryOut (readU64LE d 20872) (readU64LE d 31160)
          (carry0 (readU64LE d 20864) (readU64LE d 31152))) := by
    simp (disch := weth_limb) only [credited, read_write_apart, read64_write64]
  unfold u256At
  rw [e0, e1, e2, e3]
  exact add4_val _ _ _ _ _ _ _ _

/-! ## The program on the runtime's memory -/

/-- On a memory whose input region starts at `inp`, the program is `wethBytes` of the
    input bytes. -/
theorem wethTransfer_eq (h : InputAt mem inp) (hd : 31216 ≤ mem.input.data.size) :
    wethTransfer inp mem = toOutcome mem (wethBytes mem.input.data) :=
  wethTransfer_setInput h mem.input.data hd

/-- The program on the runtime's memory. If the input is accepted it returns zero and the
    input region becomes `credited` of the input (`credited_src`, `credited_dst`,
    `credited_frame` say what that is); every other region is unchanged. Otherwise it returns
    a nonzero code and changes nothing. It does not fault.

    Hypotheses: `h` and `hd` describe the memory the runtime builds for a call with this
    program's three accounts; they are discharged where the runtime's start state is
    related to its serializer (outside this repository). -/
theorem wethTransfer_spec (h : InputAt mem inp) (hd : 31216 ≤ mem.input.data.size) :
    (Accepts mem.input.data →
        wethTransfer inp mem = .ok 0 (setInput mem (credited mem.input.data))) ∧
      (¬ Accepts mem.input.data →
        ∃ code, code ≠ 0 ∧ wethTransfer inp mem = .abort code mem) := by
  rw [wethTransfer_eq h hd]
  rcases wethBytes_cases mem.input.data with ⟨a, e⟩ | ⟨na, code, hc, e⟩
  · exact ⟨fun _ => by rw [e]; rfl, fun n => absurd a n⟩
  · exact ⟨fun a => absurd a na, fun _ => ⟨code, hc, by rw [e]; rfl⟩⟩

#trjitt_verify_axioms wethTransfer_setInput
#trjitt_verify_axioms wethBytes_cases
#trjitt_verify_axioms credited_src
#trjitt_verify_axioms credited_dst
#trjitt_verify_axioms credited_frame
#trjitt_verify_axioms wethTransfer_spec

end Trjitt.Compile.Weth
