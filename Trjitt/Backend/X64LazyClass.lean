import Trjitt.Backend.X64Lazy
import Trjitt.AxiomGate

/-!
# Opcode classes of the lazy x86-64 scanner

`X64Lazy.scan` reads one class byte per opcode from a table that
`straightClasses` builds by decoding a probe word. This file pins the four
tables to closed literals by kernel evaluation and proves, opcode by opcode,
what the production decoder does on an arbitrary instruction word of each
class (`class_good`).
-/

namespace Trjitt.Backend.X64Lazy
open Trjitt.Sbpf Trjitt.Ir

/-- Opcode classes of sBPF v0, one byte per opcode (row = high nibble). -/
def classLit0 : ByteArray :=
  ⟨#[
    0, 0, 0, 0, 5, 7, 0, 5, 0, 0, 0, 0, 5, 0, 0, 5,
    0, 0, 0, 0, 5, 7, 0, 5, 8, 0, 0, 0, 5, 7, 0, 5,
    0, 0, 0, 0, 5, 7, 0, 5, 0, 0, 0, 0, 5, 7, 0, 5,
    0, 0, 0, 0, 3, 7, 0, 3, 0, 0, 0, 0, 5, 7, 0, 5,
    0, 0, 0, 0, 5, 7, 0, 5, 0, 0, 0, 0, 5, 7, 0, 5,
    0, 0, 0, 0, 5, 7, 0, 5, 0, 0, 0, 0, 5, 7, 0, 5,
    0, 5, 6, 6, 9, 7, 0, 10, 0, 5, 6, 6, 5, 7, 0, 5,
    0, 5, 6, 6, 9, 7, 0, 10, 0, 5, 6, 6, 5, 7, 0, 5,
    0, 0, 0, 0, 5, 1, 0, 5, 0, 0, 0, 0, 0, 2, 0, 0,
    0, 0, 0, 0, 3, 11, 0, 3, 0, 0, 0, 0, 5, 0, 0, 5,
    0, 0, 0, 0, 5, 7, 0, 5, 0, 0, 0, 0, 5, 7, 0, 5,
    0, 0, 0, 0, 5, 7, 0, 5, 0, 0, 0, 0, 5, 7, 0, 5,
    0, 0, 0, 0, 9, 7, 0, 10, 0, 0, 0, 0, 5, 7, 0, 5,
    0, 0, 0, 0, 4, 7, 0, 0, 0, 0, 0, 0, 4, 7, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

/-- Opcode classes of sBPF v1, one byte per opcode (row = high nibble). -/
def classLit1 : ByteArray :=
  ⟨#[
    0, 0, 0, 0, 5, 7, 0, 5, 0, 0, 0, 0, 5, 0, 0, 5,
    0, 0, 0, 0, 5, 7, 0, 5, 8, 0, 0, 0, 5, 7, 0, 5,
    0, 0, 0, 0, 5, 7, 0, 5, 0, 0, 0, 0, 5, 7, 0, 5,
    0, 0, 0, 0, 3, 7, 0, 3, 0, 0, 0, 0, 5, 7, 0, 5,
    0, 0, 0, 0, 5, 7, 0, 5, 0, 0, 0, 0, 5, 7, 0, 5,
    0, 0, 0, 0, 5, 7, 0, 5, 0, 0, 0, 0, 5, 7, 0, 5,
    0, 5, 6, 6, 9, 7, 0, 10, 0, 5, 6, 6, 5, 7, 0, 5,
    0, 5, 6, 6, 9, 7, 0, 10, 0, 5, 6, 6, 5, 7, 0, 5,
    0, 0, 0, 0, 5, 1, 0, 5, 0, 0, 0, 0, 0, 2, 0, 0,
    0, 0, 0, 0, 3, 11, 0, 3, 0, 0, 0, 0, 5, 0, 0, 5,
    0, 0, 0, 0, 5, 7, 0, 5, 0, 0, 0, 0, 5, 7, 0, 5,
    0, 0, 0, 0, 5, 7, 0, 5, 0, 0, 0, 0, 5, 7, 0, 5,
    0, 0, 0, 0, 9, 7, 0, 10, 0, 0, 0, 0, 5, 7, 0, 5,
    0, 0, 0, 0, 4, 7, 0, 0, 0, 0, 0, 0, 4, 7, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

/-- Opcode classes of sBPF v2, one byte per opcode (row = high nibble). -/
def classLit2 : ByteArray :=
  ⟨#[
    0, 0, 0, 0, 5, 7, 0, 5, 0, 0, 0, 0, 5, 0, 0, 5,
    0, 0, 0, 0, 5, 7, 0, 5, 0, 0, 0, 0, 5, 7, 0, 5,
    0, 0, 0, 0, 0, 7, 0, 6, 0, 0, 0, 0, 5, 7, 0, 6,
    0, 0, 0, 0, 0, 7, 5, 6, 0, 0, 0, 0, 5, 7, 5, 6,
    0, 0, 0, 0, 5, 7, 3, 5, 0, 0, 0, 0, 5, 7, 5, 5,
    0, 0, 0, 0, 5, 7, 3, 5, 0, 0, 0, 0, 5, 7, 5, 5,
    0, 0, 0, 0, 9, 7, 3, 10, 0, 0, 0, 0, 5, 7, 5, 5,
    0, 0, 0, 0, 9, 7, 3, 10, 0, 0, 0, 0, 5, 7, 5, 5,
    0, 0, 0, 0, 0, 1, 5, 6, 0, 0, 0, 0, 5, 2, 5, 6,
    0, 0, 0, 0, 0, 11, 5, 6, 0, 0, 0, 0, 5, 0, 5, 6,
    0, 0, 0, 0, 5, 7, 0, 5, 0, 0, 0, 0, 5, 7, 0, 5,
    0, 0, 0, 0, 5, 7, 5, 5, 0, 0, 0, 0, 5, 7, 5, 5,
    0, 0, 0, 0, 9, 7, 3, 10, 0, 0, 0, 0, 5, 7, 5, 5,
    0, 0, 0, 0, 0, 7, 3, 0, 0, 0, 0, 0, 4, 7, 5, 0,
    0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0,
    0, 0, 0, 0, 0, 0, 3, 5, 0, 0, 0, 0, 0, 0, 5, 0]⟩

/-- Opcode classes of sBPF v3, one byte per opcode (row = high nibble). -/
def classLit3 : ByteArray :=
  ⟨#[
    0, 0, 0, 0, 5, 7, 0, 5, 0, 0, 0, 0, 5, 0, 0, 5,
    0, 0, 0, 0, 5, 7, 7, 5, 8, 0, 0, 0, 5, 7, 7, 5,
    0, 0, 0, 0, 5, 7, 7, 5, 0, 0, 0, 0, 5, 7, 7, 5,
    0, 0, 0, 0, 3, 7, 7, 3, 0, 0, 0, 0, 5, 7, 7, 5,
    0, 0, 0, 0, 5, 7, 7, 5, 0, 0, 0, 0, 5, 7, 7, 5,
    0, 0, 0, 0, 5, 7, 7, 5, 0, 0, 0, 0, 5, 7, 7, 5,
    0, 5, 6, 6, 9, 7, 7, 10, 0, 5, 6, 6, 5, 7, 7, 5,
    0, 5, 6, 6, 9, 7, 7, 10, 0, 5, 6, 6, 5, 7, 7, 5,
    0, 0, 0, 0, 5, 1, 0, 5, 0, 0, 0, 0, 0, 2, 0, 0,
    0, 0, 0, 0, 3, 11, 0, 3, 0, 0, 0, 0, 5, 0, 0, 5,
    0, 0, 0, 0, 5, 7, 7, 5, 0, 0, 0, 0, 5, 7, 7, 5,
    0, 0, 0, 0, 5, 7, 7, 5, 0, 0, 0, 0, 5, 7, 7, 5,
    0, 0, 0, 0, 9, 7, 7, 10, 0, 0, 0, 0, 5, 7, 7, 5,
    0, 0, 0, 0, 4, 7, 7, 0, 0, 0, 0, 0, 4, 7, 7, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

set_option maxRecDepth 100000 in
theorem straightClasses_v0 : straightClasses .v0 = classLit0 := by decide +kernel
set_option maxRecDepth 100000 in
theorem straightClasses_v1 : straightClasses .v1 = classLit1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem straightClasses_v2 : straightClasses .v2 = classLit2 := by decide +kernel
set_option maxRecDepth 100000 in
theorem straightClasses_v3 : straightClasses .v3 = classLit3 := by decide +kernel

theorem classes_v0 : classes .v0 = classLit0 := straightClasses_v0
theorem classes_v1 : classes .v1 = classLit1 := straightClasses_v1
theorem classes_v2 : classes .v2 = classLit2 := straightClasses_v2
theorem classes_v3 : classes .v3 = classLit3 := straightClasses_v3

/-- Class of an immediate ALU operation: `3` needs a nonzero divisor,
    `9` a shift amount below the operand width, `5` has no operand check. -/
def aluClass : AluOp → Nat
  | .div | .mod | .sdiv | .smod => 3
  | .lsh | .rsh | .arsh => 9
  | _ => 5

/-- The instruction decoded from word `w` has the constructor that class `k`
    stands for and carries the word's own register, offset and immediate fields. -/
def Shape (k : Nat) (w : RawWord) : Insn → Prop
  | .ldx _ d s _ => k = 5 ∧ d = w.dst ∧ s = w.src
  | .alu32Reg _ d s => k = 5 ∧ d = w.dst ∧ s = w.src
  | .alu64Reg _ d s => k = 5 ∧ d = w.dst ∧ s = w.src
  | .alu32Imm op d imm =>
    k = aluClass op ∧ d = w.dst ∧ (imm = Int32.ofUInt32 w.imm ∨ k = 5)
  | .alu64Imm op d imm =>
    k = (if aluClass op = 9 then 10 else aluClass op) ∧ d = w.dst ∧
      (imm = Int32.ofUInt32 w.imm ∨ k = 5)
  | .stx _ d s _ => k = 6 ∧ d = w.dst ∧ s = w.src
  | .stImm _ d _ _ => k = 6 ∧ d = w.dst
  | .ja off => k = 7 ∧ off = w.off
  | .jcc64Imm _ d off _ => k = 7 ∧ d = w.dst ∧ off = w.off
  | .jcc32Imm _ d off _ => k = 7 ∧ d = w.dst ∧ off = w.off
  | .jcc64Reg _ d s off => k = 7 ∧ d = w.dst ∧ s = w.src ∧ off = w.off
  | .jcc32Reg _ d s off => k = 7 ∧ d = w.dst ∧ s = w.src ∧ off = w.off
  | _ => False

/-- What class byte `k` guarantees about the word `w` read at `pc`. The
    classes whose decoding inspects operands (`call`, `callx`, `endian`,
    `wide`, `exit`) pin the opcode; every other valid class pins the decoded
    instruction up to its operation. -/
def Good (ver : Version) (text : ByteArray) (pc : Nat) (w : RawWord) (k : UInt8) : Prop :=
  match k.toNat with
  | 0 => True
  | 1 => w.opc = 0x85
  | 2 => w.opc = 0x8d
  | 4 => (w.opc = 0xd4 ∧ ver.disableLe = false) ∨ w.opc = 0xdc
  | 8 => w.opc = 0x18 ∧ ver.disableLddw = false
  | 11 => w.opc = 0x95
  | k' => ∃ insn, decodeAtWithMode ver text pc ver.staticSyscalls = .ok insn ∧ Shape k' w insn

theorem forall_lt_succ {P : Nat → Prop} {n : Nat} (h0 : P n) (h : ∀ k, k < n → P k) :
    ∀ k, k < n + 1 → P k := by
  intro k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h' | h'
  · exact h k h'
  · exact h' ▸ h0

/-- Split `∀ k < 256, P k` into its 256 instances. -/
local macro "enum_bytes" : tactic => `(tactic|
  ((iterate 256 (refine forall_lt_succ ?_ ?_; rotate_left));
   (first | exact fun _ h => absurd h (Nat.not_lt_zero _) | skip)))

/-- Close one opcode instance of `Good`: the class byte and the decoder both
    reduce by evaluation once the opcode is a literal. -/
local macro "good_case " hkey:ident hread:ident : tactic => `(tactic| first
  | exact trivial
  | exact rfl
  | exact ⟨rfl, rfl⟩
  | exact Or.inr rfl
  | exact Or.inl ⟨rfl, rfl⟩
  | exact ⟨_, ($hkey _ $hread).trans rfl, by
      first
        | exact ⟨rfl, rfl⟩
        | exact ⟨rfl, rfl, rfl⟩
        | exact ⟨rfl, rfl, rfl, rfl⟩
        | exact ⟨rfl, rfl, Or.inl rfl⟩
        | exact ⟨rfl, rfl, Or.inr rfl⟩⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem class_good_v0 (text : ByteArray) (pc : Nat) :
    ∀ k, k < 256 → ∀ (dst src : UInt8) (off : Int16) (imm : UInt32),
      readRawWord text pc = some ⟨UInt8.ofNat k, dst, src, off, imm⟩ →
      Good .v0 text pc ⟨UInt8.ofNat k, dst, src, off, imm⟩ ((classes .v0).get! k) := by
  rw [classes_v0]
  have hkey : ∀ w : RawWord, readRawWord text pc = some w →
      decodeAtWithMode .v0 text pc Version.v0.staticSyscalls = _ :=
    fun w h => by rw [decodeAtWithMode, h]
  enum_bytes
  all_goals (intro dst src off imm hread; good_case hkey hread)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem class_good_v1 (text : ByteArray) (pc : Nat) :
    ∀ k, k < 256 → ∀ (dst src : UInt8) (off : Int16) (imm : UInt32),
      readRawWord text pc = some ⟨UInt8.ofNat k, dst, src, off, imm⟩ →
      Good .v1 text pc ⟨UInt8.ofNat k, dst, src, off, imm⟩ ((classes .v1).get! k) := by
  rw [classes_v1]
  have hkey : ∀ w : RawWord, readRawWord text pc = some w →
      decodeAtWithMode .v1 text pc Version.v1.staticSyscalls = _ :=
    fun w h => by rw [decodeAtWithMode, h]
  enum_bytes
  all_goals (intro dst src off imm hread; good_case hkey hread)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem class_good_v2 (text : ByteArray) (pc : Nat) :
    ∀ k, k < 256 → ∀ (dst src : UInt8) (off : Int16) (imm : UInt32),
      readRawWord text pc = some ⟨UInt8.ofNat k, dst, src, off, imm⟩ →
      Good .v2 text pc ⟨UInt8.ofNat k, dst, src, off, imm⟩ ((classes .v2).get! k) := by
  rw [classes_v2]
  have hkey : ∀ w : RawWord, readRawWord text pc = some w →
      decodeAtWithMode .v2 text pc Version.v2.staticSyscalls = _ :=
    fun w h => by rw [decodeAtWithMode, h]
  enum_bytes
  all_goals (intro dst src off imm hread; good_case hkey hread)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem class_good_v3 (text : ByteArray) (pc : Nat) :
    ∀ k, k < 256 → ∀ (dst src : UInt8) (off : Int16) (imm : UInt32),
      readRawWord text pc = some ⟨UInt8.ofNat k, dst, src, off, imm⟩ →
      Good .v3 text pc ⟨UInt8.ofNat k, dst, src, off, imm⟩ ((classes .v3).get! k) := by
  rw [classes_v3]
  have hkey : ∀ w : RawWord, readRawWord text pc = some w →
      decodeAtWithMode .v3 text pc Version.v3.staticSyscalls = _ :=
    fun w h => by rw [decodeAtWithMode, h]
  enum_bytes
  all_goals (intro dst src off imm hread; good_case hkey hread)


/-- The class byte the scanner reads for the word at `pc` describes what the
    production decoder returns for that word. -/
theorem class_good (ver : Version) (text : ByteArray) (pc : Nat) (w : RawWord)
    (hread : readRawWord text pc = some w) :
    Good ver text pc w ((classes ver).get! w.opc.toNat) := by
  obtain ⟨opc, dst, src, off, imm⟩ := w
  have hlt : opc.toNat < 256 := opc.toNat_lt
  have hopc : UInt8.ofNat opc.toNat = opc := UInt8.ofNat_toNat
  cases ver
  · have h := class_good_v0 text pc opc.toNat hlt dst src off imm
    rw [hopc] at h; exact h hread
  · have h := class_good_v1 text pc opc.toNat hlt dst src off imm
    rw [hopc] at h; exact h hread
  · have h := class_good_v2 text pc opc.toNat hlt dst src off imm
    rw [hopc] at h; exact h hread
  · have h := class_good_v3 text pc opc.toNat hlt dst src off imm
    rw [hopc] at h; exact h hread

#trjitt_verify_axioms straightClasses_v0
#trjitt_verify_axioms straightClasses_v1
#trjitt_verify_axioms straightClasses_v2
#trjitt_verify_axioms straightClasses_v3
#trjitt_verify_axioms class_good_v0
#trjitt_verify_axioms class_good_v1
#trjitt_verify_axioms class_good_v2
#trjitt_verify_axioms class_good_v3
#trjitt_verify_axioms class_good

end Trjitt.Backend.X64Lazy
