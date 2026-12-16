import Trjitt.Decompile.Transfer
import Trjitt.Decompile.Memory

/-!
# SPL Token Transfer on the three-account owner path

The byte and input checks are decidable. A successful check packages the
relocator and verifier equations with the premises of the generated theorem.
No assumptions about other instructions, syscall results or register
liveness have to be supplied by its caller.
-/

namespace Trjitt.Decompile.SplToken
open Sbpf

/-- Amounts start at byte 64 of each serialized 165-byte token account. -/
abbrev src : Nat := 96 + 64
abbrev dst : Nat := 10600 + 64
def amount (b : ByteArray) := readU64LE b 31361
def balance (b : ByteArray) (i : Nat) := (readU64LE b i).toNat

/-- The generated memory component, exposed independently of the registers. -/
theorem transfer_data (b : ByteArray) (sp : UInt64) :
    (transfer b sp).data =
      write64 (write64 b src (readU64LE b src - amount b)) dst (readU64LE b dst + amount b) :=
  rfl

theorem tag_and_funds {b : ByteArray} (h : transferGuard b) :
    b.get! 31360 = 3 ∧ amount b ≤ readU64LE b src := by
  unfold transferGuard at h
  obtain ⟨_, _, _, _, _, _, _, _, tag, _, _, _, _, _, _, funds, _⟩ := h
  refine ⟨?_, UInt64.not_lt.mp (of_decide_eq_false funds)⟩
  have ht : (b.get! 31360).toUInt64 = 3 := by simpa using tag
  simpa using congrArg UInt64.toUInt8 ht

theorem transfer_untouched (b : ByteArray) (sp : UInt64) (j : Nat)
    (hs : ¬within64 src j) (hd : ¬within64 dst j) :
    (transfer b sp).data.get! j = b.get! j := by
  rw [transfer_data, write64_outside _ _ hd, write64_outside _ _ hs]

/-- This instruction has no mint account argument. Any supply word present
in a disjoint frame is preserved, including the eight bytes at mint + 36. -/
theorem transfer_supply (b : ByteArray) (sp : UInt64) (mint : Nat)
    (hs : mint + 44 ≤ src ∨ src + 8 ≤ mint + 36)
    (hd : mint + 44 ≤ dst ∨ dst + 8 ≤ mint + 36) :
    readU64LE (transfer b sp).data (mint + 36) = readU64LE b (mint + 36) := by
  rw [transfer_data]
  unfold write64
  rw [Ir.readU64LE_writeBytesLE_disjoint _ _ _ _ _ hd.symm,
      Ir.readU64LE_writeBytesLE_disjoint _ _ _ _ _ hs.symm]

/-- Arithmetic is modular in the binary. The upper bound converts the
destination credit to a statement in the natural numbers. -/
def Fits (b : ByteArray) := balance b dst + (amount b).toNat < 2 ^ 64

def Conserves (b out : ByteArray) : Prop :=
  balance out src = balance b src - (amount b).toNat ∧
  balance out dst = balance b dst + (amount b).toNat ∧
  balance out src + balance out dst = balance b src + balance b dst

theorem transfer_conserves {b : ByteArray} (sp : UInt64)
    (h : transferGuard b) (fit : Fits b) : Conserves b (transfer b sp).data := by
  have hs : src + 8 ≤ b.size := Nat.le_trans (by decide) h.1
  have hd : dst + 8 ≤ b.size := Nat.le_trans (by decide) h.1
  have hf := (tag_and_funds h).2
  unfold Fits balance at fit
  unfold Conserves balance
  rw [transfer_data, read64_write64 _ dst _ (by rwa [write64_size])]
  have keep : ∀ (x : ByteArray) (v : UInt64),
      readU64LE (write64 x dst v) src = readU64LE x src :=
    fun _ _ => Ir.readU64LE_writeBytesLE_disjoint _ _ _ .b8 _ (by decide)
  rw [keep, read64_write64 _ _ _ hs, uint64_sub_toNat_of_le hf,
      UInt64.toNat_add, Nat.mod_eq_of_lt fit]
  have := UInt64.le_iff_toNat_le.mp hf
  omega

def accounts (x y : UInt64) (frame : View) :=
  (cell64 src x).sep ((cell64 dst y).sep frame)

/-- A framed triple for the generated function. The frame may depend on
arbitrary other bytes, provided its view owns them. -/
theorem transfer_frame {b : ByteArray} (sp : UInt64) {x y : UInt64} {frame : View}
    (h : (accounts x y frame).holds b) :
    (accounts (x - amount b) (y + amount b) frame).holds (transfer b sp).data := by
  rw [transfer_data, h.2.1.2, h.2.2.2.1.2]
  have h₁ := write64_frame (x - amount b) h
  have h₂ := write64_frame (y + amount b) h₁.2.2
  refine ⟨h.1, (cell64 src (x - amount b)).transport (write64_size ..) ?_ h₁.2.1, h₂⟩
  exact fun j hj => write64_outside _ _ (fun hd => h.1 j hj (.inl hd))

/-- Checked evidence about an ELF and a particular input. The bytes are
compared after relocation, using the same strict verifier as the benchmark. -/
structure Certificate (elf b : ByteArray) where
  image : LoadedElf
  prog : VerifiedProgram
  loaded : parseElf elf = .ok image
  version : image.version = .v0
  start : image.entryPc = 225
  verified : verifyProgram image.version image.text image.entryPc = .ok prog
  code : transferCode image.text
  input : transferGuard b

def certify (elf b : ByteArray) : Except String (Certificate elf b) := do
  match hl : parseElf elf with
  | .error _ => throw "ELF relocation failed"
  | .ok image =>
    if hv : image.version = .v0 then
      if he : image.entryPc = 225 then
        if hc : transferCode image.text then
          if hi : transferGuard b then
            match hp : verifyProgram image.version image.text image.entryPc with
            | .ok p => return ⟨image, p, hl, hv, he, hp, hc, hi⟩
            | .error _ => throw "sBPF verification failed"
          else throw "input leaves the certified Transfer path"
        else throw "relocated text does not match the certified path"
      else throw "unexpected entry PC"
    else throw "unexpected sBPF version"

variable {elf b : ByteArray}

theorem Certificate.run (c : Certificate elf b) (sp : UInt64)
    (sys : SyscallHandler) (f : VmState) (cu : Int64) (fuel : Nat)
    (stack : StackBelow f) (budget : 76 ≤ cu.toInt) :
    runFuel c.prog sys (fuel + 76) ((entry c.prog.entryPc b sp).vm f cu) =
      .halt .ok ((transfer b sp).vm f (cu - 76)) := by
  have hv := c.verified
  rw [c.version] at hv
  obtain ⟨hd, he, cfg⟩ := decoded_strict hv
  rw [he, c.start]
  exact transfer_returns sp hd c.code c.input sys f cu fuel stack (by rw [cfg]; rfl) budget

/-- The balance theorem and byte frame at the reference machine boundary. -/
theorem Certificate.effects (c : Certificate elf b) (sp : UInt64)
    (sys : SyscallHandler) (f : VmState) (cu : Int64) (fuel : Nat)
    (stack : StackBelow f) (budget : 76 ≤ cu.toInt) (fit : Fits b) :
    ∃ out, runFuel c.prog sys (fuel + 76) ((entry c.prog.entryPc b sp).vm f cu) = .halt .ok out ∧
      out.getReg 0 = 0 ∧ out.cu = cu - 76 ∧
      out.mem = { f.mem with input := ⟨base, (transfer b sp).data, true⟩ } ∧
      Conserves b out.mem.input.data ∧
      ∀ j, ¬within64 src j → ¬within64 dst j → out.mem.input.data.get! j = b.get! j :=
  ⟨_, c.run sp sys f cu fuel stack budget, rfl, rfl, rfl, transfer_conserves sp c.input fit,
    transfer_untouched b sp⟩

#trjitt_verify_axioms certify
#trjitt_verify_axioms transfer_supply
#trjitt_verify_axioms transfer_frame
#trjitt_verify_axioms transfer_conserves
#trjitt_verify_axioms Certificate.run
#trjitt_verify_axioms Certificate.effects
end Trjitt.Decompile.SplToken
