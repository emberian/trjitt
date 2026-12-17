import Trjitt.Decompile.Checked
import Trjitt.MainnetInputs

/-!
# SPL Token TransferChecked on the four-account owner path

The pinned SPL Token program (p-token) handles TransferChecked (tag 12) with
accounts source, mint, destination and a single owner. The lifted path reads
the mint's key, its decimals and its initialized flag, checks the source and
destination against the mint and the owner, spills the source balance to one
stack slot (`sp - 2080`) and writes the two balance words. A successful check
of the ELF packages the relocator and verifier equations for every input
satisfying the guard; `CheckedInput` states a sufficient precondition over the
serialized accounts.
-/

namespace Trjitt.Decompile.SplToken
set_option maxRecDepth 48000
open Sbpf MainnetBench

open Layout

/-- Headers in the four-account ABI: a 165-byte source, an 82-byte mint, a
165-byte destination and the authority, each a first reference. -/
abbrev mintAccount := after first 165
abbrev checkedDestination := after mintAccount 82
abbrev checkedAuthority := after checkedDestination 165
abbrev checkedSrc := amountField first
abbrev checkedDst := amountField checkedDestination

/-- The amount as the path addresses it: the aligned authority length, the
fixed offset of the instruction data, and one byte for the tag. -/
def checkedAmount (b : ByteArray) : UInt64 :=
  readU64LE b (offset (base + ((readU64LE b (lengthField checkedAuthority) + 7) &&&
    18446744073709551608) + 41785) 0)

/-- The stack slot of the spill, as a displacement from the frame pointer. -/
abbrev spillSlot : UInt64 := 18446744073709549536

theorem spillSlot_eq : spillSlot = 0 - 2080 := rfl

/-- The serialized TransferChecked the trace is taken from: source 0x55 (mint 0x11,
owner 0x22, balance 1000000), mint 0x11 (supply 1000000, decimals 6, initialized),
destination 0x66 (mint 0x11, owner 0x77, balance 5), signing authority 0x22 with the
given data, and instruction data 12, 250000 as a u64, 6. -/
def transferCheckedInput (authorityData : ByteArray) : ByteArray :=
  let u64le (v : UInt64) : ByteArray :=
    ByteArray.mk ((List.range 8).toArray.map fun i => (v >>> (8 * i).toUInt64).toUInt8)
  let tokenAcct (mint owner : ByteArray) (amount : UInt64) : ByteArray :=
    mint ++ owner ++ u64le amount ++ zeroByteArray 36 ++ ByteArray.mk #[1] ++
      zeroByteArray (12 + 8 + 36)
  let mintData : ByteArray :=
    ByteArray.mk #[1, 0, 0, 0] ++ keyOf 0x22 ++ u64le 1000000 ++ ByteArray.mk #[6, 1] ++
      zeroByteArray 36
  let account (key : UInt8) (lamports : UInt64) (data : ByteArray) : SvmSyscalls.SolanaAccountInput :=
    { key := keyOf key, owner := splTokenProgramId, lamports, data }
  let authority : SvmSyscalls.SolanaAccountInput := {
    key := keyOf 0x22, owner := zeroByteArray 32, lamports := 1000000000,
    data := authorityData, isSigner := true, isWritable := false }
  (SvmSyscalls.serializeSolanaInput splTokenProgramId
    #[account 0x55 2039280 (tokenAcct (keyOf 0x11) (keyOf 0x22) 1000000),
      account 0x11 1461600 mintData,
      account 0x66 2039280 (tokenAcct (keyOf 0x11) (keyOf 0x77) 5), authority]
    (ByteArray.mk #[12] ++ u64le 250000 ++ ByteArray.mk #[6])).1

/-- The generated memory component, exposed independently of the registers. -/
theorem transferChecked_data (b : ByteArray) (sp r2 : UInt64) :
    (transferChecked b sp r2).data =
      write64 (write64 b checkedSrc (readU64LE b checkedSrc - checkedAmount b)) checkedDst
        (readU64LE b checkedDst + checkedAmount b) :=
  rfl

/-- The one spill: the source balance as read before the debit. -/
theorem transferChecked_spills (b : ByteArray) (sp r2 : UInt64) :
    transferCheckedSpills b sp r2 = [(spillSlot, readU64LE b checkedSrc)] :=
  rfl

/-- Every input byte outside the two balance words is unchanged. -/
theorem transferChecked_untouched (b : ByteArray) (sp r2 : UInt64) (j : Nat)
    (hs : ¬within64 checkedSrc j) (hd : ¬within64 checkedDst j) :
    (transferChecked b sp r2).data.get! j = b.get! j := by
  rw [transferChecked_data, write64_outside _ _ hd, write64_outside _ _ hs]

/-- Arithmetic is modular in the binary. The upper bound converts the
destination credit to a statement in the natural numbers. -/
def CheckedFits (b : ByteArray) :=
  (readU64LE b checkedDst).toNat + (checkedAmount b).toNat < 2 ^ 64

/-- Debit, credit and an unchanged sum, given the funds check of the guard. -/
theorem transferChecked_conserves {b : ByteArray} (sp r2 : UInt64)
    (size : checkedDst + 8 ≤ b.size) (funds : checkedAmount b ≤ readU64LE b checkedSrc)
    (fit : CheckedFits b) :
    let out := (transferChecked b sp r2).data
    (readU64LE out checkedSrc).toNat = (readU64LE b checkedSrc).toNat - (checkedAmount b).toNat ∧
    (readU64LE out checkedDst).toNat = (readU64LE b checkedDst).toNat + (checkedAmount b).toNat ∧
    (readU64LE out checkedSrc).toNat + (readU64LE out checkedDst).toNat =
      (readU64LE b checkedSrc).toNat + (readU64LE b checkedDst).toNat := by
  have hs : checkedSrc + 8 ≤ b.size := Nat.le_trans (by decide) size
  unfold CheckedFits at fit
  dsimp only
  rw [transferChecked_data, read64_write64 _ checkedDst _ (by rwa [write64_size])]
  have keep : ∀ (x : ByteArray) (v : UInt64),
      readU64LE (write64 x checkedDst v) checkedSrc = readU64LE x checkedSrc :=
    fun _ _ => Ir.readU64LE_writeBytesLE_disjoint _ _ _ .b8 _ (by decide)
  rw [keep, read64_write64 _ _ _ hs, uint64_sub_toNat_of_le funds,
      UInt64.toNat_add, Nat.mod_eq_of_lt fit]
  have := UInt64.le_iff_toNat_le.mp funds
  omega

/-- Checked evidence about the code, independent of the account data. The bytes are
compared after relocation, and the program is verified with the configuration the
runtime runs this ELF with (`AgaveConfig.forElf`), so `prog` is the program the
runtime executes. Discharged by `certifyChecked` on the ELF bytes. -/
structure CheckedCertificate (elf : ByteArray) where
  image : LoadedElf
  prog : VerifiedProgram
  loaded : parseElf elf = .ok image
  version : image.version = .v0
  start : image.entryPc = 225
  verified : verifyProgramWithConfig image.version image.text image.entryPc
    (AgaveConfig.forElf image) = .ok prog
  code : transferCheckedCode image.text

def certifyChecked (elf : ByteArray) : Except String (CheckedCertificate elf) := do
  match hl : parseElf elf with
  | .error _ => throw "ELF relocation failed"
  | .ok image =>
    if hv : image.version = .v0 then
      if he : image.entryPc = 225 then
        if hc : transferCheckedCode image.text then
          match hp : verifyProgramWithConfig image.version image.text image.entryPc
              (AgaveConfig.forElf image) with
          | .ok p => return ⟨image, p, hl, hv, he, hp, hc⟩
          | .error _ => throw "sBPF verification failed"
        else throw "relocated text does not match the certified TransferChecked path"
      else throw "unexpected entry PC"
    else throw "unexpected sBPF version"

variable {elf b : ByteArray}

/-- Exact reference execution from an arbitrary frame whose stack holds the spill
slot in its first frame (the caller discharges `stack` and `slot`; `scenario` does
it for the runtime's initial machine). -/
theorem CheckedCertificate.run (c : CheckedCertificate elf) (h : transferCheckedGuard b)
    (sp : UInt64) (sys : SyscallHandler) (f : VmState) (cu : Int64) (fuel : Nat)
    (stack : StackBelow f) (slot : Slot c.prog.cfg f (sp + spillSlot))
    (budget : 105 ≤ cu.toInt) (r2 : UInt64 := 0) :
    runFuel c.prog sys (fuel + 105) ((entry c.prog.entryPc b sp r2).vm f cu) =
      .halt .ok ((transferChecked b sp r2).vm (pokes f sp (transferCheckedSpills b sp r2))
        (cu - 105)) := by
  have hv := c.verified
  rw [c.version] at hv
  obtain ⟨hd, he, _⟩ := decoded_config _ hv
  rw [he, c.start]
  exact transferChecked_returns sp hd c.code h sys f cu fuel stack
    (by simpa using slot) budget

/-- Exact reference execution from the same VM initializer as the mainnet benchmark,
which is the runtime's initial machine for this ELF: r1 the input, r2 the
instruction-data address, r10 = 0x200001000. The final machine is the generated
snapshot over the initial one with the source balance spilled to 0x2000007e0. -/
theorem CheckedCertificate.scenario (c : CheckedCertificate elf)
    (h : transferCheckedGuard b)
    (sys : SyscallHandler) (cu : Int64) (fuel : Nat) (budget : 105 ≤ cu.toInt)
    (r2 : UInt64 := 0) :
    let vm := scenarioVm c.image c.prog b cu r2
    runFuel c.prog sys (fuel + 105) vm =
      .halt .ok ((transferChecked b 0x200001000 r2).vm
        (pokes vm 0x200001000 (transferCheckedSpills b 0x200001000 r2)) (cu - 105)) := by
  let vm := scenarioVm c.image c.prog b cu r2
  have hs : StackBelow vm := by
    simp only [StackBelow, vm, scenarioVm, zeroByteArray, ElfReloc.zeroByteArray_size, c.version]
    split <;> decide
  have hc : c.prog.cfg = AgaveConfig.forElf c.image := by
    have hv := c.verified
    rw [c.version] at hv
    exact (decoded_config _ hv).2.2
  have slot : Slot c.prog.cfg vm (0x200001000 + spillSlot) := by
    rw [hc]
    simp only [Slot, vm, scenarioVm, zeroByteArray, ElfReloc.zeroByteArray_size, c.version,
      AgaveConfig.forElf]
    split <;> decide
  have he : (entry c.prog.entryPc b 0x200001000 r2).vm vm cu = vm := by
    dsimp only [vm, scenarioVm]
    rw [c.version]
    rfl
  have hr := c.run h 0x200001000 sys vm cu fuel hs slot budget r2
  rw [he] at hr
  exact hr

#trjitt_verify_axioms certifyChecked
#trjitt_verify_axioms transferChecked_untouched
#trjitt_verify_axioms transferChecked_conserves
#trjitt_verify_axioms CheckedCertificate.run
#trjitt_verify_axioms CheckedCertificate.scenario
end Trjitt.Decompile.SplToken
