import Trjitt.Decompile.Layout

/-!
# SPL Token accounts read from the serialized input

Field names follow the SPL Token `Account` and `Multisig` layouts. Keys are
read as four little-endian words, which is how the program compares them.
Optional fields keep their four-byte tag. The program itself tests only the
low byte of a tag; `hasDelegate`, `isNative` and `hasCloseAuthority` say
exactly that.

`AcctRule` is the per-account authority rule downstream token models assume:
an account either keeps its mint, owner, delegate and close authority and
does not lose tokens, or one of its authorities approved the instruction.
-/

namespace Trjitt.Decompile.Token
open Sbpf Layout

/-- A 32-byte public key as four little-endian words. -/
structure Key where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving DecidableEq, Repr

def readKey (b : ByteArray) (i : Nat) : Key :=
  ⟨readU64LE b i, readU64LE b (i + 8), readU64LE b (i + 16), readU64LE b (i + 24)⟩

/-- `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` -/
def tokenProgram : Key :=
  ⟨10637895772709248262, 12428223917890587609, 10463932726783620124, 12178014311288245306⟩

/-- `TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb` -/
def token2022Program : Key :=
  ⟨16037166466943343878, 15766377600162546200, 2814109315776649910, 18197816669093084670⟩

/-- The header of a non-duplicate serialized account. -/
structure Meta where
  signer : UInt8
  writable : UInt8
  key : Key
  programOwner : Key
  lamports : UInt64
  dataLen : UInt64
  deriving DecidableEq, Repr

def readMeta (b : ByteArray) (header : Nat) : Meta where
  signer := b.get! (header + 1)
  writable := b.get! (header + 2)
  key := readKey b (header + 8)
  programOwner := readKey b (header + 40)
  lamports := readU64LE b (header + 72)
  dataLen := readU64LE b (lengthField header)

/-- The 165-byte SPL Token account. -/
structure Account where
  mint : Key
  owner : Key
  amount : UInt64
  delegateTag : UInt32
  delegate : Key
  state : UInt8
  nativeTag : UInt32
  nativeReserve : UInt64
  delegatedAmount : UInt64
  closeTag : UInt32
  closeAuthority : Key
  deriving DecidableEq, Repr

/-- Field offsets inside the account data. -/
abbrev Account.amountAt : Nat := 64
abbrev Account.delegateTagAt : Nat := 72
abbrev Account.stateAt : Nat := 108
abbrev Account.nativeTagAt : Nat := 109
abbrev Account.delegatedAmountAt : Nat := 121

def readAccount (b : ByteArray) (i : Nat) : Account where
  mint := readKey b i
  owner := readKey b (i + 32)
  amount := readU64LE b (i + 64)
  delegateTag := readU32LE b (i + 72)
  delegate := readKey b (i + 76)
  state := b.get! (i + 108)
  nativeTag := readU32LE b (i + 109)
  nativeReserve := readU64LE b (i + 113)
  delegatedAmount := readU64LE b (i + 121)
  closeTag := readU32LE b (i + 129)
  closeAuthority := readKey b (i + 133)

namespace Account
variable (a : Account)

def hasDelegate : Prop := a.delegateTag.toUInt8 = 1
def isNative : Prop := a.nativeTag.toUInt8 = 1
def hasCloseAuthority : Prop := a.closeTag.toUInt8 = 1

instance : Decidable a.hasDelegate := by unfold hasDelegate; infer_instance
instance : Decidable a.isNative := by unfold isNative; infer_instance
instance : Decidable a.hasCloseAuthority := by unfold hasCloseAuthority; infer_instance

end Account

/-- The 355-byte SPL Token multisig header. -/
structure Multisig where
  m : UInt8
  n : UInt8
  initialized : UInt8
  deriving DecidableEq, Repr

def readMultisig (b : ByteArray) (i : Nat) : Multisig :=
  ⟨b.get! i, b.get! (i + 1), b.get! (i + 2)⟩

/-- An account the program treats as a multisig authority. -/
def Meta.multisigShaped (a : Meta) : Prop :=
  a.dataLen = 355 ∧ (a.programOwner = token2022Program ∨ a.programOwner = tokenProgram)

instance (a : Meta) : Decidable a.multisigShaped := by unfold Meta.multisigShaped; infer_instance

/-- The per-account authority rule of downstream SPL Token models.
`authorized k` means the instruction carries the authority of key `k`. -/
def AcctRule (authorized : Key → Prop) (pre post : Account) : Prop :=
  (post.mint = pre.mint ∧ post.owner = pre.owner ∧
    post.delegateTag = pre.delegateTag ∧ post.delegate = pre.delegate ∧
    post.closeTag = pre.closeTag ∧ post.closeAuthority = pre.closeAuthority ∧
    post.state = pre.state ∧ pre.amount.toNat ≤ post.amount.toNat) ∨
  authorized pre.owner ∨
  (pre.hasDelegate ∧ authorized pre.delegate) ∨
  (pre.hasCloseAuthority ∧ authorized pre.closeAuthority)

/-! Low-byte facts used to read tags the way the program does. -/

theorem shl_toUInt8 (x : UInt8) (s : UInt32) (h₁ : 8 ≤ s.toNat) (h₂ : s.toNat < 32) :
    (x.toUInt32 <<< s).toUInt8 = 0 := by
  apply UInt8.toNat_inj.mp
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.shiftLeft_eq,
    UInt8.toNat_zero]
  rw [Nat.mod_eq_of_lt h₂]
  obtain ⟨k, hk⟩ : ∃ k, s.toNat = k + 8 := ⟨s.toNat - 8, by omega⟩
  rw [hk, Nat.pow_add, ← Nat.mul_assoc, Nat.mod_mod_of_dvd _ (by decide : 2^8 ∣ 2^32)]
  exact Nat.mul_mod_left _ _

@[simp] theorem readU32LE_toUInt8 (b : ByteArray) (i : Nat) : (readU32LE b i).toUInt8 = b.get! i := by
  unfold readU32LE
  simp [UInt32.toUInt8_or, shl_toUInt8]

#trjitt_verify_axioms readU32LE_toUInt8
end Trjitt.Decompile.Token
