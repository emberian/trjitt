import Trjitt.Decompile.TokenAccount
import Trjitt.Decompile.Memory

/-!
# SPL Token Transfer over decoded account fields

`processTransfer` is the deployed program's Transfer on three distinct
accounts (source, destination, authority), written over the fields that
`TokenAccount` reads from the serialized input. It is the specification the
binary is proved to refine; the order of the checks and the error returned
by each are the binary's.

Behaviour that differs from a naive reading of the SPL Token rules:

* Only the low byte of the delegate and native tags is tested, against 1.
* A delegate debit lowers `delegatedAmount`; when it reaches zero only the
  low tag byte is cleared and the delegate key stays in place.
* The destination credit and native lamport moves wrap modulo 2⁶⁴; there is
  no overflow check.
* A 355-byte authority owned by Token-2022 is accepted as a multisig, as is
  one owned by this program. With no further signer accounts only a
  threshold of zero is met.
* A zero amount writes no balance but requires both token accounts to be
  owned by this program. A positive amount does not check their owner.
* On a delegate transfer of zero that then fails the owner check, the
  delegated amount (rewritten with its old value) and, if it was zero, the
  cleared tag byte are already in the input region.
-/

namespace Trjitt.Decompile.Token
open Sbpf Layout

/-- A `ProgramError`: a built-in variant, or `Custom` with the program's code. -/
inductive Error where
  | custom (code : UInt64)
  | builtin (variant : UInt64)
  deriving DecidableEq, Repr

/-- The binary keeps an error in two registers: the variant, and the code of `Custom`. -/
def Error.ofRegs (variant code : UInt64) : Error :=
  if variant = 0 then .custom code else .builtin variant

namespace Error
def invalidAccountData : Error := builtin 3
def incorrectProgramId : Error := builtin 6
def missingRequiredSignature : Error := builtin 7
def uninitializedAccount : Error := builtin 9
def insufficientFunds : Error := custom 1
def mintMismatch : Error := custom 3
def ownerMismatch : Error := custom 4
def accountFrozen : Error := custom 17
end Error

/-- The run ends successfully, or with an error and the input region as it
was left at that point. -/
inductive Result where
  | ok (out : ByteArray)
  | err (e : Error) (out : ByteArray)

/-- Headers of three non-duplicate accounts, the first two 165-byte token accounts. -/
abbrev srcHeader : Nat := first
abbrev dstHeader : Nat := after srcHeader 165
abbrev authHeader : Nat := after dstHeader 165

/-- The instruction data follows the authority's variable-length data. -/
def ixData (b : ByteArray) : Nat := next b authHeader + 8

theorem ixData_eq (b : ByteArray) :
    ixData b = aligned (readMeta b authHeader).dataLen.toNat + 31360 := by
  have h : aligned 165 = 168 := rfl
  simp only [ixData, next, readMeta, after, data, lengthField, h, srcHeader, dstHeader, authHeader,
    first]

def amountArg (b : ByteArray) : UInt64 := readU64LE b (ixData b + 1)

/-- Authority validation with no signer accounts after the authority. -/
def checkAuthority (b : ByteArray) : Option Error :=
  let auth := readMeta b authHeader
  if auth.multisigShaped then
    let ms := readMultisig b (data authHeader)
    if ms.initialized ≠ 1 then
      some (if ms.initialized = 0 then .uninitializedAccount else .invalidAccountData)
    else if ms.m = 0 then none
    else some .missingRequiredSignature
  else if auth.signer = 0 then some .missingRequiredSignature
  else none

/-- The delegate's allowance is lowered by the amount; at zero the low byte of
the delegate tag is cleared. -/
def delegateDebit (b : ByteArray) : ByteArray :=
  let src := readAccount b (data srcHeader)
  let amt := amountArg b
  let d := writeBytesLE b (data srcHeader + Account.delegatedAmountAt) .b8 (src.delegatedAmount - amt)
  if src.delegatedAmount = amt then writeBytesLE d (data srcHeader + Account.delegateTagAt) .b1 0
  else d

/-- Moves the tokens, and the lamports of a native account, in `d`. -/
def moveTokens (b d : ByteArray) : ByteArray :=
  let amt := amountArg b
  let src := readAccount b (data srcHeader)
  let dst := readAccount b (data dstHeader)
  let d := writeBytesLE d (data srcHeader + Account.amountAt) .b8 (src.amount - amt)
  let d := writeBytesLE d (data dstHeader + Account.amountAt) .b8 (dst.amount + amt)
  if src.isNative then
    let d := writeBytesLE d (srcHeader + 72) .b8 ((readMeta b srcHeader).lamports - amt)
    writeBytesLE d (dstHeader + 72) .b8 ((readMeta b dstHeader).lamports + amt)
  else d

/-- A zero amount moves nothing and checks the program owner of both token
accounts instead. `d` is the input region after any delegate bookkeeping. -/
def settle (b d : ByteArray) : Result :=
  if amountArg b = 0 then
    if (readMeta b srcHeader).programOwner = tokenProgram ∧
        (readMeta b dstHeader).programOwner = tokenProgram then .ok d
    else .err .incorrectProgramId d
  else .ok (moveTokens b d)

/-- Authority validation, then `k`. -/
def withAuthority (b : ByteArray) (k : Result) : Result :=
  match checkAuthority b with
  | some e => .err e b
  | none => k

/-- A delegate debit after the delegate's authority is validated. -/
def delegateStep (b : ByteArray) : Result :=
  if (readAccount b (data srcHeader)).delegatedAmount < amountArg b then .err .insufficientFunds b
  else settle b (delegateDebit b)

def processTransfer (b : ByteArray) : Result :=
  let src := readAccount b (data srcHeader)
  let dst := readAccount b (data dstHeader)
  let auth := readMeta b authHeader
  let amt := amountArg b
  if src.state > 2 then .err .invalidAccountData b
  else if src.state = 0 then .err .uninitializedAccount b
  else if dst.state > 2 then .err .invalidAccountData b
  else if dst.state = 0 then .err .uninitializedAccount b
  else if src.state = 2 ∨ dst.state = 2 then .err .accountFrozen b
  else if src.amount < amt then .err .insufficientFunds b
  else if src.mint ≠ dst.mint then .err .mintMismatch b
  else if src.hasDelegate ∧ src.delegate = auth.key then withAuthority b (delegateStep b)
  else if src.owner ≠ auth.key then .err .ownerMismatch b
  else withAuthority b (settle b b)

/-- A serialized Transfer with three non-duplicate accounts whose first two
have the 165-byte token account length. These are the facts the program
dispatches on before the Transfer logic; everything else is checked by the
program and covered by `processTransfer`. -/
structure Input (b : ByteArray) : Prop where
  bounded : base.toNat + b.size < UInt64.size
  size : ixData b + 9 ≤ b.size
  /-- The low byte of the account count; the program reads no other. -/
  count : b.get! 0 = 3
  srcLen : (readMeta b srcHeader).dataLen = 165
  dstFresh : b.get! dstHeader = 255
  dstLen : (readMeta b dstHeader).dataLen = 165
  authFresh : b.get! authHeader = 255
  /-- Longer instruction data is accepted and the rest ignored. -/
  ixLen : 9 ≤ readU64LE b (ixData b - 8)
  tag : b.get! (ixData b) = 3

/-! ## Reading fields through the program's stores -/

section Frame
variable (d : ByteArray) (i j : Nat) (v : UInt64)

theorem read64_w8 (h : i + 8 ≤ j ∨ j + 8 ≤ i) :
    readU64LE (writeBytesLE d i .b8 v) j = readU64LE d j :=
  Ir.readU64LE_writeBytesLE_disjoint d i j .b8 v h

theorem read64_w1 (h : i + 1 ≤ j ∨ j + 8 ≤ i) :
    readU64LE (writeBytesLE d i .b1 v) j = readU64LE d j :=
  Ir.readU64LE_writeBytesLE_disjoint d i j .b1 v h

theorem get_w8 (h : j < i ∨ i + 8 ≤ j) : (writeBytesLE d i .b8 v).get! j = d.get! j :=
  Ir.writeBytesLE_get!_out d i j .b8 v h

theorem get_w1 (h : j < i ∨ i + 1 ≤ j) : (writeBytesLE d i .b1 v).get! j = d.get! j :=
  Ir.writeBytesLE_get!_out d i j .b1 v h

theorem read32_w8 (h : i + 8 ≤ j ∨ j + 4 ≤ i) :
    readU32LE (writeBytesLE d i .b8 v) j = readU32LE d j := by
  unfold readU32LE
  repeat rw [get_w8 _ _ _ _ (by omega)]

theorem read32_w1 (h : i + 1 ≤ j ∨ j + 4 ≤ i) :
    readU32LE (writeBytesLE d i .b1 v) j = readU32LE d j := by
  unfold readU32LE
  repeat rw [get_w1 _ _ _ _ (by omega)]

theorem read64_w8_same (h : i + 8 ≤ d.size) : readU64LE (writeBytesLE d i .b8 v) i = v :=
  read64_write64 d i v h

end Frame

/-! ## The authority rule and conservation -/

/-- The authority account carries the authority of `k`: its key is `k` and it
passes the program's validation (its signature, or a multisig threshold met by
the signer accounts after it, of which this instruction has none). -/
def authorizedBy (b : ByteArray) (k : Key) : Prop :=
  (readMeta b authHeader).key = k ∧ checkAuthority b = none

/-- The destination credit does not wrap. A mint supply that bounds the sum of
its balances implies this; the program does not check it. -/
def Fits (b : ByteArray) : Prop :=
  (readAccount b (data dstHeader)).amount.toNat + (amountArg b).toNat < 2 ^ 64

/-- The bytes a successful Transfer may change: the source and destination
amounts and lamports, the source's delegated amount and the low byte of its
delegate tag. -/
def touched (j : Nat) : Prop :=
  (srcHeader + 72 ≤ j ∧ j < srcHeader + 80) ∨
  (data srcHeader + Account.amountAt ≤ j ∧ j < data srcHeader + Account.delegateTagAt + 1) ∨
  (data srcHeader + Account.delegatedAmountAt ≤ j ∧ j < data srcHeader + Account.delegatedAmountAt + 8) ∨
  (dstHeader + 72 ≤ j ∧ j < dstHeader + 80) ∨
  (data dstHeader + Account.amountAt ≤ j ∧ j < data dstHeader + Account.amountAt + 8)

theorem state_one {x : UInt8} (h₁ : ¬x > 2) (h₂ : ¬x = 0) (h₃ : ¬x = 2) : x = 1 := by
  rw [← UInt8.toNat_inj] at *
  simp only [gt_iff_lt, UInt8.lt_iff_toNat_lt] at h₁
  simp only [UInt8.toNat_zero, UInt8.toNat_one] at *
  change ¬2 < x.toNat at h₁
  change ¬x.toNat = 2 at h₃
  omega

section Success
variable {b out : ByteArray}

/-- The conditions under which Transfer succeeds, and its output. -/
theorem processTransfer_ok (h : processTransfer b = .ok out) :
    let src := readAccount b (data srcHeader)
    let dst := readAccount b (data dstHeader)
    let auth := readMeta b authHeader
    let amt := amountArg b
    src.state = 1 ∧ dst.state = 1 ∧ src.mint = dst.mint ∧ amt ≤ src.amount ∧
    checkAuthority b = none ∧
    (amt = 0 → (readMeta b srcHeader).programOwner = tokenProgram ∧
      (readMeta b dstHeader).programOwner = tokenProgram) ∧
    ((src.hasDelegate ∧ src.delegate = auth.key ∧ amt ≤ src.delegatedAmount ∧
        out = if amt = 0 then delegateDebit b else moveTokens b (delegateDebit b)) ∨
      (¬(src.hasDelegate ∧ src.delegate = auth.key) ∧ src.owner = auth.key ∧
        out = if amt = 0 then b else moveTokens b b)) := by
  intro src dst auth amt
  unfold processTransfer at h
  simp only [withAuthority, delegateStep] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i s₁ s₂ d₁ d₂ fr funds mint
  have ss : src.state = 1 := state_one s₁ s₂ (fun e => fr (.inl e))
  have ds : dst.state = 1 := state_one d₁ d₂ (fun e => fr (.inr e))
  have mint' : src.mint = dst.mint := Classical.not_not.mp mint
  have funds' : amt ≤ src.amount := UInt64.not_lt.mp funds
  split at h
  · rename_i dlg
    split at h; · cases h
    rename_i hc
    split at h; · cases h
    rename_i allow
    unfold settle at h
    split at h
    · split at h
      · cases h
        rename_i z own
        exact ⟨ss, ds, mint', funds', hc, fun _ => own,
          .inl ⟨dlg.1, dlg.2, UInt64.not_lt.mp allow, by simp [amt, z]⟩⟩
      · cases h
    · cases h
      rename_i z
      exact ⟨ss, ds, mint', funds', hc, fun e => absurd e z,
        .inl ⟨dlg.1, dlg.2, UInt64.not_lt.mp allow, by simp [amt, z]⟩⟩
  · split at h; · cases h
    rename_i dlg own
    split at h; · cases h
    rename_i hc
    unfold settle at h
    split at h
    · split at h
      · cases h
        rename_i z own'
        exact ⟨ss, ds, mint', funds', hc, fun _ => own',
          .inr ⟨dlg, Classical.not_not.mp own, by simp [amt, z]⟩⟩
      · cases h
    · cases h
      rename_i z
      exact ⟨ss, ds, mint', funds', hc, fun e => absurd e z,
        .inr ⟨dlg, Classical.not_not.mp own, by simp [amt, z]⟩⟩

theorem delegateDebit_size : (delegateDebit b).size = b.size := by
  unfold delegateDebit; dsimp only; split <;> simp [writeBytesLE_size]

theorem moveTokens_size (d : ByteArray) : (moveTokens b d).size = d.size := by
  unfold moveTokens; dsimp only; split <;> simp [writeBytesLE_size]

theorem delegateDebit_frame (j : Nat) (hj : ¬touched j) : (delegateDebit b).get! j = b.get! j := by
  have h : aligned 165 = 168 := rfl
  simp only [touched, data, srcHeader, dstHeader, after, first, Account.amountAt, Account.delegateTagAt,
    Account.delegatedAmountAt, h, Nat.reduceAdd] at hj
  unfold delegateDebit
  dsimp only
  split
  · simp (disch := omega) only [get_w1, get_w8, data, srcHeader, first, Account.delegatedAmountAt,
      Account.delegateTagAt, Nat.reduceAdd]
  · simp (disch := omega) only [get_w8, data, srcHeader, first, Account.delegatedAmountAt, Nat.reduceAdd]

theorem moveTokens_frame (d : ByteArray) (j : Nat) (hj : ¬touched j) :
    (moveTokens b d).get! j = d.get! j := by
  have h : aligned 165 = 168 := rfl
  simp only [touched, data, srcHeader, dstHeader, after, first, Account.amountAt, Account.delegateTagAt,
    Account.delegatedAmountAt, h, Nat.reduceAdd] at hj
  have h : aligned 165 = 168 := rfl
  unfold moveTokens
  dsimp only
  split <;> simp (disch := omega) only [get_w8, data, srcHeader, dstHeader, after, first, h,
    Account.amountAt]

/-- Reads of the destination account and the authority are unaffected by the
delegate bookkeeping and the token move, except the destination amount. -/
theorem dst_after (d : ByteArray) (hd : authHeader ≤ d.size) :
    let dst := readAccount d (data dstHeader)
    let dst' := readAccount (moveTokens b d) (data dstHeader)
    dst'.mint = dst.mint ∧ dst'.owner = dst.owner ∧ dst'.delegateTag = dst.delegateTag ∧
    dst'.delegate = dst.delegate ∧ dst'.state = dst.state ∧ dst'.closeTag = dst.closeTag ∧
    dst'.closeAuthority = dst.closeAuthority ∧
    dst'.amount = (readAccount b (data dstHeader)).amount + amountArg b := by
  have h : aligned 165 = 168 := rfl
  simp only [authHeader, dstHeader, srcHeader, after, first, data, h, Nat.reduceAdd] at hd
  unfold moveTokens
  dsimp only
  split <;> simp (disch := (try simp only [writeBytesLE_size]); omega) only [readAccount, readKey, data,
    dstHeader, srcHeader, after, first, h, Account.amountAt, read64_w8, read32_w8, get_w8, read64_w8_same,
    Nat.reduceAdd, and_self]

theorem src_amount_after (d : ByteArray) (hd : authHeader ≤ d.size) :
    (readAccount (moveTokens b d) (data srcHeader)).amount =
      (readAccount b (data srcHeader)).amount - amountArg b := by
  have h : aligned 165 = 168 := rfl
  simp only [authHeader, dstHeader, srcHeader, after, first, data, h, Nat.reduceAdd] at hd
  unfold moveTokens
  dsimp only
  split <;> simp (disch := (try simp only [writeBytesLE_size]); omega) only [readAccount, data,
    dstHeader, srcHeader, after, first, h, Account.amountAt, read64_w8, read64_w8_same, Nat.reduceAdd]

theorem delegateDebit_reads (_hb : authHeader ≤ b.size) :
    let s := readAccount b (data srcHeader)
    let s' := readAccount (delegateDebit b) (data srcHeader)
    s'.amount = s.amount ∧ readAccount (delegateDebit b) (data dstHeader) =
      readAccount b (data dstHeader) := by
  have h : aligned 165 = 168 := rfl
  unfold delegateDebit
  dsimp only
  split <;> simp (disch := omega) only [readAccount, readKey, data, dstHeader, srcHeader, after, first, h,
    Account.delegatedAmountAt, Account.delegateTagAt, read64_w8, read64_w1, read32_w8,
    read32_w1, get_w8, get_w1, Nat.reduceAdd, and_self]

/-- A successful Transfer satisfies the per-account authority rule for both
token accounts, conserves their total amount and changes no byte outside
`touched`. The destination rule needs `Fits`: without it the credit wraps
and the destination amount decreases. -/
theorem processTransfer_rule (hb : authHeader ≤ b.size) (h : processTransfer b = .ok out)
    (fit : Fits b) :
    let src := readAccount b (data srcHeader)
    let dst := readAccount b (data dstHeader)
    let src' := readAccount out (data srcHeader)
    let dst' := readAccount out (data dstHeader)
    AcctRule (authorizedBy b) src src' ∧ AcctRule (authorizedBy b) dst dst' ∧
    src'.amount.toNat + dst'.amount.toNat = src.amount.toNat + dst.amount.toNat ∧
    out.size = b.size ∧ ∀ j, ¬touched j → out.get! j = b.get! j := by
  intro src dst src' dst'
  obtain ⟨_, _, _, funds, hc, _, path⟩ := processTransfer_ok h
  change amountArg b ≤ src.amount at funds
  have hdd : authHeader ≤ (delegateDebit b).size := by rw [delegateDebit_size]; exact hb
  have dd := delegateDebit_reads hb
  -- The amounts after the run, in both branches.
  have amounts : src'.amount = src.amount - amountArg b ∧ dst'.amount = dst.amount + amountArg b ∧
      (dst'.mint = dst.mint ∧ dst'.owner = dst.owner ∧ dst'.delegateTag = dst.delegateTag ∧
        dst'.delegate = dst.delegate ∧ dst'.state = dst.state ∧ dst'.closeTag = dst.closeTag ∧
        dst'.closeAuthority = dst.closeAuthority) := by
    rcases path with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> by_cases z : amountArg b = 0 <;> simp only [z, ite_true,
      ite_false, src', dst', src, dst]
    · simp [dd.1, dd.2]
    · have := dst_after (b := b) (delegateDebit b) hdd
      rw [dd.2] at this
      exact ⟨by rw [src_amount_after _ hdd], this.2.2.2.2.2.2.2, this.1, this.2.1, this.2.2.1,
        this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2.1⟩
    · simp
    · have := dst_after (b := b) b hb
      exact ⟨src_amount_after _ hb, this.2.2.2.2.2.2.2, this.1, this.2.1, this.2.2.1,
        this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2.1⟩
  obtain ⟨sa, da, dk⟩ := amounts
  have fit' : dst.amount.toNat + (amountArg b).toNat < 2 ^ 64 := fit
  have dsum : dst'.amount.toNat = dst.amount.toNat + (amountArg b).toNat := by
    rw [da, UInt64.toNat_add, Nat.mod_eq_of_lt fit']
  have ssub : src'.amount.toNat = src.amount.toNat - (amountArg b).toNat := by
    rw [sa, UInt64.toNat_sub_of_le _ _ funds]
  have hle := UInt64.le_iff_toNat_le.mp funds
  refine ⟨?_, .inl ⟨dk.1, dk.2.1, dk.2.2.1, dk.2.2.2.1, dk.2.2.2.2.2.1, dk.2.2.2.2.2.2,
    dk.2.2.2.2.1, by omega⟩, by omega, ?_, ?_⟩
  · rcases path with ⟨dlg, key, _⟩ | ⟨_, own, _⟩
    · exact .inr (.inr (.inl ⟨dlg, key.symm, hc⟩))
    · exact .inr (.inl ⟨own.symm, hc⟩)
  · rcases path with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> split <;>
      simp [moveTokens_size, delegateDebit_size]
  · intro j hj
    rcases path with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> split <;>
      simp [moveTokens_frame _ _ hj, delegateDebit_frame _ hj]

end Success

#trjitt_verify_axioms processTransfer_ok
#trjitt_verify_axioms processTransfer_rule

end Trjitt.Decompile.Token
