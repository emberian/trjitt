import Trjitt.Decompile.Token2022AtaPaths
import Trjitt.Decompile.Token2022KycPaths

/-!
# Universal static-precondition `Sbpf.runFuel` theorems for Token-2022 `TransferChecked`

For any ELF `elf` passing `Token2022Static.certify`, we prove universally
quantified `Sbpf.runFuel` theorems over all serialized inputs `b : ByteArray`
satisfying readable static preconditions over decoded `Token.Meta` and
`Token.Account` fields:

1. **`Ata170Pre srcImm dstImm b`** (`transferChecked_ata170`), covering all four
   `(srcImm, dstImm) : Bool × Bool` combinations of base 165-byte token accounts
   (`StaticPlain165`, `1651 + fuel` steps, `1791` CU) and mainnet 170-byte
   `ImmutableOwner` associated token accounts (`StaticAta170`, `1891 + fuel`
   steps, `2031` CU), where `AccountType::Account = 2` sits at `+165` followed
   by `ExtensionType::ImmutableOwner = 7` of length `0` (`[7, 0, 0, 0]`) at
   `+166..170`.
2. **`KycAta170Pre byPermDelegate b`** (`transferChecked_kyc_ata170` and
   `transferChecked_kyc_permanent_delegate`), covering a 207-byte extended mint
   with `DefaultAccountState` (tag `6`, length `1`) and `PermanentDelegate`
   (tag `12`, length `32`) paired with two 170-byte `ImmutableOwner` ATAs
   (`2871 + fuel` steps / `3011` CU when the permanent delegate transfers tokens
   out of `src` without the account owner's signature; `2863 + fuel` steps /
   `3003` CU when `src.owner` signs).

Every main theorem concludes `.halt .ok out` with `out.getReg 0 = 0`, exact
compute-unit debit, `Token2022.Balances b out.mem.input.data (Token2022.fields b) 0`
(exact `src.amount - amt`, `dst.amount + amt`, balance conservation, and mint
supply preservation), and `out.mem.input.data = Token2022.credited b 0`
(preserving every byte outside the four 4-byte header length stamps and two
8-byte balance words via `credited_untouched`). Closed pure-kernel witnesses
inhabit every static precondition.
-/

namespace Trjitt.Decompile.Token2022Static
open Sbpf MainnetBench SvmSyscalls Layout Sym Token Token2022

/-! ## Decoded account, mint, and TLV extension predicates -/

def mintDecimals (b : ByteArray) (mintH : Nat) : UInt8 :=
  b.get! (data mintH + 44)

def mintInitialized (b : ByteArray) (mintH : Nat) : UInt8 :=
  b.get! (data mintH + 45)

def mintPermDelegate (b : ByteArray) (mintH : Nat) : Key :=
  readKey b (data mintH + 175)

/-- The 5-byte Token-2022 extension suffix of a mainnet 170-byte `ImmutableOwner`
associated token account: `AccountType::Account = 2` at `+165` followed by
`ExtensionType::ImmutableOwner = 7` of length `0` at `+166..170`. -/
def IsImmutableOwnerAta (b : ByteArray) (header : Nat) : Prop :=
  b.get! (data header + 165) = 2 ∧
  readU16LE b (data header + 166) = 7 ∧
  readU16LE b (data header + 168) = 0

instance (b : ByteArray) (header : Nat) : Decidable (IsImmutableOwnerAta b header) := by
  unfold IsImmutableOwnerAta; infer_instance

/-- The extension layout of a 207-byte KYC mint: 83 zero padding bytes at
`+82..165`, `AccountType::Mint = 1` at `+165`, `DefaultAccountState` (tag `6`,
length `1`) at `+166..171`, and `PermanentDelegate` (tag `12`, length `32`) at
`+171..207`. -/
def IsKycPermDelegateMint (b : ByteArray) (mintH : Nat) : Prop :=
  (∀ k, k < 83 → b.get! (data mintH + 82 + k) = 0) ∧
  b.get! (data mintH + 165) = 1 ∧
  readU16LE b (data mintH + 166) = 6 ∧
  readU16LE b (data mintH + 168) = 1 ∧
  readU16LE b (data mintH + 171) = 12 ∧
  readU16LE b (data mintH + 173) = 32

instance (b : ByteArray) (mintH : Nat) : Decidable (IsKycPermDelegateMint b mintH) := by
  unfold IsKycPermDelegateMint; infer_instance

/-- Static precondition common to all four-account Token-2022 `TransferChecked`
paths (tag `12`, `0`-byte non-multisig signer authority, initialized non-native
accounts owned by `token2022Program`, matching mint keys and decimals,
sufficient source funds, and non-overflowing destination credit). -/
structure CommonPre (srcLen mintLen dstLen : UInt64)
    (mintH dstH authH ix : Nat) (b : ByteArray) : Prop where
  size : b.size = ix + 42
  count : readU64LE b 0 = 4
  freshSrc : b.get! first = 255
  freshMint : b.get! mintH = 255
  freshDst : b.get! dstH = 255
  freshAuth : b.get! authH = 255
  execFlags :
    b.get! 11 = 0 ∧ b.get! (mintH + 3) = 0 ∧
    b.get! (dstH + 3) = 0 ∧ b.get! (authH + 3) = 0
  srcFlags : (readMeta b first).signer = 0 ∧ (readMeta b first).writable ≠ 0
  mintFlags : (readMeta b mintH).signer = 0 ∧ (readMeta b mintH).writable ≠ 0
  dstFlags : (readMeta b dstH).signer = 0 ∧ (readMeta b dstH).writable ≠ 0
  authFlags : (readMeta b authH).signer ≠ 0 ∧ (readMeta b authH).writable = 0
  srcLenEq : (readMeta b first).dataLen = srcLen
  mintLenEq : (readMeta b mintH).dataLen = mintLen
  dstLenEq : (readMeta b dstH).dataLen = dstLen
  authLenEq : (readMeta b authH).dataLen = 0
  srcProg : (readMeta b first).programOwner = token2022Program
  mintProg : (readMeta b mintH).programOwner = token2022Program
  dstProg : (readMeta b dstH).programOwner = token2022Program
  invokedProg : (readKey b (ix + 10)).w0 = token2022Program.w0
  authOrdinary :
    (readMeta b authH).programOwner.w0 ≠ token2022Program.w0 ∧
    (readMeta b authH).programOwner.w0 ≠ tokenProgram.w0
  ixLen : readU64LE b (ix - 8) = 10
  tag : b.get! ix = 12
  srcState : (readAccount b (data first)).state = 1
  dstState : (readAccount b (data dstH)).state = 1
  srcMint : (readAccount b (data first)).mint = (readMeta b mintH).key
  dstMint : (readAccount b (data dstH)).mint = (readMeta b mintH).key
  distinct : (readMeta b first).key.w0 ≠ (readMeta b dstH).key.w0
  mintInit : mintInitialized b mintH ≠ 0
  decimals : b.get! (ix + 9) = mintDecimals b mintH
  nonNative : (readAccount b (data first)).nativeTag ≠ 1
  funds : readU64LE b (ix + 1) ≤ (readAccount b (data first)).amount
  noOverflow :
    (readAccount b (data dstH)).amount.toNat + (readU64LE b (ix + 1)).toNat < 2 ^ 64

/-- Static precondition for base 82-byte mint `TransferChecked` across 165-byte
base accounts (`false`) and 170-byte `ImmutableOwner` ATAs (`true`). -/
structure Ata170Pre (srcImm dstImm : Bool) (b : ByteArray) : Prop where
  common : CommonPre (ataSrcLen srcImm).toUInt64 82 (ataDstLen dstImm).toUInt64
    (ataMintH srcImm) (ataDstH srcImm) (ataAuthH srcImm dstImm) (ataIx srcImm dstImm) b
  srcAta : srcImm = true → IsImmutableOwnerAta b first
  dstAta : dstImm = true → IsImmutableOwnerAta b (ataDstH srcImm)
  noDelegate : ¬(readAccount b (data first)).hasDelegate
  ownerAuth : (readAccount b (data first)).owner = (readMeta b (ataAuthH srcImm dstImm)).key

/-- Case 1 specialization: two 165-byte base token accounts and an 82-byte mint. -/
abbrev StaticPlain165 (b : ByteArray) : Prop := Ata170Pre false false b

/-- Case 2 specialization: two mainnet 170-byte `ImmutableOwner` ATAs and an 82-byte mint. -/
abbrev StaticAta170 (b : ByteArray) : Prop := Ata170Pre true true b

/-- Static precondition for a 207-byte `DefaultAccountState` + `PermanentDelegate`
KYC mint paired with two 170-byte `ImmutableOwner` ATAs. When `byPermDelegate = true`,
the mint's `PermanentDelegate` signs and transfers without `src.owner` or `src.delegate`. -/
structure KycAta170Pre (byPermDelegate : Bool) (b : ByteArray) : Prop where
  common : CommonPre 170 207 170 kycMintH kycDstH kycAuthH kycIx b
  srcAta : IsImmutableOwnerAta b first
  dstAta : IsImmutableOwnerAta b kycDstH
  kycMint : IsKycPermDelegateMint b kycMintH
  permActive : (mintPermDelegate b kycMintH).w0 ≠ 0
  authority :
    if byPermDelegate then
      (readMeta b kycAuthH).key = mintPermDelegate b kycMintH
    else
      (readMeta b kycAuthH).key.w0 ≠ (mintPermDelegate b kycMintH).w0 ∧
      ¬(readAccount b (data first)).hasDelegate ∧
      (readAccount b (data first)).owner = (readMeta b kycAuthH).key

/-! ## Discharging `Ctx.known`, `fields`, `Cond.holds`, and `Token2022.Bounds` -/

private theorem bsel_u16_0 (b : ByteArray) (o : Nat) :
    (readU16LE b o).toUInt8 = b.get! o := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [UInt16.toBitVec_toUInt8, BitVec.getLsbD_setWidth, readU16_bit]
  unfold byteBit
  simp [hk, show k < 16 by omega, show k / 8 = 0 by omega, show k % 8 = k by omega]

private theorem bsel_u16_1 (b : ByteArray) (o : Nat) :
    (readU16LE b o >>> 8).toUInt8 = b.get! (o + 1) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [UInt16.toBitVec_toUInt8, BitVec.getLsbD_setWidth]
  have hbit : ((readU16LE b o >>> 8).toBitVec.getLsbD k) =
      (b.get! (o + 1)).toBitVec.getLsbD k := by
    rw [UInt16.toBitVec_shiftRight]
    change ((readU16LE b o).toBitVec >>> ((8 : UInt16).toBitVec % 16#16).toNat).getLsbD k = _
    rw [BitVec.getLsbD_ushiftRight]
    have h8 : ((8 : UInt16).toBitVec % 16#16).toNat = 8 := by decide
    rw [h8, readU16_bit]
    unfold byteBit
    simp [show 8 + k < 16 by omega, show (8 + k) / 8 = 1 by omega,
      show (8 + k) % 8 = k by omega]
  rw [hbit]
  simp [hk]

private theorem u64Known_holds {b : ByteArray} {o : Nat} {v : UInt64}
    (h : readU64LE b o = v) : ∀ p ∈ u64Known o v, b.get! p.1 = p.2 := by
  intro p hp
  unfold u64Known at hp
  rw [List.mem_map] at hp
  obtain ⟨k, hk, rfl⟩ := hp
  rw [List.mem_range] at hk
  have hrd : ((readInput b .b8 o >>> (8 * k).toUInt64) &&& 255).toUInt8 = b.get! (o + k) := by
    rw [bsel_rd b .b8 o k (by change k < 8; exact hk)]
    simp
  dsimp only
  rw [← h]
  exact hrd.symm

private theorem u16Known_holds {b : ByteArray} {o : Nat} {v : UInt16}
    (h : readU16LE b o = v) : ∀ p ∈ u16Known o v, b.get! p.1 = p.2 := by
  intro p hp
  simp only [u16Known, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rw [← h, bsel_u16_0]
  · rw [← h, bsel_u16_1]

private theorem immOwnerTlvKnown_holds {b : ByteArray} {header : Nat}
    (h : IsImmutableOwnerAta b header) :
    ∀ p ∈ immOwnerTlvKnown header, b.get! p.1 = p.2 := by
  obtain ⟨ht, htag, hlen⟩ := h
  intro p hp
  unfold immOwnerTlvKnown at hp
  simp only [List.cons_append, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | hp | hp
  · exact ht
  · exact u16Known_holds htag p hp
  · exact u16Known_holds hlen p hp

private theorem kycMintTlvKnown_holds {b : ByteArray} {mintH : Nat}
    (h : IsKycPermDelegateMint b mintH) :
    ∀ p ∈ kycMintTlvKnown mintH, b.get! p.1 = p.2 := by
  obtain ⟨hpad, hty, ht1, hl1, ht2, hl2⟩ := h
  intro p hp
  unfold kycMintTlvKnown at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (((((hp | rfl) | hp) | hp) | hp) | hp)
  · rw [List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    exact hpad k (List.mem_range.mp hk)
  · exact hty
  · exact u16Known_holds ht1 p hp
  · exact u16Known_holds hl1 p hp
  · exact u16Known_holds ht2 p hp
  · exact u16Known_holds hl2 p hp

private theorem common_fields_eq {srcLen mintLen dstLen : Nat}
    {mintH dstH authH ix : Nat} {b : ByteArray}
    (hm : mintH = after first srcLen)
    (hd : dstH = after mintH mintLen)
    (ha : authH = after dstH dstLen)
    (hi : ix = after authH 0 + 8)
    (hsrc : (readMeta b first).dataLen = srcLen.toUInt64)
    (hmint : (readMeta b mintH).dataLen = mintLen.toUInt64)
    (hdst : (readMeta b dstH).dataLen = dstLen.toUInt64)
    (hauth : (readMeta b authH).dataLen = 0)
    (hs_lt : srcLen < 2 ^ 64) (hm_lt : mintLen < 2 ^ 64) (hd_lt : dstLen < 2 ^ 64) :
    Token2022.fields b = ⟨mintH, dstH, authH, ix⟩ := by
  have hs' : (readU64LE b (lengthField first)).toNat = srcLen := by
    change (readMeta b first).dataLen.toNat = srcLen
    rw [hsrc, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hs_lt]
  have hm' : (readU64LE b (lengthField mintH)).toNat = mintLen := by
    change (readMeta b mintH).dataLen.toNat = mintLen
    rw [hmint, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm_lt]
  have hd' : (readU64LE b (lengthField dstH)).toNat = dstLen := by
    change (readMeta b dstH).dataLen.toNat = dstLen
    rw [hdst, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hd_lt]
  have ha' : (readU64LE b (lengthField authH)).toNat = 0 := by
    change (readMeta b authH).dataLen.toNat = 0
    rw [hauth]; rfl
  unfold Token2022.fields next
  dsimp only
  rw [hs', ← hm, hm', ← hd, hd', ← ha, ha', ← hi]

private theorem ata_known_holds {srcImm dstImm : Bool} {b : ByteArray}
    (h : Ata170Pre srcImm dstImm b) :
    ∀ p ∈ layoutKnown srcImm dstImm false, b.get! p.1 = p.2 := by
  intro p hp
  unfold layoutKnown at hp
  change p ∈
    u64Known 0 4 ++
    [(first, 255)] ++ u64Known (lengthField first) (ataSrcLen srcImm).toUInt64 ++
    (if srcImm then immOwnerTlvKnown first else []) ++
    [(ataMintH srcImm, 255)] ++ u64Known (lengthField (ataMintH srcImm)) 82 ++
    [] ++
    [(ataDstH srcImm, 255)] ++ u64Known (lengthField (ataDstH srcImm)) (ataDstLen dstImm).toUInt64 ++
    (if dstImm then immOwnerTlvKnown (ataDstH srcImm) else []) ++
    [(ataAuthH srcImm dstImm, 255)] ++ u64Known (lengthField (ataAuthH srcImm dstImm)) 0 ++
    u64Known (ataIx srcImm dstImm - 8) 10 ++ [(ataIx srcImm dstImm, 12)] at hp
  simp only [List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((((((((((((hp | rfl) | hp) | hp) | rfl) | hp) | rfl) | hp) | hp) | rfl) | hp) | hp) | rfl)
  · exact u64Known_holds h.common.count p hp
  · exact h.common.freshSrc
  · exact u64Known_holds h.common.srcLenEq p hp
  · cases hs : srcImm
    · simp [hs] at hp
    · simp only [hs, ↓reduceIte] at hp
      exact immOwnerTlvKnown_holds (h.srcAta hs) p hp
  · exact h.common.freshMint
  · exact u64Known_holds h.common.mintLenEq p hp
  · exact h.common.freshDst
  · exact u64Known_holds h.common.dstLenEq p hp
  · cases hd : dstImm
    · simp [hd] at hp
    · simp only [hd, ↓reduceIte] at hp
      exact immOwnerTlvKnown_holds (h.dstAta hd) p hp
  · exact h.common.freshAuth
  · exact u64Known_holds h.common.authLenEq p hp
  · exact u64Known_holds h.common.ixLen p hp
  · exact h.common.tag

private theorem kyc_known_holds {byPerm : Bool} {b : ByteArray}
    (h : KycAta170Pre byPerm b) :
    ∀ p ∈ layoutKnown true true true, b.get! p.1 = p.2 := by
  intro p hp
  unfold layoutKnown at hp
  change p ∈
    u64Known 0 4 ++
    [(first, 255)] ++ u64Known (lengthField first) 170 ++
    immOwnerTlvKnown first ++
    [(kycMintH, 255)] ++ u64Known (lengthField kycMintH) 207 ++
    kycMintTlvKnown kycMintH ++
    [(kycDstH, 255)] ++ u64Known (lengthField kycDstH) 170 ++
    immOwnerTlvKnown kycDstH ++
    [(kycAuthH, 255)] ++ u64Known (lengthField kycAuthH) 0 ++
    u64Known (kycIx - 8) 10 ++ [(kycIx, 12)] at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (((((((((((((hp | rfl) | hp) | hp) | rfl) | hp) | hp) | rfl) | hp) | hp) | rfl) | hp) | hp) | rfl)
  · exact u64Known_holds h.common.count p hp
  · exact h.common.freshSrc
  · exact u64Known_holds h.common.srcLenEq p hp
  · exact immOwnerTlvKnown_holds h.srcAta p hp
  · exact h.common.freshMint
  · exact u64Known_holds h.common.mintLenEq p hp
  · exact kycMintTlvKnown_holds h.kycMint p hp
  · exact h.common.freshDst
  · exact u64Known_holds h.common.dstLenEq p hp
  · exact immOwnerTlvKnown_holds h.dstAta p hp
  · exact h.common.freshAuth
  · exact u64Known_holds h.common.authLenEq p hp
  · exact u64Known_holds h.common.ixLen p hp
  · exact h.common.tag

private theorem u8_ne_zero_to64 {x : UInt8} (h : x ≠ 0) :
    (x.toUInt64 != 0) = true := by
  rw [bne_iff_ne]
  intro he
  apply h
  exact UInt8.toNat_inj.mp (by simpa using congrArg UInt64.toNat he)

private theorem u8_ne_zero_beq64 {x : UInt8} (h : x ≠ 0) :
    (x.toUInt64 == 0) = false := by
  rw [beq_eq_false_iff_ne]
  intro he
  apply h
  exact UInt8.toNat_inj.mp (by simpa using congrArg UInt64.toNat he)

private theorem u8_ne_one_to64 {x : UInt8} (h : x ≠ 1) :
    (x.toUInt64 != 1) = true := by
  rw [bne_iff_ne]
  intro he
  apply h
  exact UInt8.toNat_inj.mp (by simpa using congrArg UInt64.toNat he)

private theorem u32_ne_one_beq64 {x : UInt32} (h : x ≠ 1) :
    (x.toUInt64 == 1) = false := by
  rw [beq_eq_false_iff_ne]
  intro he
  apply h
  exact UInt32.toNat_inj.mp (by simpa using congrArg UInt64.toNat he)

private theorem headerFlagConds_holds {mintH dstH authH : Nat} {b : ByteArray}
    (hexec : b.get! 11 = 0 ∧ b.get! (mintH + 3) = 0 ∧ b.get! (dstH + 3) = 0 ∧ b.get! (authH + 3) = 0)
    (hsrc : (readMeta b first).signer = 0 ∧ (readMeta b first).writable ≠ 0)
    (hmint : (readMeta b mintH).signer = 0 ∧ (readMeta b mintH).writable ≠ 0)
    (hdst : (readMeta b dstH).signer = 0 ∧ (readMeta b dstH).writable ≠ 0)
    (hauth : (readMeta b authH).signer ≠ 0 ∧ (readMeta b authH).writable = 0) :
    ∀ c ∈ headerFlagConds mintH dstH authH, c.holds (envOf b) := by
  obtain ⟨he0, he1, he2, he3⟩ := hexec
  simp only [readMeta] at hsrc hmint hdst hauth
  intro c hc
  simp only [headerFlagConds, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, he0]
  · simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, hsrc.1]
  · simpa [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput] using u8_ne_zero_beq64 hsrc.2
  · simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, he1]
  · simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, hmint.1]
  · simpa [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput] using u8_ne_zero_beq64 hmint.2
  · simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, he2]
  · simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, hdst.1]
  · simpa [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput] using u8_ne_zero_beq64 hdst.2
  · simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, he3]
  · simpa [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput] using u8_ne_zero_to64 hauth.1
  · simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, hauth.2]

private theorem progOwnerConds_holds {h : Nat} {b : ByteArray}
    (hp : (readMeta b h).programOwner = token2022Program) :
    ∀ c ∈ progOwnerConds h, c.holds (envOf b) := by
  have hw0 : readU64LE b (h + 40) = 16037166466943343878 := by
    simpa [readMeta, readKey, token2022Program] using congrArg Key.w0 hp
  have hw1 : readU64LE b (h + 48) = 15766377600162546200 := by
    simpa [readMeta, readKey, token2022Program, Nat.add_assoc] using congrArg Key.w1 hp
  have hw2 : readU64LE b (h + 56) = 2814109315776649910 := by
    simpa [readMeta, readKey, token2022Program, Nat.add_assoc] using congrArg Key.w2 hp
  have hw3 : readU64LE b (h + 64) = 18197816669093084670 := by
    simpa [readMeta, readKey, token2022Program, Nat.add_assoc] using congrArg Key.w3 hp
  intro c hc
  simp only [progOwnerConds, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, hw0, hw1, hw2, hw3]

private theorem stateInitConds_holds {off : Nat} {b : ByteArray}
    (hs : b.get! off = 1) :
    ∀ c ∈ stateInitConds off, c.holds (envOf b) := by
  intro c hc
  simp only [stateInitConds, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · simp [Cond.holds, evalJcc, evalJcc64, E.eval, evalAlu, evalAlu64, envOf, readInput, hs]
  · simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, hs]

private theorem keyEqConds_holds {i j : Nat} {b : ByteArray}
    (hk : readKey b i = readKey b j) :
    ∀ c ∈ keyEqConds i j, c.holds (envOf b) := by
  have h0 := congrArg Key.w0 hk
  have h1 := congrArg Key.w1 hk
  have h2 := congrArg Key.w2 hk
  have h3 := congrArg Key.w3 hk
  simp only [readKey] at h0 h1 h2 h3
  intro c hc
  simp only [keyEqConds, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, h0, h1, h2, h3]

private theorem cat_low_byte_and255 (ρ : Env) (d : Nat) (b1 b2 b3 b4 b5 b6 b7 : E) :
    (E.alu false true .and (.cat .b8 (.byte d) b1 b2 b3 b4 b5 b6 b7) (.k 255)).eval ρ =
      (ρ.input.get! d).toUInt64 := by
  simp only [E.eval, evalAlu, Bool.false_eq_true, ↓reduceIte, evalAlu64, Option.getD_some]
  apply u64_ext
  intro k hk
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, window_bit, bit255, u8_to64_bit]
  by_cases h8 : k < 8
  · simp [h8, hk, show k / 8 = 0 by omega, show k % 8 = k by omega]
  · simp [h8]

private theorem decimalsCond_holds {mintH ix : Nat} {b : ByteArray}
    (hd : b.get! (ix + 9) = mintDecimals b mintH) :
    (decimalsCond mintH ix).holds (envOf b) := by
  unfold decimalsCond mintDecimals at *
  dsimp only
  simp only [Cond.holds, evalJcc, evalJcc64]
  rw [cat_low_byte_and255]
  simp [E.eval, envOf, readInput, hd]

private theorem authNonMultisigConds_holds {authH ix : Nat} {b : ByteArray}
    (hinv : (readKey b (ix + 10)).w0 = token2022Program.w0)
    (hord : (readMeta b authH).programOwner.w0 ≠ token2022Program.w0 ∧
            (readMeta b authH).programOwner.w0 ≠ tokenProgram.w0) :
    ∀ c ∈ authNonMultisigConds authH ix, c.holds (envOf b) := by
  have hi : readU64LE b (ix + 10) = 16037166466943343878 := by
    simpa [readKey, token2022Program] using hinv
  have ha1 : readU64LE b (authH + 40) ≠ 16037166466943343878 := by
    simpa [readMeta, readKey, token2022Program] using hord.1
  have ha2 : readU64LE b (authH + 40) ≠ 10637895772709248262 := by
    simpa [readMeta, readKey, tokenProgram] using hord.2
  intro c hc
  simp only [authNonMultisigConds, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, hi, bne_iff_ne, Ne.symm ha1]
  · simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, beq_eq_false_iff_ne, ha2]
  · simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, bne_iff_ne, ha1]

private theorem seg1Prefix_holds {srcLen mintLen dstLen : UInt64}
    {mintH dstH authH ix : Nat} {b : ByteArray}
    (h : CommonPre srcLen mintLen dstLen mintH dstH authH ix b) :
    ∀ c ∈ seg1Prefix mintH dstH authH ix, c.holds (envOf b) := by
  intro c hc
  unfold seg1Prefix at hc
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (((((((hc | hc) | hc) | hc) | rfl) | hc) | hc) | (rfl | rfl))
  · exact headerFlagConds_holds h.execFlags h.srcFlags h.mintFlags h.dstFlags h.authFlags c hc
  · exact progOwnerConds_holds h.srcProg c hc
  · exact progOwnerConds_holds h.dstProg c hc
  · exact stateInitConds_holds h.srcState c hc
  · have hf : readU64LE b (ix + 1) ≤ readU64LE b (amountField first) := h.funds
    simpa [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput] using hf
  · exact progOwnerConds_holds h.mintProg c hc
  · exact keyEqConds_holds h.srcMint c hc
  · have hmi : b.get! (data mintH + 45) ≠ 0 := h.mintInit
    simpa [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput] using
      u8_ne_zero_beq64 hmi
  · exact decimalsCond_holds h.decimals

private theorem seg1Suffix_holds {srcLen mintLen dstLen : UInt64}
    {mintH dstH authH ix : Nat} {b : ByteArray}
    (h : CommonPre srcLen mintLen dstLen mintH dstH authH ix b) :
    ∀ c ∈ seg1Suffix dstH authH ix, c.holds (envOf b) := by
  intro c hc
  unfold seg1Suffix at hc
  simp only [List.mem_append] at hc
  rcases hc with ((hc | hc) | hc)
  · exact authNonMultisigConds_holds h.invokedProg h.authOrdinary c hc
  · exact stateInitConds_holds h.dstState c hc
  · exact keyEqConds_holds (h.srcMint.trans h.dstMint.symm) c hc

private theorem seg2_holds {srcLen mintLen dstLen : UInt64}
    {mintH dstH authH ix : Nat} {b : ByteArray}
    (h : CommonPre srcLen mintLen dstLen mintH dstH authH ix b) :
    ∀ c ∈ (seg2Chrono dstH ix).reverse, c.holds (envOf b) := by
  intro c hc
  rw [List.mem_reverse] at hc
  simp only [seg2Chrono, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput]
  · have hno : ¬(readU64LE b (amountField dstH) + (readU64LE b (ix + 1) - 0) <
        readU64LE b (amountField dstH)) := by
      have hov : (readU64LE b (amountField dstH)).toNat + (readU64LE b (ix + 1)).toNat < 2 ^ 64 :=
        h.noOverflow
      rw [UInt64.sub_zero, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt hov]
      omega
    simpa [Cond.holds, evalJcc, evalJcc64, E.eval, evalAlu, evalAlu64, envOf, readInput] using hno
  · have hnn : readU32LE b (data first + 109) ≠ 1 := h.nonNative
    simpa [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput] using
      u32_ne_one_beq64 hnn

private theorem ownerSeg1_holds {srcImm dstImm : Bool} {b : ByteArray}
    (h : Ata170Pre srcImm dstImm b) :
    ∀ c ∈ (ownerSeg1Chrono (ataMintH srcImm) (ataDstH srcImm)
      (ataAuthH srcImm dstImm) (ataIx srcImm dstImm)).reverse, c.holds (envOf b) := by
  intro c hc
  rw [List.mem_reverse] at hc
  unfold ownerSeg1Chrono at hc
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (((hc | (rfl | rfl)) | hc) | hc)
  · exact seg1Prefix_holds h.common c hc
  · have hd : readU64LE b (first + 8) ≠ readU64LE b (ataDstH srcImm + 8) := h.common.distinct
    simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, bne_iff_ne, hd]
  · have hnd : b.get! (data first + 72) ≠ 1 := by
      simpa [Account.hasDelegate, readAccount] using h.noDelegate
    simpa [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput] using u8_ne_one_to64 hnd
  · exact keyEqConds_holds h.ownerAuth c hc
  · exact seg1Suffix_holds h.common c hc

private theorem kycSeg1_holds {byPerm : Bool} {b : ByteArray}
    (h : KycAta170Pre byPerm b) :
    ∀ c ∈ kycSeg1Conds byPerm, c.holds (envOf b) := by
  intro c hc
  unfold kycSeg1Conds at hc
  rw [List.mem_reverse] at hc
  have hpd : readU64LE b (data kycMintH + 175) ≠ 0 := h.permActive
  have hdist : readU64LE b (first + 8) ≠ readU64LE b (kycDstH + 8) := h.common.distinct
  cases byPerm
  · simp only [Bool.false_eq_true, ↓reduceIte, kycOwnerSeg1Chrono,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hauth := h.authority
    simp only [Bool.false_eq_true, ↓reduceIte] at hauth
    obtain ⟨hnePd, hnoDel, hown⟩ := hauth
    rcases hc with (((hc | (rfl | rfl | rfl | rfl)) | hc) | hc)
    · exact seg1Prefix_holds h.common c hc
    · simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, bne_iff_ne, hpd]
    · simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, bne_iff_ne, hdist]
    · have hne' : readU64LE b (kycAuthH + 8) ≠ readU64LE b (data kycMintH + 175) := hnePd
      simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, bne_iff_ne, hne']
    · have hnd : b.get! (data first + 72) ≠ 1 := by
        simpa [Account.hasDelegate, readAccount] using hnoDel
      simpa [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput] using u8_ne_one_to64 hnd
    · exact keyEqConds_holds hown c hc
    · exact seg1Suffix_holds h.common c hc
  · simp only [↓reduceIte, kycPermSeg1Chrono,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hauth : readKey b (kycAuthH + 8) = readKey b (data kycMintH + 175) := by
      simpa [readMeta, mintPermDelegate] using h.authority
    rcases hc with ((((hc | (rfl | rfl)) | hc) | hc) | hc)
    · exact seg1Prefix_holds h.common c hc
    · simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, bne_iff_ne, hpd]
    · simp [Cond.holds, evalJcc, evalJcc64, E.eval, envOf, readInput, bne_iff_ne, hdist]
    · exact keyEqConds_holds hauth c hc
    · exact keyEqConds_holds hauth.symm c hc
    · exact seg1Suffix_holds h.common c hc

private theorem expectedInLog_fits {srcLen mintLen dstLen : UInt64}
    {mintH dstH authH ix : Nat} {b : ByteArray}
    (hsz : b.size = ix + 42)
    (hord : first + 100 ≤ mintH ∧ mintH + 100 ≤ dstH ∧ dstH + 200 ≤ authH ∧ authH + 100 ≤ ix) :
    ∀ x ∈ expectedInLog srcLen mintLen dstLen mintH dstH authH ix,
      x.1 + x.2.1.bytes.toNat ≤ b.size := by
  intro x hx
  simp only [expectedInLog, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · change amountField dstH + 8 ≤ b.size; unfold amountField data; omega
  · change amountField first + 8 ≤ b.size; unfold amountField data first at *; omega
  · change authH + 4 + 4 ≤ b.size; omega
  · change dstH + 4 + 4 ≤ b.size; omega
  · change mintH + 4 + 4 ≤ b.size; omega
  · change first + 4 + 4 ≤ b.size; unfold first at *; omega

private theorem common_bounds {srcLen mintLen dstLen : UInt64}
    {mintH dstH authH ix : Nat} {b : ByteArray}
    (h : CommonPre srcLen mintLen dstLen mintH dstH authH ix b)
    (hf : Token2022.fields b = ⟨mintH, dstH, authH, ix⟩)
    (hord : first + 200 ≤ mintH ∧ mintH + 200 ≤ dstH ∧ dstH + 200 ≤ ix) :
    Token2022.Bounds (Token2022.stamp b (Token2022.fields b)) (Token2022.fields b) 0 := by
  obtain ⟨es, ed, _, ea⟩ := Token2022.stamp_inputs b
  have hsz : (Token2022.stamp b (Token2022.fields b)).size = b.size := by
    unfold Token2022.stamp
    simp [writeBytesLE_size]
  unfold Token2022.Bounds Token2022.balance
  rw [es, ed, ea, hsz, hf]
  dsimp only [Token2022.src, Token2022.dst, Token2022.supply, Token2022.request, amountField, data, first]
  have hfund : readU64LE b (ix + 1) ≤ readU64LE b 160 := h.funds
  have hno : (readU64LE b (dstH + 88 + 64)).toNat + (readU64LE b (ix + 1)).toNat < 2 ^ 64 := h.noOverflow
  refine ⟨by unfold first at hord; omega, by omega, ?_, UInt64.zero_le, hfund, ?_⟩
  · rw [h.size]; omega
  · simpa using hno

private theorem readKey_eq_sameKey {b : ByteArray} {i j : Nat}
    (h : readKey b i = readKey b j) : sameKey b i j :=
  ⟨congrArg Key.w0 h, congrArg Key.w1 h, congrArg Key.w2 h, congrArg Key.w3 h⟩

/-! ## Main Universally Quantified `Sbpf.runFuel` Theorems -/

/-- Universal `Sbpf.runFuel` theorem covering all four `(srcImm, dstImm)` combinations
of base 165-byte token accounts and mainnet 170-byte `ImmutableOwner` ATAs on an
82-byte mint (`1651 / 1771 / 1771 / 1891` steps, `1791 / 1911 / 1911 / 2031` CU). -/
theorem Token2022Cert.transferChecked_ata170 {elf b : ByteArray} {gaps : Bool} (c : Token2022Cert elf gaps)
    (srcImm dstImm : Bool) (hpre : Ata170Pre srcImm dstImm b)
    {sc : SyscallCfg} (hvm : sc.vm = c.prog.cfg)
    (cu : Int64) (fuel : Nat) (hbud : (ataCu srcImm dstImm : Int) ≤ cu.toInt) :
    ∃ out,
      runFuel c.prog (solanaBuiltinSyscallHandler sc) (ataSteps srcImm dstImm + fuel)
        (t22Vm gaps c.image c.prog b cu) = .halt .ok out ∧
      out.getReg 0 = 0 ∧
      out.cu.toInt = cu.toInt - (ataCu srcImm dstImm : Int) ∧
      Token2022.Balances b out.mem.input.data (Token2022.fields b) 0 ∧
      out.mem.input.data = Token2022.credited b 0 := by
  let mH := ataMintH srcImm
  let dH := ataDstH srcImm
  let aH := ataAuthH srcImm dstImm
  let ix := ataIx srcImm dstImm
  have hf : Token2022.fields b = ⟨mH, dH, aH, ix⟩ :=
    common_fields_eq rfl rfl rfl rfl
      hpre.common.srcLenEq hpre.common.mintLenEq hpre.common.dstLenEq hpre.common.authLenEq
      (by cases srcImm <;> decide) (by decide) (by cases dstImm <;> decide)
  have hord : first + 200 ≤ mH ∧ mH + 200 ≤ dH ∧ dH + 200 ≤ aH ∧ aH + 200 ≤ ix := by
    cases srcImm <;> cases dstImm <;> decide
  have hfit := expectedInLog_fits (srcLen := (ataSrcLen srcImm).toUInt64)
    (mintLen := 82) (dstLen := (ataDstLen dstImm).toUInt64)
    (mintH := mH) (dstH := dH) (authH := aH) (ix := ix)
    hpre.common.size ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨out, hrun, hr0, hcu, hmem⟩ := checkPlan2_sound c (ata_plan_ok gaps srcImm dstImm)
    hpre.common.size (ata_known_holds hpre) (ownerSeg1_holds hpre)
    (seg2_holds hpre.common) hfit hvm cu fuel hbud
  have hcred : Sym.apply (envOf b)
      (expectedInLog (ataSrcLen srcImm).toUInt64 82 (ataDstLen dstImm).toUInt64 mH dH aH ix) b =
      Token2022.credited b 0 := by
    have hm : (Token2022.fields b).mint = mH := by rw [hf]
    have hd : (Token2022.fields b).dest = dH := by rw [hf]
    have ha : (Token2022.fields b).auth = aH := by rw [hf]
    have hi : (Token2022.fields b).ix = ix := by rw [hf]
    rw [← hm, ← hd, ← ha, ← hi]
    exact expectedIn_eq_credited b hpre.common.srcLenEq
      (by rw [hm]; exact hpre.common.mintLenEq)
      (by rw [hd]; exact hpre.common.dstLenEq)
      (by rw [ha]; exact hpre.common.authLenEq)
  have hbal : Token2022.Balances b (Token2022.credited b 0) (Token2022.fields b) 0 :=
    Token2022.settle_correct (Token2022.stamp_inputs b)
      (common_bounds hpre.common hf ⟨hord.1, hord.2.1, by omega⟩)
  have hmem' : out.mem.input.data = Token2022.credited b 0 := hmem.trans hcred
  exact ⟨out, hrun, hr0, hcu, by rwa [hmem'], hmem'⟩

/-- Case 1 specialization: universal `Sbpf.runFuel` theorem for base 165-byte
Token-2022 accounts and an 82-byte mint (`1651 + fuel` steps, `1791` CU). -/
theorem Token2022Cert.transferChecked_plain165 {elf b : ByteArray} {gaps : Bool} (c : Token2022Cert elf gaps)
    (hpre : StaticPlain165 b)
    {sc : SyscallCfg} (hvm : sc.vm = c.prog.cfg)
    (cu : Int64) (fuel : Nat) (hbud : (1791 : Int) ≤ cu.toInt) :
    ∃ out,
      runFuel c.prog (solanaBuiltinSyscallHandler sc) (1651 + fuel)
        (t22Vm gaps c.image c.prog b cu) = .halt .ok out ∧
      out.getReg 0 = 0 ∧
      out.cu.toInt = cu.toInt - 1791 ∧
      Token2022.Balances b out.mem.input.data (Token2022.fields b) 0 ∧
      out.mem.input.data = Token2022.credited b 0 :=
  c.transferChecked_ata170 false false hpre hvm cu fuel hbud

/-- Case 2 specialization: universal `Sbpf.runFuel` theorem for two mainnet
170-byte `ImmutableOwner` ATAs and an 82-byte mint (`1891 + fuel` steps, `2031` CU). -/
theorem Token2022Cert.transferChecked_ata170_both {elf b : ByteArray} {gaps : Bool} (c : Token2022Cert elf gaps)
    (hpre : StaticAta170 b)
    {sc : SyscallCfg} (hvm : sc.vm = c.prog.cfg)
    (cu : Int64) (fuel : Nat) (hbud : (2031 : Int) ≤ cu.toInt) :
    ∃ out,
      runFuel c.prog (solanaBuiltinSyscallHandler sc) (1891 + fuel)
        (t22Vm gaps c.image c.prog b cu) = .halt .ok out ∧
      out.getReg 0 = 0 ∧
      out.cu.toInt = cu.toInt - 2031 ∧
      Token2022.Balances b out.mem.input.data (Token2022.fields b) 0 ∧
      out.mem.input.data = Token2022.credited b 0 :=
  c.transferChecked_ata170 true true hpre hvm cu fuel hbud

/-- Universal `Sbpf.runFuel` theorem for a 207-byte `DefaultAccountState` +
`PermanentDelegate` KYC mint paired with two 170-byte `ImmutableOwner` ATAs,
parameterized by `byPermDelegate : Bool` (`2871 + fuel` steps / `3011` CU when
the permanent delegate transfers without `src.owner`'s signature; `2863 + fuel`
steps / `3003` CU when `src.owner` signs). -/
theorem Token2022Cert.transferChecked_kyc_ata170 {elf b : ByteArray} {gaps : Bool} (c : Token2022Cert elf gaps)
    (byPermDelegate : Bool) (hpre : KycAta170Pre byPermDelegate b)
    {sc : SyscallCfg} (hvm : sc.vm = c.prog.cfg)
    (cu : Int64) (fuel : Nat) (hbud : (kycCu byPermDelegate : Int) ≤ cu.toInt) :
    ∃ out,
      runFuel c.prog (solanaBuiltinSyscallHandler sc) (kycSteps byPermDelegate + fuel)
        (t22Vm gaps c.image c.prog b cu) = .halt .ok out ∧
      out.getReg 0 = 0 ∧
      out.cu.toInt = cu.toInt - (kycCu byPermDelegate : Int) ∧
      Token2022.Balances b out.mem.input.data (Token2022.fields b) 0 ∧
      out.mem.input.data = Token2022.credited b 0 := by
  have hf : Token2022.fields b = ⟨kycMintH, kycDstH, kycAuthH, kycIx⟩ :=
    common_fields_eq rfl rfl rfl rfl
      hpre.common.srcLenEq hpre.common.mintLenEq hpre.common.dstLenEq hpre.common.authLenEq
      (by decide) (by decide) (by decide)
  have hord : first + 200 ≤ kycMintH ∧ kycMintH + 200 ≤ kycDstH ∧
      kycDstH + 200 ≤ kycAuthH ∧ kycAuthH + 200 ≤ kycIx := by decide
  have hfit := expectedInLog_fits (srcLen := 170) (mintLen := 207) (dstLen := 170)
    (mintH := kycMintH) (dstH := kycDstH) (authH := kycAuthH) (ix := kycIx)
    hpre.common.size ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨out, hrun, hr0, hcu, hmem⟩ := checkPlan2_sound c (kyc_plan_ok gaps byPermDelegate)
    hpre.common.size (kyc_known_holds hpre) (kycSeg1_holds hpre)
    (seg2_holds hpre.common) hfit hvm cu fuel hbud
  have hcred : Sym.apply (envOf b)
      (expectedInLog 170 207 170 kycMintH kycDstH kycAuthH kycIx) b =
      Token2022.credited b 0 := by
    have hm : (Token2022.fields b).mint = kycMintH := by rw [hf]
    have hd : (Token2022.fields b).dest = kycDstH := by rw [hf]
    have ha : (Token2022.fields b).auth = kycAuthH := by rw [hf]
    have hi : (Token2022.fields b).ix = kycIx := by rw [hf]
    rw [← hm, ← hd, ← ha, ← hi]
    exact expectedIn_eq_credited b hpre.common.srcLenEq
      (by rw [hm]; exact hpre.common.mintLenEq)
      (by rw [hd]; exact hpre.common.dstLenEq)
      (by rw [ha]; exact hpre.common.authLenEq)
  have hbal : Token2022.Balances b (Token2022.credited b 0) (Token2022.fields b) 0 :=
    Token2022.settle_correct (Token2022.stamp_inputs b)
      (common_bounds hpre.common hf ⟨hord.1, hord.2.1, by omega⟩)
  have hmem' : out.mem.input.data = Token2022.credited b 0 := hmem.trans hcred
  exact ⟨out, hrun, hr0, hcu, by rwa [hmem'], hmem'⟩

/-- Specialization of `transferChecked_kyc_ata170` to `byPermDelegate = true`:
the mint's `PermanentDelegate` transfers tokens out of a 170-byte `ImmutableOwner`
ATA without `src.owner`'s signature (`2871 + fuel` steps, `3011` CU). -/
theorem Token2022Cert.transferChecked_kyc_permanent_delegate {elf b : ByteArray}
    {gaps : Bool} (c : Token2022Cert elf gaps) (hpre : KycAta170Pre true b)
    {sc : SyscallCfg} (hvm : sc.vm = c.prog.cfg)
    (cu : Int64) (fuel : Nat) (hbud : (3011 : Int) ≤ cu.toInt) :
    ∃ out,
      runFuel c.prog (solanaBuiltinSyscallHandler sc) (2871 + fuel)
        (t22Vm gaps c.image c.prog b cu) = .halt .ok out ∧
      out.getReg 0 = 0 ∧
      out.cu.toInt = cu.toInt - 3011 ∧
      Token2022.Balances b out.mem.input.data (Token2022.fields b) 0 ∧
      out.mem.input.data = Token2022.credited b 0 :=
  c.transferChecked_kyc_ata170 true hpre hvm cu fuel hbud

/-- Bridge to `Token2022.Effect` when `auth.signer = 1` (the standard serializer boolean). -/
theorem Token2022Cert.ata170_ownerKeys {srcImm dstImm : Bool} {b : ByteArray}
    (hpre : Ata170Pre srcImm dstImm b)
    (hsig : (readMeta b (ataAuthH srcImm dstImm)).signer = 1) :
    Token2022.OwnerKeys b := by
  have hf : Token2022.fields b =
      ⟨ataMintH srcImm, ataDstH srcImm, ataAuthH srcImm dstImm, ataIx srcImm dstImm⟩ :=
    common_fields_eq rfl rfl rfl rfl
      hpre.common.srcLenEq hpre.common.mintLenEq hpre.common.dstLenEq hpre.common.authLenEq
      (by cases srcImm <;> decide) (by decide) (by cases dstImm <;> decide)
  unfold Token2022.OwnerKeys
  rw [hf]
  exact ⟨hpre.common.tag, hsig,
    readKey_eq_sameKey hpre.common.srcMint,
    readKey_eq_sameKey hpre.common.dstMint,
    readKey_eq_sameKey hpre.ownerAuth⟩

/-! ## Closed Pure-Kernel Non-Vacuity Witnesses -/

namespace Witnesses
set_option maxRecDepth 48000

private def progByte (k : Nat) : UInt8 :=
  let w := match k / 8 with
    | 0 => token2022Program.w0
    | 1 => token2022Program.w1
    | 2 => token2022Program.w2
    | _ => token2022Program.w3
  ((w >>> (8 * (k % 8)).toUInt64) &&& 255).toUInt8

private def ataByte (srcImm dstImm : Bool) (i : Nat) : UInt8 :=
  let sLen := ataSrcLen srcImm
  let dLen := ataDstLen dstImm
  let mH := ataMintH srcImm
  let dH := ataDstH srcImm
  let aH := ataAuthH srcImm dstImm
  let ix := ataIx srcImm dstImm
  if i == 0 then 4
  -- header markers & flags
  else if i == first || i == mH || i == dH || i == aH then 255
  else if i == first + 2 || i == mH + 2 || i == dH + 2 || i == aH + 1 then 1
  -- program owners (src, mint, dst -> token2022Program; invoked prog at ix+10 -> token2022Program)
  else if first + 40 ≤ i ∧ i < first + 72 then progByte (i - (first + 40))
  else if mH + 40 ≤ i ∧ i < mH + 72 then progByte (i - (mH + 40))
  else if dH + 40 ≤ i ∧ i < dH + 72 then progByte (i - (dH + 40))
  else if ix + 10 ≤ i ∧ i < ix + 42 then progByte (i - (ix + 10))
  -- account keys: src = 0x31, dst = 0x32, mint = 0x11, auth = 0x22
  else if first + 8 ≤ i ∧ i < first + 40 then 0x31
  else if dH + 8 ≤ i ∧ i < dH + 40 then 0x32
  else if (mH + 8 ≤ i ∧ i < mH + 40) ∨ (data first ≤ i ∧ i < data first + 32) ∨
          (data dH ≤ i ∧ i < data dH + 32) then 0x11
  else if (aH + 8 ≤ i ∧ i < aH + 40) ∨ (data first + 32 ≤ i ∧ i < data first + 64) then 0x22
  else if data dH + 32 ≤ i ∧ i < data dH + 64 then 0x44
  -- lengths
  else if i == lengthField first then sLen.toUInt8
  else if i == lengthField mH then 82
  else if i == lengthField dH then dLen.toUInt8
  -- mint decimals = 6, is_initialized = 1
  else if i == data mH + 44 then 6
  else if i == data mH + 45 then 1
  -- account amounts (src = 1000 = 0x03e8, dst = 250) and states = 1
  else if i == amountField first then 0xe8
  else if i == amountField first + 1 then 0x03
  else if i == amountField dH then 250
  else if i == data first + 108 || i == data dH + 108 then 1
  -- optional 170-byte ImmutableOwner TLV: AccountType = 2 at +165, tag = 7 at +166, len = 0
  else if srcImm && i == data first + 165 then 2
  else if srcImm && i == data first + 166 then 7
  else if dstImm && i == data dH + 165 then 2
  else if dstImm && i == data dH + 166 then 7
  -- instruction data: len = 10, tag = 12, amount = 400 (0x0190), decimals = 6
  else if i == ix - 8 then 10
  else if i == ix then 12
  else if i == ix + 1 then 0x90
  else if i == ix + 2 then 0x01
  else if i == ix + 9 then 6
  else 0

def buildAtaWitness (srcImm dstImm : Bool) : ByteArray :=
  ⟨(List.range (ataInputSize srcImm dstImm)).toArray.map (ataByte srcImm dstImm)⟩

private theorem get_ata (srcImm dstImm : Bool) (i : Nat) (hi : i < ataInputSize srcImm dstImm) :
    (buildAtaWitness srcImm dstImm).get! i = ataByte srcImm dstImm i := by
  change (buildAtaWitness srcImm dstImm).data[i]! = _
  rw [getElem!_pos _ _ (by simpa [buildAtaWitness] using hi)]
  simp [buildAtaWitness]

private theorem size_ata (srcImm dstImm : Bool) :
    (buildAtaWitness srcImm dstImm).size = ataInputSize srcImm dstImm := by
  change (buildAtaWitness srcImm dstImm).data.size = _
  simp [buildAtaWitness]

private def kycByte (byPerm : Bool) (i : Nat) : UInt8 :=
  let mH := kycMintH
  let dH := kycDstH
  let aH := kycAuthH
  let ix := kycIx
  let authFill : UInt8 := if byPerm then 0x77 else 0x22
  if i == 0 then 4
  else if i == first || i == mH || i == dH || i == aH then 255
  else if i == first + 2 || i == mH + 2 || i == dH + 2 || i == aH + 1 then 1
  else if first + 40 ≤ i ∧ i < first + 72 then progByte (i - (first + 40))
  else if mH + 40 ≤ i ∧ i < mH + 72 then progByte (i - (mH + 40))
  else if dH + 40 ≤ i ∧ i < dH + 72 then progByte (i - (dH + 40))
  else if ix + 10 ≤ i ∧ i < ix + 42 then progByte (i - (ix + 10))
  else if first + 8 ≤ i ∧ i < first + 40 then 0x31
  else if dH + 8 ≤ i ∧ i < dH + 40 then 0x32
  else if (mH + 8 ≤ i ∧ i < mH + 40) ∨ (data first ≤ i ∧ i < data first + 32) ∨
          (data dH ≤ i ∧ i < data dH + 32) then 0x11
  -- src.owner is ALWAYS 0x22, while mint PermanentDelegate is ALWAYS 0x77!
  -- When `byPerm = true`, `auth.key = 0x77 ≠ 0x22 = src.owner`!
  else if data first + 32 ≤ i ∧ i < data first + 64 then 0x22
  else if data dH + 32 ≤ i ∧ i < data dH + 64 then 0x44
  else if aH + 8 ≤ i ∧ i < aH + 40 then authFill
  else if i == lengthField first || i == lengthField dH then 170
  else if i == lengthField mH then 207
  else if i == data mH + 44 then 6
  else if i == data mH + 45 then 1
  -- Extended KYC mint TLVs at +165..207:
  -- +165: AccountType::Mint = 1
  -- +166..171: DefaultAccountState (tag = 6, len = 1, state = 1)
  -- +171..207: PermanentDelegate (tag = 12, len = 32, delegate = 0x77..77)
  else if i == data mH + 165 then 1
  else if i == data mH + 166 then 6
  else if i == data mH + 168 then 1
  else if i == data mH + 170 then 1
  else if i == data mH + 171 then 12
  else if i == data mH + 173 then 32
  else if data mH + 175 ≤ i ∧ i < data mH + 207 then 0x77
  -- balances & initialized states
  else if i == amountField first then 0xe8
  else if i == amountField first + 1 then 0x03
  else if i == amountField dH then 250
  else if i == data first + 108 || i == data dH + 108 then 1
  -- ImmutableOwner TLV on both 170-byte ATAs
  else if i == data first + 165 || i == data dH + 165 then 2
  else if i == data first + 166 || i == data dH + 166 then 7
  -- instruction: len = 10, tag = 12, amount = 400 (0x0190), decimals = 6
  else if i == ix - 8 then 10
  else if i == ix then 12
  else if i == ix + 1 then 0x90
  else if i == ix + 2 then 0x01
  else if i == ix + 9 then 6
  else 0

def buildKycWitness (byPerm : Bool) : ByteArray :=
  ⟨(List.range kycInputSize).toArray.map (kycByte byPerm)⟩

private theorem get_kyc (byPerm : Bool) (i : Nat) (hi : i < kycInputSize) :
    (buildKycWitness byPerm).get! i = kycByte byPerm i := by
  change (buildKycWitness byPerm).data[i]! = _
  rw [getElem!_pos _ _ (by simpa [buildKycWitness] using hi)]
  simp [buildKycWitness]

private theorem size_kyc (byPerm : Bool) :
    (buildKycWitness byPerm).size = kycInputSize := by
  change (buildKycWitness byPerm).data.size = _
  simp [buildKycWitness]

local macro "prove_ata_common" : tactic =>
  `(tactic| (
    constructor
    all_goals
      try simp (disch := decide) only [size_ata, readMeta, readAccount, readKey,
        mintDecimals, mintInitialized, Account.hasDelegate, IsImmutableOwnerAta,
        readU64LE, readU32LE, readU16LE, get_ata]
    all_goals decide +kernel))

set_option maxHeartbeats 2000000 in
theorem plain165_inhabited : StaticPlain165 (buildAtaWitness false false) := by
  refine ⟨?_, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, ?_, ?_⟩
  · prove_ata_common
  · simp (disch := decide) only [Account.hasDelegate, readAccount, readU32LE, get_ata]
    decide +kernel
  · simp (disch := decide) only [readAccount, readMeta, readKey, readU64LE, readU32LE, get_ata]
    decide +kernel

set_option maxHeartbeats 2000000 in
theorem ata170_both_inhabited : StaticAta170 (buildAtaWitness true true) := by
  refine ⟨?_, fun _ => ?_, fun _ => ?_, ?_, ?_⟩
  · prove_ata_common
  · simp (disch := decide) only [IsImmutableOwnerAta, readU16LE, get_ata]; decide +kernel
  · simp (disch := decide) only [IsImmutableOwnerAta, readU16LE, get_ata]; decide +kernel
  · simp (disch := decide) only [Account.hasDelegate, readAccount, readU32LE, get_ata]
    decide +kernel
  · simp (disch := decide) only [readAccount, readMeta, readKey, readU64LE, readU32LE, get_ata]
    decide +kernel

set_option maxHeartbeats 2000000 in
theorem ata170_all_inhabited (srcImm dstImm : Bool) :
    Ata170Pre srcImm dstImm (buildAtaWitness srcImm dstImm) := by
  cases srcImm <;> cases dstImm
  · exact plain165_inhabited
  · refine ⟨?_, fun h => Bool.noConfusion h, fun _ => ?_, ?_, ?_⟩
    · prove_ata_common
    · simp (disch := decide) only [IsImmutableOwnerAta, readU16LE, get_ata]; decide +kernel
    · simp (disch := decide) only [Account.hasDelegate, readAccount, readU32LE, get_ata]
      decide +kernel
    · simp (disch := decide) only [readAccount, readMeta, readKey, readU64LE, readU32LE, get_ata]
      decide +kernel
  · refine ⟨?_, fun _ => ?_, fun h => Bool.noConfusion h, ?_, ?_⟩
    · prove_ata_common
    · simp (disch := decide) only [IsImmutableOwnerAta, readU16LE, get_ata]; decide +kernel
    · simp (disch := decide) only [Account.hasDelegate, readAccount, readU32LE, get_ata]
      decide +kernel
    · simp (disch := decide) only [readAccount, readMeta, readKey, readU64LE, readU32LE, get_ata]
      decide +kernel
  · exact ata170_both_inhabited

local macro "prove_kyc_common" : tactic =>
  `(tactic| (
    constructor
    all_goals
      try simp (disch := decide) only [size_kyc, readMeta, readAccount, readKey,
        mintDecimals, mintInitialized, mintPermDelegate, Account.hasDelegate,
        IsImmutableOwnerAta, readU64LE, readU32LE, readU16LE, get_kyc]
    all_goals decide +kernel))

private theorem kyc_pad_zero (byPerm : Bool) :
    ∀ k, k < 83 → (buildKycWitness byPerm).get! (data kycMintH + 82 + k) = 0 := by
  have hdec : ((List.range 83).all fun k =>
      kycByte byPerm (data kycMintH + 82 + k) == 0) = true := by
    cases byPerm <;> decide +kernel
  intro k hk
  rw [get_kyc byPerm _ (by unfold kycInputSize kycIx kycAuthH kycDstH kycMintH after data aligned first; omega)]
  exact beq_iff_eq.mp (List.all_eq_true.mp hdec k (List.mem_range.mpr hk))

set_option maxHeartbeats 2500000 in
theorem kyc_perm_inhabited :
    KycAta170Pre true (buildKycWitness true) ∧
    (readAccount (buildKycWitness true) (data first)).owner ≠
      (readMeta (buildKycWitness true) kycAuthH).key := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · prove_kyc_common
  · simp (disch := decide) only [IsImmutableOwnerAta, readU16LE, get_kyc]; decide +kernel
  · simp (disch := decide) only [IsImmutableOwnerAta, readU16LE, get_kyc]; decide +kernel
  · refine ⟨kyc_pad_zero true, ?_⟩
    simp (disch := decide) only [readU16LE, get_kyc]; decide +kernel
  · simp (disch := decide) only [mintPermDelegate, readKey, readU64LE, readU32LE, get_kyc]
    decide +kernel
  · simp (disch := decide) only [↓reduceIte, readMeta, mintPermDelegate, readKey,
      readU64LE, readU32LE, get_kyc]
    decide +kernel
  · simp (disch := decide) only [readAccount, readMeta, readKey, readU64LE, readU32LE, get_kyc]
    decide +kernel

set_option maxHeartbeats 2500000 in
theorem kyc_owner_inhabited : KycAta170Pre false (buildKycWitness false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · prove_kyc_common
  · simp (disch := decide) only [IsImmutableOwnerAta, readU16LE, get_kyc]; decide +kernel
  · simp (disch := decide) only [IsImmutableOwnerAta, readU16LE, get_kyc]; decide +kernel
  · refine ⟨kyc_pad_zero false, ?_⟩
    simp (disch := decide) only [readU16LE, get_kyc]; decide +kernel
  · simp (disch := decide) only [mintPermDelegate, readKey, readU64LE, readU32LE, get_kyc]
    decide +kernel
  · simp (disch := decide) only [Bool.false_eq_true, ↓reduceIte, Account.hasDelegate,
      readAccount, readMeta, mintPermDelegate, readKey, readU64LE, readU32LE, get_kyc]
    decide +kernel

/-- Closed instantiation of `transferChecked_ata170_both` on the pure-kernel
170-byte `ImmutableOwner` ATA witness. -/
theorem ata170_both_witness_runs {elf : ByteArray} {gaps : Bool} (c : Token2022Cert elf gaps)
    (cu : Int64) (fuel : Nat) (hbud : (2031 : Int) ≤ cu.toInt) :
    ∃ out,
      runFuel c.prog (solanaBuiltinSyscallHandler (.ofProgram c.prog)) (1891 + fuel)
        (t22Vm gaps c.image c.prog (buildAtaWitness true true) cu) = .halt .ok out ∧
      out.getReg 0 = 0 ∧
      out.cu.toInt = cu.toInt - 2031 ∧
      Token2022.Balances (buildAtaWitness true true) out.mem.input.data
        (Token2022.fields (buildAtaWitness true true)) 0 ∧
      out.mem.input.data = Token2022.credited (buildAtaWitness true true) 0 :=
  c.transferChecked_ata170_both ata170_both_inhabited rfl cu fuel hbud

/-- Closed instantiation of `transferChecked_kyc_permanent_delegate` on the
pure-kernel KYC witness where `(readAccount b (data first)).owner ≠ auth.key`. -/
theorem kyc_perm_witness_runs {elf : ByteArray} {gaps : Bool} (c : Token2022Cert elf gaps)
    (cu : Int64) (fuel : Nat) (hbud : (3011 : Int) ≤ cu.toInt) :
    (readAccount (buildKycWitness true) (data first)).owner ≠
      (readMeta (buildKycWitness true) kycAuthH).key ∧
    ∃ out,
      runFuel c.prog (solanaBuiltinSyscallHandler (.ofProgram c.prog)) (2871 + fuel)
        (t22Vm gaps c.image c.prog (buildKycWitness true) cu) = .halt .ok out ∧
      out.getReg 0 = 0 ∧
      out.cu.toInt = cu.toInt - 3011 ∧
      Token2022.Balances (buildKycWitness true) out.mem.input.data
        (Token2022.fields (buildKycWitness true)) 0 ∧
      out.mem.input.data = Token2022.credited (buildKycWitness true) 0 :=
  ⟨kyc_perm_inhabited.2,
   c.transferChecked_kyc_permanent_delegate kyc_perm_inhabited.1 rfl cu fuel hbud⟩

end Witnesses

#trjitt_verify_axioms Token2022Cert.transferChecked_ata170
#trjitt_verify_axioms Token2022Cert.transferChecked_plain165
#trjitt_verify_axioms Token2022Cert.transferChecked_ata170_both
#trjitt_verify_axioms Token2022Cert.transferChecked_kyc_ata170
#trjitt_verify_axioms Token2022Cert.transferChecked_kyc_permanent_delegate
#trjitt_verify_axioms Token2022Cert.ata170_ownerKeys
#trjitt_verify_axioms Witnesses.plain165_inhabited
#trjitt_verify_axioms Witnesses.ata170_both_inhabited
#trjitt_verify_axioms Witnesses.ata170_all_inhabited
#trjitt_verify_axioms Witnesses.kyc_perm_inhabited
#trjitt_verify_axioms Witnesses.kyc_owner_inhabited
#trjitt_verify_axioms Witnesses.ata170_both_witness_runs
#trjitt_verify_axioms Witnesses.kyc_perm_witness_runs

end Trjitt.Decompile.Token2022Static
