import Trjitt.AxiomGate

/-!
# The decision of the token fast path

Two functions of machine words. Each looks at the fields of the accounts of one SPL Token
instruction and returns the compute units the deployed program spends on it, or 0 to decline.
`VerifiedTokenFastPath` proves what a nonzero answer means. The functions allocate nothing: the C
side passes words it loaded from the accounts and, on acceptance, makes the stores itself.

An answer of 0 says nothing about the instruction. It then runs in the VM.
-/

namespace Trjitt.Decompile.TokenKernel

/-- Compute units of a transfer signed by the owner. -/
@[inline] def cost (checked delegate native : Bool) (amount : UInt64) : UInt64 :=
  (if amount == 0 then (if checked then 122 else 94)
   else (if checked then 105 else 76) + (if native then 7 else 0)) + (if delegate then 2 else 0)

/-- What both instructions ask of the source, the destination and the authority. -/
@[inline] def movable (signer srcWritable dstWritable : Bool) (srcLen dstLen authLen : UInt64)
    (sm0 sm1 sm2 sm3 so0 so1 so2 so3 have_ del0 : UInt64) (delTag state native : UInt8)
    (dm0 dm1 dm2 dm3 : UInt64) (dstState : UInt8) (ak0 ak1 ak2 ak3 : UInt64)
    (srcLamports dstLamports amount : UInt64) : Bool :=
  signer && srcWritable && dstWritable && srcLen == 165 && dstLen == 165 &&
  authLen != 355 && authLen ≤ 10485760 && state == 1 && dstState == 1 && amount ≤ have_ &&
  sm0 == dm0 && sm1 == dm1 && sm2 == dm2 && sm3 == dm3 &&
  so0 == ak0 && so1 == ak1 && so2 == ak2 && so3 == ak3 &&
  (delTag != 1 || del0 != ak0) &&
  (native != 1 || (amount ≤ srcLamports && dstLamports ≤ 18446744073709551615 - amount))

/-- `Transfer`: accounts source, destination, authority. -/
@[export trjitt_token_transfer_cost]
def transfer (signer srcWritable dstWritable : Bool) (srcLen dstLen authLen : UInt64)
    (sm0 sm1 sm2 sm3 so0 so1 so2 so3 have_ del0 : UInt64) (delTag state native : UInt8)
    (dm0 dm1 dm2 dm3 : UInt64) (dstState : UInt8) (ak0 ak1 ak2 ak3 : UInt64)
    (srcLamports dstLamports : UInt64) (tag : UInt8) (ixLen amount : UInt64) : UInt64 :=
  if movable signer srcWritable dstWritable srcLen dstLen authLen sm0 sm1 sm2 sm3 so0 so1 so2 so3
      have_ del0 delTag state native dm0 dm1 dm2 dm3 dstState ak0 ak1 ak2 ak3
      srcLamports dstLamports amount &&
    tag == 3 && 9 ≤ ixLen && ixLen ≤ 10485760 then cost false (delTag == 1) (native == 1) amount
  else 0

/-- `TransferChecked`: accounts source, mint, destination, authority. -/
@[export trjitt_token_transfer_checked_cost]
def transferChecked (signer srcWritable dstWritable : Bool) (srcLen dstLen authLen : UInt64)
    (sm0 sm1 sm2 sm3 so0 so1 so2 so3 have_ del0 : UInt64) (delTag state native : UInt8)
    (dm0 dm1 dm2 dm3 : UInt64) (dstState : UInt8) (ak0 ak1 ak2 ak3 : UInt64)
    (srcLamports dstLamports : UInt64) (tag : UInt8) (ixLen amount : UInt64)
    (mintLen mk0 mk1 mk2 mk3 : UInt64) (mintInit mintDecimals decimals : UInt8) : UInt64 :=
  if movable signer srcWritable dstWritable srcLen dstLen authLen sm0 sm1 sm2 sm3 so0 so1 so2 so3
      have_ del0 delTag state native dm0 dm1 dm2 dm3 dstState ak0 ak1 ak2 ak3
      srcLamports dstLamports amount &&
    tag == 12 && 10 ≤ ixLen && ixLen ≤ 10485760 && mintLen == 82 &&
    mk0 == sm0 && mk1 == sm1 && mk2 == sm2 && mk3 == sm3 && mintInit == 1 && decimals == mintDecimals
  then cost true (delTag == 1) (native == 1) amount
  else 0

/-- Compute units of an SPL Token `Burn` or `BurnChecked` signed by the owner. -/
@[inline] def burnCost (checked delegate : Bool) (amount : UInt64) : UInt64 :=
  (if amount == 0 then (if checked then 160 else 149)
   else (if checked then 138 else 131)) + (if delegate then 2 else 0)

/-- First little-endian word of 1nc1nerator11111111111111111111111111111111.
    Checked against the public key and both Burn paths in TokenMintBurnBytecode. -/
abbrev incineratorWord : UInt64 := 0x6011348d72903300

/-- Common guards for SPL Token `Burn` and `BurnChecked`: accounts token, mint, authority.
    Rejects ownerless (word-0 zero or incinerator `0x6011348d72903300`) and native accounts so
    the instruction stays on the canonical owner-signed branch of `spl_token.so`. -/
@[inline] def burnable (signer acctWritable mintWritable : Bool) (acctLen mintLen authLen : UInt64)
    (am0 am1 am2 am3 ao0 ao1 ao2 ao3 have_ del0 : UInt64) (delTag state native : UInt8)
    (mk0 mk1 mk2 mk3 supply : UInt64) (mintInit : UInt8)
    (ak0 ak1 ak2 ak3 amount : UInt64) : Bool :=
  signer && acctWritable && mintWritable && acctLen == 165 && mintLen == 82 &&
  authLen != 355 && authLen ≤ 10485760 && state == 1 && native != 1 && mintInit == 1 &&
  amount ≤ have_ && amount ≤ supply &&
  am0 == mk0 && am1 == mk1 && am2 == mk2 && am3 == mk3 &&
  ao0 == ak0 && ao1 == ak1 && ao2 == ak2 && ao3 == ak3 &&
  ao0 != 0 && ao0 != incineratorWord &&
  (delTag != 1 || del0 != ak0)

/-- `Burn`: accounts token, mint, authority. -/
@[export trjitt_token_burn_cost]
def burn (signer acctWritable mintWritable : Bool) (acctLen mintLen authLen : UInt64)
    (am0 am1 am2 am3 ao0 ao1 ao2 ao3 have_ del0 : UInt64) (delTag state native : UInt8)
    (mk0 mk1 mk2 mk3 supply : UInt64) (mintInit : UInt8)
    (ak0 ak1 ak2 ak3 : UInt64) (tag : UInt8) (ixLen amount : UInt64) : UInt64 :=
  if burnable signer acctWritable mintWritable acctLen mintLen authLen am0 am1 am2 am3 ao0 ao1 ao2 ao3
      have_ del0 delTag state native mk0 mk1 mk2 mk3 supply mintInit ak0 ak1 ak2 ak3 amount &&
    tag == 8 && 9 ≤ ixLen && ixLen ≤ 10485760 then burnCost false (delTag == 1) amount
  else 0

/-- `BurnChecked`: accounts token, mint, authority. -/
@[export trjitt_token_burn_checked_cost]
def burnChecked (signer acctWritable mintWritable : Bool) (acctLen mintLen authLen : UInt64)
    (am0 am1 am2 am3 ao0 ao1 ao2 ao3 have_ del0 : UInt64) (delTag state native : UInt8)
    (mk0 mk1 mk2 mk3 supply : UInt64) (mintInit : UInt8)
    (ak0 ak1 ak2 ak3 : UInt64) (tag : UInt8) (ixLen amount : UInt64)
    (mintDecimals decimals : UInt8) : UInt64 :=
  if burnable signer acctWritable mintWritable acctLen mintLen authLen am0 am1 am2 am3 ao0 ao1 ao2 ao3
      have_ del0 delTag state native mk0 mk1 mk2 mk3 supply mintInit ak0 ak1 ak2 ak3 amount &&
    tag == 15 && 10 ≤ ixLen && ixLen ≤ 10485760 && decimals == mintDecimals
  then burnCost true (delTag == 1) amount
  else 0

/-- Compute units of an SPL Token `MintTo` or `MintToChecked` signed by the mint authority. -/
@[inline] def mintToCost (checked : Bool) (amount : UInt64) : UInt64 :=
  if amount == 0 then (if checked then 163 else 132)
  else (if checked then 153 else 120)

/-- Common guards for SPL Token `MintTo` and `MintToChecked`: accounts mint, dest, authority. -/
@[inline] def mintable (signer mintWritable dstWritable : Bool) (mintLen dstLen authLen : UInt64)
    (mk0 mk1 mk2 mk3 : UInt64) (maTag : UInt8) (ma0 ma1 ma2 ma3 supply : UInt64) (mintInit : UInt8)
    (dm0 dm1 dm2 dm3 : UInt64) (dstState dstNative : UInt8)
    (ak0 ak1 ak2 ak3 amount : UInt64) : Bool :=
  signer && mintWritable && dstWritable && mintLen == 82 && dstLen == 165 &&
  authLen != 355 && authLen ≤ 10485760 && mintInit == 1 && maTag == 1 &&
  dstState == 1 && dstNative != 1 &&
  supply ≤ 18446744073709551615 - amount &&
  dm0 == mk0 && dm1 == mk1 && dm2 == mk2 && dm3 == mk3 &&
  ma0 == ak0 && ma1 == ak1 && ma2 == ak2 && ma3 == ak3

/-- `MintTo`: accounts mint, dest, authority. -/
@[export trjitt_token_mint_to_cost]
def mintTo (signer mintWritable dstWritable : Bool) (mintLen dstLen authLen : UInt64)
    (mk0 mk1 mk2 mk3 : UInt64) (maTag : UInt8) (ma0 ma1 ma2 ma3 supply : UInt64) (mintInit : UInt8)
    (dm0 dm1 dm2 dm3 : UInt64) (dstState dstNative : UInt8)
    (ak0 ak1 ak2 ak3 : UInt64) (tag : UInt8) (ixLen amount : UInt64) : UInt64 :=
  if mintable signer mintWritable dstWritable mintLen dstLen authLen mk0 mk1 mk2 mk3 maTag
      ma0 ma1 ma2 ma3 supply mintInit dm0 dm1 dm2 dm3 dstState dstNative ak0 ak1 ak2 ak3 amount &&
    tag == 7 && 9 ≤ ixLen && ixLen ≤ 10485760 then mintToCost false amount
  else 0

/-- `MintToChecked`: accounts mint, dest, authority. -/
@[export trjitt_token_mint_to_checked_cost]
def mintToChecked (signer mintWritable dstWritable : Bool) (mintLen dstLen authLen : UInt64)
    (mk0 mk1 mk2 mk3 : UInt64) (maTag : UInt8) (ma0 ma1 ma2 ma3 supply : UInt64) (mintInit : UInt8)
    (dm0 dm1 dm2 dm3 : UInt64) (dstState dstNative : UInt8)
    (ak0 ak1 ak2 ak3 : UInt64) (tag : UInt8) (ixLen amount : UInt64)
    (mintDecimals decimals : UInt8) : UInt64 :=
  if mintable signer mintWritable dstWritable mintLen dstLen authLen mk0 mk1 mk2 mk3 maTag
      ma0 ma1 ma2 ma3 supply mintInit dm0 dm1 dm2 dm3 dstState dstNative ak0 ak1 ak2 ak3 amount &&
    tag == 14 && 10 ≤ ixLen && ixLen ≤ 10485760 && decimals == mintDecimals
  then mintToCost true amount
  else 0

end Trjitt.Decompile.TokenKernel
