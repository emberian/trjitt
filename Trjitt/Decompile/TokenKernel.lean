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

end Trjitt.Decompile.TokenKernel
