import Trjitt.Decompile.Token2022Cert

/-!
# Kernel-checked `SymPlan` runs for extended KYC mints + 170-byte `ImmutableOwner` ATAs

Covers a 207-byte Token-2022 mint carrying `DefaultAccountState` (tag `6`,
length `1`) and `PermanentDelegate` (tag `12`, length `32`) paired with two
170-byte `ImmutableOwner` associated token accounts:
* `byPermDelegate = true`: the mint's `PermanentDelegate` signs and transfers
  tokens out of `src` without the account owner's signature or delegate slot;
* `byPermDelegate = false`: `src.owner` signs when distinct from the permanent
  delegate.
-/

namespace Trjitt.Decompile.Token2022Static
open Sbpf Layout Sym

abbrev kycMintH : Nat := after first 170
abbrev kycDstH : Nat := after kycMintH 207
abbrev kycAuthH : Nat := after kycDstH 170
abbrev kycIx : Nat := after kycAuthH 0 + 8
abbrev kycInputSize : Nat := kycIx + 42

def kycSeg1Steps (byPermDelegate : Bool) : Nat :=
  if byPermDelegate then 2640 else 2632

def kycSteps (byPermDelegate : Bool) : Nat :=
  kycSeg1Steps byPermDelegate + 230 + 1

def kycCu (byPermDelegate : Bool) : Nat :=
  if byPermDelegate then 3011 else 3003

def kycOwnerHints1 : List Bool :=
  [true, false, false, true, false, false, true, false, false, true, true, false,
   false, false, false, true, false, false, false, true, false, false, true, false,
   false, false, true, false, false, false, false, false, false, true, true, true,
   true, false, false, false, false, true, false, true, false, false, false, false,
   false, false]

def kycPermHints1 : List Bool :=
  [true, false, false, true, false, false, true, false, false, true, true, false,
   false, false, false, true, false, false, false, true, false, false, true, false,
   false, false, true, false, false, false, false, false, false, true, true, false,
   false, false, false, false, false, false, false, true, false, true, false, false,
   false, false, false, false]

def kycHints1 (byPermDelegate : Bool) : List Bool :=
  if byPermDelegate then kycPermHints1 else kycOwnerHints1

def kycSeg1Conds (byPermDelegate : Bool) : List Cond :=
  (if byPermDelegate then kycPermSeg1Chrono kycMintH kycDstH kycAuthH kycIx
   else kycOwnerSeg1Chrono kycMintH kycDstH kycAuthH kycIx).reverse

def kycPlanOk (gaps : Bool) (byPermDelegate : Bool) : Bool :=
  checkPlan2
    (mkCtx gaps (layoutKnown true true true) kycInputSize)
    (· == 31775)
    (kycCu byPermDelegate)
    (kycSeg1Steps byPermDelegate)
    230
    entrySt
    (kycHints1 byPermDelegate)
    [false, false, false]
    (kycCu byPermDelegate)
    (expectedInLog 170 207 170 kycMintH kycDstH kycAuthH kycIx)
    (kycSeg1Conds byPermDelegate)
    (seg2Chrono kycDstH kycIx).reverse

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32768 in
theorem kyc_perm_plan_ok (gaps : Bool) : kycPlanOk gaps true = true := by
  cases gaps <;> decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32768 in
theorem kyc_owner_plan_ok (gaps : Bool) : kycPlanOk gaps false = true := by
  cases gaps <;> decide +kernel

theorem kyc_plan_ok (gaps : Bool) (byPermDelegate : Bool) : kycPlanOk gaps byPermDelegate = true := by
  cases byPermDelegate
  · exact kyc_owner_plan_ok gaps
  · exact kyc_perm_plan_ok gaps

#trjitt_verify_axioms kyc_perm_plan_ok
#trjitt_verify_axioms kyc_owner_plan_ok
#trjitt_verify_axioms kyc_plan_ok

end Trjitt.Decompile.Token2022Static
