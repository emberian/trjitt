import Trjitt.Decompile.Token2022Cert

/-!
# Kernel-checked `SymPlan` runs for base 165-byte and 170-byte `ImmutableOwner` ATAs

Covers all four `(srcImm, dstImm) : Bool × Bool` combinations of base 165-byte
token accounts and mainnet 170-byte `ImmutableOwner` associated token accounts
(`AccountType::Account = 2` at `+165` followed by `ExtensionType::ImmutableOwner = 7`,
length `0`, at `+166..170`) against an 82-byte mint on `TransferChecked` (tag 12).
-/

namespace Trjitt.Decompile.Token2022Static
open Sbpf Layout Sym

def ataSrcLen (srcImm : Bool) : Nat := if srcImm then 170 else 165
def ataDstLen (dstImm : Bool) : Nat := if dstImm then 170 else 165
def ataMintH (srcImm : Bool) : Nat := after first (ataSrcLen srcImm)
def ataDstH (srcImm : Bool) : Nat := after (ataMintH srcImm) 82
def ataAuthH (srcImm dstImm : Bool) : Nat := after (ataDstH srcImm) (ataDstLen dstImm)
def ataIx (srcImm dstImm : Bool) : Nat := after (ataAuthH srcImm dstImm) 0 + 8
def ataInputSize (srcImm dstImm : Bool) : Nat := ataIx srcImm dstImm + 42

def ataSeg1Steps (srcImm dstImm : Bool) : Nat :=
  1420 + (if srcImm then 120 else 0) + (if dstImm then 120 else 0)

def ataSteps (srcImm dstImm : Bool) : Nat :=
  ataSeg1Steps srcImm dstImm + 230 + 1

def ataCu (srcImm dstImm : Bool) : Nat :=
  1791 + (if srcImm then 120 else 0) + (if dstImm then 120 else 0)

def ownerHints1 : List Bool :=
  [true, false, false, true, false, false, true, false, false, true, true, false,
   false, false, false, true, false, false, false, true, false, false, true, false,
   false, false, true, false, false, false, false, false, false, true, true, false,
   false, false, false, true, false, true, false, false, false, false, false, false]

def tailHints2 : List Bool := [false, false, false]

def ataPlanOk (gaps : Bool) (srcImm dstImm : Bool) : Bool :=
  let mH := ataMintH srcImm
  let dH := ataDstH srcImm
  let aH := ataAuthH srcImm dstImm
  let ix := ataIx srcImm dstImm
  checkPlan2
    (mkCtx gaps (layoutKnown srcImm dstImm false) (ataInputSize srcImm dstImm))
    (· == 31775)
    (ataCu srcImm dstImm)
    (ataSeg1Steps srcImm dstImm)
    230
    entrySt
    ownerHints1
    tailHints2
    (ataCu srcImm dstImm)
    (expectedInLog (ataSrcLen srcImm).toUInt64 82 (ataDstLen dstImm).toUInt64 mH dH aH ix)
    (ownerSeg1Chrono mH dH aH ix).reverse
    (seg2Chrono dH ix).reverse

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem plain165_plan_ok (gaps : Bool) : ataPlanOk gaps false false = true := by
  cases gaps <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem ata170_both_plan_ok (gaps : Bool) : ataPlanOk gaps true true = true := by
  cases gaps <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem ata170_src_plan_ok (gaps : Bool) : ataPlanOk gaps true false = true := by
  cases gaps <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem ata170_dst_plan_ok (gaps : Bool) : ataPlanOk gaps false true = true := by
  cases gaps <;> decide +kernel

theorem ata_plan_ok (gaps : Bool) (srcImm dstImm : Bool) : ataPlanOk gaps srcImm dstImm = true := by
  cases srcImm <;> cases dstImm
  · exact plain165_plan_ok gaps
  · exact ata170_dst_plan_ok gaps
  · exact ata170_src_plan_ok gaps
  · exact ata170_both_plan_ok gaps

#trjitt_verify_axioms plain165_plan_ok
#trjitt_verify_axioms ata170_both_plan_ok
#trjitt_verify_axioms ata170_src_plan_ok
#trjitt_verify_axioms ata170_dst_plan_ok
#trjitt_verify_axioms ata_plan_ok

end Trjitt.Decompile.Token2022Static
