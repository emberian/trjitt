import Trjitt.Decompile.Token2022AtaPaths

/-!
The bank model uses the loader's slice and the benchmark stack. Check the
read-only mint branch both there and on the production stack and image.
The sixth branch tests the mint's writable bit. Its two arms cost the same.
-/
namespace Trjitt.Decompile.Token2022Bank
open Sbpf Sym Token2022Static

def context (bank s d : Bool) : Ctx :=
  let cx := mkCtx false (layoutKnown s d false) (ataInputSize s d)
  if bank then
    { cx with stack := ⟨0x200000000,131072⟩, rodata := ⟨4294967584,576528⟩, ro := roTable }
  else cx

def tests (s d : Bool) : List Cond :=
  let m := ataMintH s
  let t := ataDstH s
  let ix := ataIx s d
  let cs := ownerSeg1Chrono m t (ataAuthH s d) ix ++ seg2Chrono t ix
  cs.set 5 (.jcc false .eq (.rd .b1 (m + 2)) (.k 0) true)

def stores (s d : Bool) : Log :=
  expectedInLog (ataSrcLen s).toUInt64 82 (ataDstLen d).toUInt64
    (ataMintH s) (ataDstH s) (ataAuthH s d) (ataIx s d)

def plan (bank s d : Bool) : Bool :=
  let hints := ownerHints1.set 5 true ++ tailHints2
  match Sym.run (context bank s d) none (fun _ => false) (ataCu s d) (ataSteps s d)
      entrySt hints [] with
  | .ok (.exit t, [], cs) =>
    decide (cs = (tests s d).reverse) && decide (t.reg 0 = .k 0) &&
    decide (t.used = ataCu s d) && decide (t.input = stores s d)
  | _ => false

set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private theorem plain (bank : Bool) : plan bank false false := by
  cases bank <;> decide +kernel
private theorem srcAta (bank : Bool) : plan bank true false := by
  cases bank <;> decide +kernel
private theorem dstAta (bank : Bool) : plan bank false true := by
  cases bank <;> decide +kernel
private theorem both (bank : Bool) : plan bank true true := by
  cases bank <;> decide +kernel

theorem checked (bank s d : Bool) : plan bank s d := by
  cases s <;> cases d
  · exact plain bank
  · exact dstAta bank
  · exact srcAta bank
  · exact both bank

#trjitt_verify_axioms checked
end Trjitt.Decompile.Token2022Bank
