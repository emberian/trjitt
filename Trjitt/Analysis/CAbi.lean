import Trjitt.Analysis.Driver

/-!
# C-ABI export of the static contract analysis (`trjitt_host_analyze_elf`)
-/

namespace Trjitt.Analysis

open Trjitt.Sbpf

/-- Backing export of `trjitt_host_analyze_elf`.

* `regsLe`: 11 little-endian `u64` entry registers;
* `input`, `mask`: the template input bytes and the per-byte "varies per call" marker;
* `acctTable`: one `(hdr_off, data_len)` pair of little-endian `u64` per account, with
  `hdr_off = 2^64 - 1` for a duplicate record;
* `budget`: bound on abstract steps (`0` selects the default).

Returns the `summaryBytes`-byte image of `trjitt_contract_summary_t`. -/
@[export trjitt_cabi_analyze_shape]
def analyzeShapeCAbi (elf : ByteArray) (regsLe : ByteArray) (stackLen heapLen : UInt64)
    (input mask : ByteArray) (acctTable : ByteArray) (budget : UInt64) : ByteArray :=
  match loadProgram elf with
  | .error _ => ({ certified := false, refusalKind := 5 } : ContractSummary).toBytes
  | .ok l =>
    if regsLe.size < 88 || mask.size != input.size then
      ({ certified := false, refusalKind := 5 } : ContractSummary).toBytes
    else
      let regs := (Array.range 11).map fun i => readU64LE regsLe (8 * i)
      let accts := (Array.range (acctTable.size / 16)).map fun i =>
        let hdr := readU64LE acctTable (16 * i)
        if hdr == 0xFFFFFFFFFFFFFFFF then none
        else some ({ hdr := hdr.toNat, dataLen := (readU64LE acctTable (16 * i + 8)).toNat } : AcctSlot)
      let steps := if budget == 0 then defaultBudget else budget.toNat
      let sh := mkEntryShape l regs stackLen.toNat heapLen.toNat input mask
      (summarize (analyze l.prog sh steps (exploreFuel steps)) accts).toBytes

end Trjitt.Analysis
