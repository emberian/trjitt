import Trjitt.Decompile.Token2022FeePaths

namespace Trjitt.Decompile.Token2022FullSpec.Fees

-- Share the symbolic prefix across the division, cap and settlement arms.
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000

private theorem contiguous : front false (check false) := by decide +kernel
private theorem gapped : front true (check true) := by decide +kernel

theorem fee_checked (gaps : Bool) : front gaps (check gaps) := by
  cases gaps
  · exact contiguous
  · exact gapped

#trjitt_verify_axioms fee_checked
end Trjitt.Decompile.Token2022FullSpec.Fees
