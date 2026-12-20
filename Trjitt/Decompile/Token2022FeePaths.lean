import Trjitt.Decompile.Token2022Routes

namespace Trjitt.Decompile.Token2022FullSpec
set_option maxHeartbeats 9000000
set_option maxRecDepth 64000

theorem fee_checked : feePath.check .fee = true := by decide +kernel
#trjitt_verify_axioms fee_checked

end Trjitt.Decompile.Token2022FullSpec
