import Trjitt.Decompile.Token2022Routes

namespace Trjitt.Decompile.Token2022FullSpec
set_option maxHeartbeats 9000000
set_option maxRecDepth 64000

theorem funds_checked : fundsPath.check .insufficient = true := by decide +kernel
#trjitt_verify_axioms funds_checked

theorem frozen_checked : frozenPath.check .frozen = true := by decide +kernel
#trjitt_verify_axioms frozen_checked

theorem mint_checked : mintPath.check .wrongMint = true := by decide +kernel
#trjitt_verify_axioms mint_checked

theorem decimals_checked : decimalsPath.check .decimals = true := by decide +kernel
#trjitt_verify_axioms decimals_checked

end Trjitt.Decompile.Token2022FullSpec
