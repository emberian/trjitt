import Trjitt.Decompile.Token2022Routes

namespace Trjitt.Decompile.Token2022FullSpec
set_option maxHeartbeats 9000000
set_option maxRecDepth 64000

theorem funds_checked (gaps : Bool) : fundsPath.check gaps .insufficient = true := by
  cases gaps <;> decide +kernel
#trjitt_verify_axioms funds_checked

theorem frozen_checked (gaps : Bool) : frozenPath.check gaps .frozen = true := by
  cases gaps <;> decide +kernel
#trjitt_verify_axioms frozen_checked

theorem mint_checked (gaps : Bool) : mintPath.check gaps .wrongMint = true := by
  cases gaps <;> decide +kernel
#trjitt_verify_axioms mint_checked

theorem decimals_checked (gaps : Bool) : decimalsPath.check gaps .decimals = true := by
  cases gaps <;> decide +kernel
#trjitt_verify_axioms decimals_checked

end Trjitt.Decompile.Token2022FullSpec
