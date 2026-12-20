import Trjitt.Decompile.Token2022Routes

namespace Trjitt.Decompile.Token2022FullSpec
set_option maxHeartbeats 9000000
set_option maxRecDepth 64000

theorem guard_checked : guardPath.check .guard = true := by decide +kernel
#trjitt_verify_axioms guard_checked

theorem self_checked : selfPath.check .self = true := by decide +kernel
#trjitt_verify_axioms self_checked

end Trjitt.Decompile.Token2022FullSpec
