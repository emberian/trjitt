import Trjitt.Compile.WethTransfer
import Trjitt.Lcnf.ReflectDef

/-!
# `wethTransfer` as an LCNF function

`#trjitt_reflect_def` reads the definition `wethTransfer` and adds `wethTransferLcnf`, the
first-order program the compiler takes, with theorems the kernel checks:
`wethTransferLcnf_eq_lean_def` (for every input address, memory and `fuel ≥ 181`,
`evalLcnfFun fuel wethTransferLcnf [inp] mem = wethTransfer inp mem`) and
`wethTransferLcnf_ne_outOfFuel` (it does not run out of fuel). The reflector itself is not
trusted: a wrong translation makes the proof fail.

The definition is in `Trjitt.Compile.WethTransfer`, which does not import the reflector, so
that its specification (`Trjitt.Compile.WethSpec`) can be used without it.
-/

namespace Trjitt.Compile.Weth
open Trjitt.Sbpf Trjitt.Lcnf

#trjitt_reflect_def wethTransfer as wethTransferLcnf

#trjitt_verify_axioms Trjitt.Compile.Weth.wethTransferLcnf_qtt_linear
#trjitt_verify_axioms Trjitt.Compile.Weth.wethTransferLcnf_eq_lean_def
#trjitt_verify_axioms Trjitt.Compile.Weth.wethTransferLcnf_ne_outOfFuel
#trjitt_verify_axioms Trjitt.Compile.Weth.wethTransferLcnf_erased_and_imp_eq_lean_def

end Trjitt.Compile.Weth
