import Trjitt.Ir.QuickFrontWindowsMain
import Trjitt.Ir.QuickFrontWindowsNew

/-! # Windows: the new code and main's finish a group alike

`flush_windows` is the end of a group in `QuickFront.lower`, `lower_group` a group in `FusedPipeline.lowerLoop`; both write `grouped`. -/
namespace Trjitt.Ir.QuickFront

#trjitt_verify_axioms winOf_start
#trjitt_verify_axioms winOf_congr
#trjitt_verify_axioms winOf_isSome
#trjitt_verify_axioms flush_windows
#trjitt_verify_axioms lower_group

end Trjitt.Ir.QuickFront
