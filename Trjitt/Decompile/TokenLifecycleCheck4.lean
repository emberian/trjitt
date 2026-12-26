import Trjitt.Decompile.TokenLifecyclePaths

/-! Transfer layouts 22 to 27 of `TokenLifecycle.layouts`, and the two of a close, checked by the kernel. The checks are
split over modules so that they run side by side. -/

namespace Trjitt.Decompile.TokenLifecycle

theorem layouts_ok4 : ((layouts.drop 21).take 7).all Layout.ok = true := by decide +kernel

theorem closing_ok : ∀ same, Closing.ok same = true := by decide +kernel
end Trjitt.Decompile.TokenLifecycle
