import Trjitt.Decompile.TokenLifecyclePaths

/-! Transfer layouts 1 to 7 of `TokenLifecycle.layouts`, checked by the kernel. The checks are
split over modules so that they run side by side. -/

namespace Trjitt.Decompile.TokenLifecycle

theorem layouts_ok1 : ((layouts.drop 0).take 7).all Layout.ok = true := by decide +kernel

end Trjitt.Decompile.TokenLifecycle
