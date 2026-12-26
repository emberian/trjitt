import Trjitt.Decompile.TokenLifecyclePaths

/-! Transfer layouts 8 to 14 of `TokenLifecycle.layouts`, checked by the kernel. The checks are
split over modules so that they run side by side. -/

namespace Trjitt.Decompile.TokenLifecycle

theorem layouts_ok2 : ((layouts.drop 7).take 7).all Layout.ok = true := by decide +kernel

end Trjitt.Decompile.TokenLifecycle
