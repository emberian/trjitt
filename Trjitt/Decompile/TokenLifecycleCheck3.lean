import Trjitt.Decompile.TokenLifecyclePaths

/-! Transfer layouts 15 to 21 of `TokenLifecycle.layouts`, checked by the kernel. The checks are
split over modules so that they run side by side. -/

namespace Trjitt.Decompile.TokenLifecycle

theorem layouts_ok3 : ((layouts.drop 14).take 7).all Layout.ok = true := by decide +kernel

end Trjitt.Decompile.TokenLifecycle
