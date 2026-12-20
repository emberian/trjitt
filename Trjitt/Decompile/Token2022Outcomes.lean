import Trjitt.Decompile.Token2022Examples

namespace Trjitt.Decompile.Token2022FullSpec
open Sbpf Layout Sym Token Token2022 Token2022Static

set_option maxRecDepth 48000
set_option maxHeartbeats 3000000

theorem model_witness (r : Route) :
    evalTransferCheckedSpec (fixture r) { height := depth r } = model r := by
  unfold evalTransferCheckedSpec
  rw [input_witness]
  cases r <;> decide +kernel

#trjitt_verify_axioms model_witness

end Trjitt.Decompile.Token2022FullSpec
