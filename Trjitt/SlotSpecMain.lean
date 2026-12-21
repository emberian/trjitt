import Trjitt.SlotSpecBench

/-! Standalone entry point for `trjitt-slot-spec` (same driver as `trjitt slot-spec`). -/

def main (args : List String) : IO UInt32 :=
  Trjitt.SlotSpecBench.main args
