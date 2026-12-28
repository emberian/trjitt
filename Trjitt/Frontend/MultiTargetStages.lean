-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Frontend.MultiTarget

/-!
# What the Full pipeline makes of the nested loop

The equality compares all packed bytes and the whole leader map, and the header theorem accounts for the remaining fields. Naming the
result avoids reducing the pipeline again for every target.
-/
set_option autoImplicit false

namespace Trjitt.StructuredImp.Nested
open Sbpf Ir Backend

set_option maxRecDepth 36000
set_option maxHeartbeats 1000000

def finalIR :=
  let p := packed.setSlot 12 (.fastFrameStoreReg .b8 3 (-16))
  let p := p.setSlot 13 (.alu64Reg .mov 7 3)
  let p := p.setSlot 15 (.fastFrameStoreReg .b8 7 (-8))
  p.setSlot 23 (.fastFrameLoad .b8 7 (-8))

private def payload (p : PackedIrProg) :=
  (p.slots.data, p.leaders.bytes.data, p.leaders.numBits)

private theorem same {p q : PackedIrProg} (h : SameHeader p q) (e : p.entryPc = q.entryPc)
    (b : payload p = payload q) : p = q := by
  obtain ⟨v, cfg, n, raw⟩ := h
  cases p with | mk _ _ _ _ slots leaders =>
    cases q with | mk _ _ _ _ slots' leaders' =>
      cases slots; cases slots'
      cases leaders with | mk _ bytes =>
        cases leaders' with | mk _ bytes' =>
          cases bytes; cases bytes'
          simp only [payload, Prod.mk.injEq] at b
          dsimp only at v cfg n raw e
          obtain ⟨rfl, rfl, rfl⟩ := b
          subst_vars; rfl

theorem final_eq : optimized = finalIR := by
  change OptPreset.full.pass.run packed = finalIR
  have h := OptPreset.full.header packed
  apply same
  · exact h.1.trans (show SameHeader packed finalIR by
      simp only [SameHeader, finalIR, PackedIrProg.setSlot_version, PackedIrProg.setSlot_cfg,
        PackedIrProg.setSlot_numSlots, PackedIrProg.setSlot_rawText, and_self])
  · simpa only [finalIR, PackedIrProg.setSlot_entryPc] using h.2
  · decide +kernel

#trjitt_verify_axioms final_eq

end Trjitt.StructuredImp.Nested
