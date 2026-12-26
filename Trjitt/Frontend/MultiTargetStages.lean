-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Frontend.MultiTarget

/-!
# Kernel certificates for the four stages of the nested loop

A stage equality compares all packed bytes and the whole leader map.
The header theorems account for the remaining fields. Naming the result
of each stage avoids reducing the input pipeline again for every target.
-/
set_option autoImplicit false

namespace Trjitt.StructuredImp.Nested
open Sbpf Ir Backend

set_option maxRecDepth 36000
set_option maxHeartbeats 1000000

private def framed :=
  let p := packed.setSlot 12 (.fastFrameStoreReg .b8 3 (-16))
  let p := p.setSlot 13 (.alu64Reg .mov 7 3)
  let p := p.setSlot 15 (.fastFrameStoreReg .b8 7 (-8))
  p.setSlot 23 (.fastFrameLoad .b8 7 (-8))

private def pruned := framed.setSlot 4 (.nop 1)
private def hoisted := pruned.setSlot 5 (.nop 1)
def finalIR := hoisted.setSlot 9 (.alu64Imm .lsh 5 1)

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

private theorem frame_check : OptPreset.full.pass.run packed = framed := by
  have h := OptPreset.full.header packed
  apply same
  · exact h.1.trans (show SameHeader packed framed by
      simp only [SameHeader, framed, PackedIrProg.setSlot_version, PackedIrProg.setSlot_cfg,
        PackedIrProg.setSlot_numSlots, PackedIrProg.setSlot_rawText, and_self])
  · simpa only [framed, PackedIrProg.setSlot_entryPc] using h.2
  · decide +kernel

private theorem patch {p q : PackedIrProg} (i : Nat) (op : IrOpView)
    (h : ProgHeaderEq q p) (b : payload q = payload (p.setSlot i op)) :
    q = p.setSlot i op := by
  apply same _ _ b
  · simpa only [SameHeader, PackedIrProg.setSlot_version, PackedIrProg.setSlot_cfg,
      PackedIrProg.setSlot_numSlots, PackedIrProg.setSlot_rawText] using SameHeader.of_hdr h
  · simpa only [PackedIrProg.setSlot_entryPc] using h.entryPc_eq

private theorem bits_check : KnownBitsElide.run framed = pruned :=
  patch 4 (.nop 1) (KnownBitsElide.header framed) (by decide +kernel)

private theorem loop_check : LoopLicm.optimize pruned = hoisted :=
  patch 5 (.nop 1) (LoopLicm.header pruned) (by decide +kernel)

private theorem gvn_check : cfgGvnConstPropPass.run hoisted = finalIR :=
  patch 9 (.alu64Imm .lsh 5 1) (cfgGvnConstPropPass_hdr hoisted) (by decide +kernel)

theorem final_eq : optimized = finalIR := by
  rw [optimized, VerifiedFrontend.Pipeline.general_run]
  simp only [Function.comp_apply, frame_check, GeneralMiddleend.knownBitsElidePass,
    KnownBitsElide.knownBitsElide, bits_check, LoopLicm.loopLicmPass, loop_check, gvn_check]

#trjitt_verify_axioms final_eq

end Trjitt.StructuredImp.Nested
