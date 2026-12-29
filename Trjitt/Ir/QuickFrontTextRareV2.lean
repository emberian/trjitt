import Trjitt.Ir.QuickFrontTextRare

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Trjitt.Ir.QuickFront.Text
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor FastFrontend

open_private Trjitt.Ir.FastFrontend.regs_ok Trjitt.Ir.FastFrontend.regs_store Trjitt.Ir.FastFrontend.u8_ne10 Trjitt.Ir.FastFrontend.le10 from Trjitt.Ir.FastFrontend

variable {T : ByteArray} {n pc : Nat} {d s : UInt8} {off : UInt16} {imm imm' : UInt32}

set_option maxHeartbeats 4000000 in
theorem rare_v2 {opc : UInt8} (hr : readRawWord T pc = some ⟨opc, d, s, Int16.ofUInt16 off, imm⟩) (a : Acc .v2 T n pc opc d s off imm) (h : opc ∈ rare .v2) (x y : UInt32) :
    Is .v2 T n pc (slotW .v2 opc d s off imm imm' x y) 1 := by
  simp only [rare, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rare_op a hr

#trjitt_verify_axioms rare_v2
end Trjitt.Ir.QuickFront.Text
