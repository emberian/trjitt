-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatParts
/-! What `starts` leaves: the public entries of a program with a `callx`, and what the flags say. -/
set_option autoImplicit false
namespace Trjitt.Ir.FlatOptimizer
open Trjitt.Sbpf Trjitt.FastByteSlab

/-- `u`: every slot behind a call; and only slots that hold an operation, stand behind a call or a return, or are where a branch goes. -/
structure Entries (p : PackedIrProg) (u : ByteArray) : Prop where
  size   : u.size = (setSize p.numSlots.toUInt32).toNat + 64
  behind : ∀ q, q + 1 < p.numSlots → (p.getSlot q).isCall = true → bit u (q + 1).toUInt32 = true
  heads  : ∀ q < p.numSlots, bit u q.toUInt32 = true → p.getSlot q ≠ .empty ∨ (∃ a, a + 1 = q ∧ ((p.getSlot a).isCall = true ∨ p.getSlot a = .exit)) ∨
    ∃ a < p.numSlots, (p.getSlot a).isBlockTerminator = true ∧ HasFlowEdge p a q

structure FlagsOk (p : PackedIrProg) (flags : UInt32) : Prop where
  calls : flags &&& 3 ≠ 0 ↔ (scanProgFlags p).hasIntCalls = true
  callx : flags &&& 2 ≠ 0 ↔ HasCallx p

/-- The text says no more calls than the slots do. -/
def CallsShown (p : PackedIrProg) : Prop := ∀ q < p.numSlots, Returns p q → (p.getSlot q).isCall = true

end Trjitt.Ir.FlatOptimizer
