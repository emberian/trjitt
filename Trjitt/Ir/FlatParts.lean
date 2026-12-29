-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatOptimizer
import Trjitt.Ir.TargetIrWfPasses

/-!
# What the walks of the flat optimizer say to each other

One predicate for each table that a walk leaves behind, and nothing about how it was made. The programs: `p` (the input with the public entries of `walks`), then with the slots of
`forward`, `chains`, `bury`, `macros`.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.FusedPipeline (ForwardSlotRel FusedFrameWinSlotRel)

/-- `p` with other slots, or other leaders. -/
abbrev withSlots (p : PackedIrProg) (s : ByteArray) : PackedIrProg := { p with slots := s }
abbrev withLead (p : PackedIrProg) (l : ByteArray) : PackedIrProg := { p with leaders := ⟨p.numSlots, l⟩ }

/-! ## Words -/

/-- The words of a slot are the code of its operation, and it names no register above 15. -/
structure PlainAt (p : PackedIrProg) (q : Nat) : Prop where
  code : (p.getSlot q).encodeSlot = p.getSlotRaw q
  regs : tagOf (p.getSlotRaw q).1 = 17 ∨ (p.getSlotRaw q).1 &&& 0xF0F00000 = 0

structure Sized (p : PackedIrProg) : Prop where
  slots : p.slots.size = 16 * p.numSlots
  lt    : p.numSlots < 2 ^ 27
  pos   : 0 < p.numSlots
  entry : p.entryPc < p.numSlots

/-- What a walk may take for granted of the program it reads. `top`: the greatest tag. -/
structure Plain (top : UInt32) (p : PackedIrProg) : Prop extends Sized p where
  at_  : ∀ q < p.numSlots, PlainAt p q
  tags : ∀ q < p.numSlots, tagOf (p.getSlotRaw q).1 ≤ top
  /-- An `lddw` has its second half behind it. -/
  wide : ∀ q < p.numSlots, ∀ d v, p.getSlot q = .lddw d v → q + 1 < p.numSlots ∧ p.getSlot (q + 1) = .empty

/-! ## The table of blocks -/

/-- Word `k` (in bytes) of block `b`. -/
def wordOf (B : ByteArray) (b k : Nat) : UInt32 := baReadU32LE B (32 * b + k)
def first (B : ByteArray) (b : Nat) : Nat := (wordOf B b 0).toNat
def stop (B : ByteArray) (b : Nat) : Nat := (wordOf B b 4).toNat
def degree (B : ByteArray) (b : Nat) : UInt32 := wordOf B b 28 &&& 3
def IsStart (B : ByteArray) (nb t : Nat) : Prop := ∃ b < nb, first B b = t

/-- The run comes back behind slot `q`: from a call, or from a call of the text, which a `callx` into the middle of a block may run. -/
def Returns (p : PackedIrProg) (q : Nat) : Prop :=
  (p.getSlot q).isCall = true ∨ (HasCallx p ∧ p.getSlot q ≠ .empty ∧ rawTextIsCallOpcode p q = true)

/-- Slot `q` is the last operation of block `a`. -/
def EndsAt (p : PackedIrProg) (B : ByteArray) (a q : Nat) : Prop := q + 1 = stop B a ∨ (q + 2 = stop B a ∧ p.getSlot (q + 1) = .empty)

/-- Nothing but branches and the slot in front leads to `t`. -/
structure Free (p : PackedIrProg) (t : Nat) : Prop where
  entry  : t ≠ p.entryPc
  behind : ∀ q, q + 1 = t → ¬ Returns p q
  /-- A call to the second half of an `lddw` halts. -/
  callee : p.getSlot t ≠ .empty → ∀ q < p.numSlots, ∀ c, p.getSlot q = .callImm c → c.toNat ≠ t

/-- The blocks tile the program, control enters a block at its start only, and leaves it from its last operation only. -/
structure Blocks (p : PackedIrProg) (B : ByteArray) (nb : Nat) : Prop where
  pos    : 0 < nb
  size   : 32 * nb ≤ B.size
  zero   : first B 0 = 0
  lt     : ∀ b < nb, first B b < stop B b
  next   : ∀ b, b + 1 < nb → stop B b = first B (b + 1)
  last   : stop B (nb - 1) = p.numSlots
  /-- No block ends inside an `lddw`. -/
  whole  : ∀ b < nb, ∀ d v, p.getSlot (stop B b - 1) ≠ .lddw d v
  /-- Behind a branch, a call or a return. -/
  leaves : ∀ q, q + 1 < p.numSlots → (p.getSlot q).isBlockTerminator = true ∨ Returns p q → IsStart B nb (q + 1)
  jumps  : ∀ q < p.numSlots, ∀ t < p.numSlots, (p.getSlot q).isBlockTerminator = true → HasFlowEdge p q t → IsStart B nb t
  callee : ∀ q < p.numSlots, ∀ c, p.getSlot q = .callImm c → c.toNat < p.numSlots → p.getSlot c.toNat ≠ .empty → IsStart B nb c.toNat
  entry  : IsStart B nb p.entryPc
  lead   : ∀ t < p.numSlots, p.isLeader t = true → IsStart B nb t
  /-- The upper half of the last word is the tag of the last slot, exact for branches, calls and returns. -/
  tag    : ∀ b < nb, ∀ k : UInt32, 10 ≤ k → k ≤ 18 → (wordOf B b 28 >>> 16 = k ↔ tagOf (p.getSlotRaw (stop B b - 1)).1 = k)
  pub    : ∀ b < nb, p.isLeader (first B b) = true → wordOf B b 28 &&& 4 ≠ 0
  /-- A degree below 3 is exact: it names the blocks whose last operations lead here, and nothing else does. -/
  into   : ∀ b < nb, degree B b ≠ 3 → Free p (first B b) ∧ ∀ q < p.numSlots, HasFlowEdge p q (first B b) →
    ∃ a : UInt32, a.toNat < nb ∧ EndsAt p B a.toNat q ∧ ((a = wordOf B b 20 ∧ degree B b ≠ 0) ∨ (a = wordOf B b 24 ∧ degree B b = 2))
  /-- The predecessors that a degree names are blocks, whether or not an edge comes from them. -/
  from_  : ∀ b < nb, degree B b ≠ 3 → (degree B b ≠ 0 → (wordOf B b 20).toNat < nb) ∧ (degree B b = 2 → (wordOf B b 24).toNat < nb)

/-- A table of blocks after `forward`, whose predecessors no longer count. -/
structure Outline (p : PackedIrProg) (B : ByteArray) (nb : Nat) : Prop where
  pos    : 0 < nb
  size   : 32 * nb ≤ B.size
  zero   : first B 0 = 0
  lt     : ∀ b < nb, first B b < stop B b
  next   : ∀ b, b + 1 < nb → stop B b = first B (b + 1)
  last   : stop B (nb - 1) = p.numSlots
  whole  : ∀ b < nb, ∀ d v, p.getSlot (stop B b - 1) ≠ .lddw d v
  leaves : ∀ q, q + 1 < p.numSlots → (p.getSlot q).isBlockTerminator = true → IsStart B nb (q + 1)
  jumps  : ∀ q < p.numSlots, ∀ t < p.numSlots, (p.getSlot q).isBlockTerminator = true → HasFlowEdge p q t → IsStart B nb t
  callee : ∀ q < p.numSlots, ∀ c, p.getSlot q = .callImm c → c.toNat < p.numSlots → p.getSlot c.toNat ≠ .empty → IsStart B nb c.toNat
  tag    : ∀ b < nb, ∀ k : UInt32, 10 ≤ k → k ≤ 18 → (wordOf B b 28 >>> 16 = k ↔ tagOf (p.getSlotRaw (stop B b - 1)).1 = k)

/-- The list of blocks that begins with `h` holds block `b`. -/
inductive InList (H : ByteArray) : UInt32 → Nat → Prop
  | here {h : UInt32} {b : Nat} (e : h.toNat = b + 1) : InList H h b
  | next {h : UInt32} {b : Nat} (e : h ≠ 0) (t : InList H (r32 H (((h - 1) <<< 3) + 4)) b) : InList H h b

/-- Whoever branches to a block or calls it is in the block's list. -/
def Links (p : PackedIrProg) (B H : ByteArray) (nb : Nat) : Prop :=
  ∀ b < nb, ∀ t < nb, ((p.getSlot (stop B b - 1)).isBlockTerminator = true ∧ HasFlowEdge p (stop B b - 1) (first B t) ∧ first B t ≠ stop B b) ∨
    (∃ c, p.getSlot (stop B b - 1) = .callImm c ∧ c.toNat = first B t) → InList H (r32 H (t.toUInt32 <<< 3)) b

/-- Bits `m` of the last word of every block are clear. -/
def Clear (B : ByteArray) (nb : Nat) (m : UInt32) : Prop := ∀ b < nb, wordOf B b 28 &&& m = 0

/-- What the later walks leave of the table: only bits 3 to 15 of the last word and the words from 8 to 27 change. -/
structure SameTable (B' B : ByteArray) (nb : Nat) : Prop where
  size  : B'.size = B.size
  ends  : ∀ b < nb, wordOf B' b 0 = wordOf B b 0 ∧ wordOf B' b 4 = wordOf B b 4
  flags : ∀ b < nb, wordOf B' b 28 &&& 0xFFFF0007 = wordOf B b 28 &&& 0xFFFF0007

/-- **Part A.** The first walks. `s0`: what `starts` or `startsAny` or `FullFront.lift` marks; `lead`: the public entries. -/
structure Marked (p : PackedIrProg) (v : ByteArray) : Prop where
  size   : v.size = (setSize p.numSlots.toUInt32).toNat + 8 * ((v.size - (setSize p.numSlots.toUInt32).toNat) / 8) ∧ (setSize p.numSlots.toUInt32).toNat ≤ v.size
  leaves : ∀ q, q + 1 < p.numSlots → (p.getSlot q).isBlockTerminator = true ∨ Returns p q → bit v (q + 1).toUInt32 = true
  jumps  : ∀ q < p.numSlots, ∀ t < p.numSlots, (p.getSlot q).isBlockTerminator = true → HasFlowEdge p q t → bit v t.toUInt32 = true
  callee : ∀ q < p.numSlots, ∀ c, p.getSlot q = .callImm c → c.toNat < p.numSlots → p.getSlot c.toNat ≠ .empty → bit v c = true

/-! ## Forward -/

/-- The parameters of `forward` are those of the program. -/
structure CtxOf (p : PackedIrProg) (nb : Nat) (C : Ctx) : Prop where
  nb     : C.nb.toNat = nb
  least  : C.least = (FusedPipeline.frameMin p.version p.cfg).toInt32.toUInt32
  manual : C.manual = p.version.manualStackFrameBump
  r10Win : C.r10Win = !p.cfg.enableStackFrameGaps
  swap   : C.swap = p.version.swapSubImm
  callx  : HasCallx p → C.callx = true

/-- **Part B.** What `forward` makes of `p`. -/
structure Forwarded (p : PackedIrProg) (s : ByteArray) : Prop where
  size   : s.size = p.slots.size
  slots  : ∀ q < p.numSlots, ∃ mid, FusedFrameWinSlotRel ((withSlots p s).getSlot q) mid ∧ ForwardSlotRel mid (p.getSlot q)
  plain  : ∀ q < p.numSlots, PlainAt (withSlots p s) q
  frames : ∀ q < p.numSlots, FrameOpOk p.version p.cfg ((withSlots p s).getSlot q)
  sound  : ∀ (sys : SyscallHandler), SyscallPcWf sys → ∀ (fuel : Nat) (vm : VmState), EntryState p vm →
    OutcomeObsEq (packedSemantics.runFuel (withSlots p s) sys fuel vm) (packedSemantics.runFuel p sys fuel vm)

/-! ## Liveness, dead definitions, chains -/

def exitMask (p : PackedIrProg) : UInt16 := if (scanProgFlags p).hasIntCalls then 0x003F else exitUseMask

/-- **Part C.** The final table: a dead definition passes on what is live behind it, every other operation what it needs. -/
structure LiveOk (p : PackedIrProg) (L : ByteArray) : Prop where
  size : 2 * p.numSlots ≤ L.size
  mask : ∀ q < p.numSlots, liveAt L q.toUInt32 = (getSlotLive L p.numSlots q).toUInt32
  over : ∀ q, p.numSlots ≤ q → q < 2 ^ 31 → liveAt L q.toUInt32 = 0
  sol  : ∀ q < p.numSlots, if DeadStoreAndCopyDce.deadAt p L q then maskSub (getSlotLive L p.numSlots (q + 1)) (getSlotLive L p.numSlots q)
    else maskSub (slotLiveReq p (exitMask p) L q) (getSlotLive L p.numSlots q)

/-- What `chains` makes of `p`. -/
structure Chained (p : PackedIrProg) (s : ByteArray) : Prop where
  rel   : WinReindexRel (withSlots p s) p
  plain : ∀ q < p.numSlots, PlainAt (withSlots p s) q

/-- What `bury` makes of `p`: some dead definitions a `nop`, nothing else. -/
structure Buried (p : PackedIrProg) (L s : ByteArray) : Prop where
  size  : s.size = p.slots.size
  slots : ∀ q < p.numSlots, (withSlots p s).getSlot q = p.getSlot q ∨ (DeadStoreAndCopyDce.deadAt p L q = true ∧ (withSlots p s).getSlot q = .nop 1)
  plain : ∀ q < p.numSlots, PlainAt (withSlots p s) q
  /-- The table is one for the new program without exceptions. -/
  live  : ∀ q < p.numSlots, maskSub (slotLiveReq (withSlots p s) (exitMask (withSlots p s)) L q) (getSlotLive L p.numSlots q)
  sound : ∀ (sys : SyscallHandler), SyscallPcWf sys → ∀ (fuel : Nat) (vm : VmState), EntryState p vm →
    OutcomeObsEq (packedSemantics.runFuel (withSlots p s) sys fuel vm) (packedSemantics.runFuel p sys fuel vm)

/-! ## Macros -/

/-- **Part D.** `D` counts the ways into a slot: 0 where one operation leads in, 3 where at most two do, and neither a call nor the entry; bit 2 is set for a public entry. -/
structure WaysIn (p : PackedIrProg) (D : ByteArray) : Prop where
  size : p.numSlots + 16 ≤ D.size
  over : ∀ q, p.numSlots ≤ q → D.get! q = 0
  lead : ∀ q < p.numSlots, 0 < q → p.isLeader q = true → D.get! q &&& 4 ≠ 0
  one  : ∀ q < p.numSlots, 0 < q → D.get! q &&& 3 = 0 → Free p q ∧ ∀ a < p.numSlots, ∀ b < p.numSlots, HasFlowEdge p a q → HasFlowEdge p b q → a = b
  two  : ∀ q < p.numSlots, 0 < q → D.get! q &&& 3 = 3 → Free p q ∧
    ∀ a < p.numSlots, ∀ b < p.numSlots, ∀ c < p.numSlots, HasFlowEdge p a q → HasFlowEdge p b q → HasFlowEdge p c q → a = b ∨ a = c ∨ b = c

/-- One of today's rules applied to `p` at `pc`. -/
inductive Matched (p : PackedIrProg) (fl : ProgFlags) (m : UInt16) (live : ByteArray) (flow : ExactFlow) (pc : Nat) : CertifiedSpanRule p fl m live pc → Prop
  | of (win : WinExpect × WinExpect) (hw : win = winSpecAt p pc) (r : CertifiedSpanRule p fl m live pc)
      (h : matchRot64Imm p fl m live pc = some r ∨ matchRot32Imm p fl m live pc = some r ∨ matchZextShift64 p fl m live pc = some r ∨ matchSextShift64 p fl m live pc = some r ∨
        matchUbfx64 p fl m live pc = some r ∨ matchShiftAdd64 p fl m live pc = some r ∨ matchLeaImm64 p fl m live pc = some r ∨ matchConstUdiv64 p fl m live pc = some r ∨
        matchConstUdiv32 p fl m live pc = some r ∨ matchU128Add p fl m live flow pc = some r ∨ matchU128Sub p fl m live flow pc = some r ∨ matchSatSub64 p fl m live flow pc = some r ∨
        matchUMin64 p fl m live flow pc = some r ∨ matchUMax64 p fl m live flow pc = some r ∨ matchBoolCset64 p fl m live flow pc = some r ∨ matchCsel64 p fl m live flow pc = some r ∨
        matchWinLoadPair64 p fl m live pc win hw = some r ∨ matchWinStorePair64 p fl m live pc win hw = some r ∨ matchPubkeyEqBranch p fl m live pc win hw = some r ∨
        matchFusedCmpBranch p fl m live pc = some r) : Matched p fl m live flow pc r

/-- What `macros` makes of `p` (its own leaders are those of `p`). -/
structure Fused (p : PackedIrProg) (L s lead : ByteArray) : Prop where
  header : SameHeader { p with slots := s, leaders := ⟨p.numSlots, lead⟩ } p
  size   : s.size = p.slots.size
  wf     : PackedIrWf p → PackedIrWf { p with slots := s, leaders := ⟨p.numSlots, lead⟩ }
  shape  : Fresh p → ∀ q < p.numSlots, Shaped { p with slots := s, leaders := ⟨p.numSlots, lead⟩ } q
  opWf   : OperandWf p → OperandWf { p with slots := s, leaders := ⟨p.numSlots, lead⟩ }
  frames : ∀ q < p.numSlots, FrameOpOk p.version p.cfg (p.getSlot q) → FrameOpOk p.version p.cfg (({ p with slots := s, leaders := ⟨p.numSlots, lead⟩ } : PackedIrProg).getSlot q)
  calls  : KeepsCalls { p with slots := s, leaders := ⟨p.numSlots, lead⟩ } p
  empty  : ∀ q, (({ p with slots := s, leaders := ⟨p.numSlots, lead⟩ } : PackedIrProg).getSlot q == .empty) = (p.getSlot q == .empty)
  heads  : Backend.Reach.HeadsWf p → Backend.Reach.HeadsWf { p with slots := s, leaders := ⟨p.numSlots, lead⟩ }
  sound  : ∀ (sys : SyscallHandler), SyscallPcWf sys → ∀ (fuel : Nat) (vm : VmState), EntryState p vm →
    OutcomeObsEq (packedSemantics.runFuel { p with slots := s, leaders := ⟨p.numSlots, lead⟩ } sys fuel vm) (packedSemantics.runFuel p sys fuel vm)

end Trjitt.Ir.FlatOptimizer
