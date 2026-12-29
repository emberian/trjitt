import Trjitt.Ir.QuickFrontGroup
import Trjitt.Ir.QuickFrontAcc

/-! # What holds at each instruction of `lower` -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold FusedPipeline QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.FusedPipeline.Walk Trjitt.Ir.FusedPipeline.Walk.n Trjitt.Ir.FusedPipeline.Walk.r10Win Trjitt.Ir.FusedPipeline.Walk.src Trjitt.Ir.FusedPipeline.Walk.count
  from Trjitt.Ir.FrameWindowScan

/-- The parts of a program that do not change while it is lowered. -/
structure Ctx where
  ver   : Version
  cfg   : AgaveConfig
  T     : ByteArray
  n     : Nat
  entry : Nat
  lead  : ByteArray
  barr  : ByteArray
  slots : ByteArray
  hcr   : Bool

namespace Ctx
variable (C : Ctx)

abbrev Ok := Src C.ver C.cfg C.T C.n C.entry C.lead C.barr C.slots
abbrev prog : PackedIrProg := srcProg C.ver C.cfg C.T C.n C.entry C.lead C.slots
abbrev L : BitSet := ⟨C.n, C.lead⟩
abbrev B : BitSet := ⟨C.n, C.barr⟩
/-- Main's matcher on the lifted program. -/
def M (q : Nat) : Option (IrOpView × Nat) := matchQuickMacro C.prog C.B q
def env (q : Nat) : AliasEnv := (envAt C.prog C.B C.hcr q).1
def cur (q : Nat) : AliasEnv := curAt C.prog C.B C.hcr q
def step (q : Nat) : Option IrOpView × UInt8 × AliasEnv := stepAt C.ver C.cfg C.T C.n C.entry C.lead C.barr C.slots C.hcr q
/-- The words of slot `q` behind main's fold. -/
def S (q : Nat) : UInt64 × UInt64 := folded C.ver C.cfg C.T C.n C.entry C.lead C.barr C.slots C.hcr q
/-- Its first word once accesses to the frame are lowered. -/
def F (q : Nat) : UInt64 := fr C.ver C.cfg (C.S q).1
def win10 : Bool := !C.cfg.enableStackFrameGaps
def tab : ByteArray := table C.ver
/-- The slot as it waits for the windows of its group. -/
def wait (q : Nat) : UInt64 × UInt64 := withMac C.M (C.F q, (C.S q).2) q
end Ctx

/-- **The invariant of `lower` at the instruction `pc`.** `W`, `R`: main's lowering of the folded program and where it ends. `b`: the group that main is in, which began at slot `b`
over the slab `s`. In front of `b` the slots are main's with macros written over them; from `b` to `pc` they are folded, frame accesses lowered and macros written, but no window
is given yet; from `pc` on they are zero. -/
structure Inv (C : Ctx) {p1 : PackedIrProg} {mprot : BitSet} (W : Walk p1 mprot) (R : Lowered p1 mprot) (pc : UInt32) (m lw : UInt64) (g : UInt32) (t out : ByteArray)
    (b : UInt32) (s : Lowered p1 mprot) : Prop where
  le    : pc.toNat ≤ C.n
  op    : pc.toNat < C.n → opcT C.T pc.toNat ≠ 0
  -- the copies of `r10`
  rel   : RelA m t (C.env pc.toNat)
  low   : m.toUInt16.toNat < 1024
  tsize : 2144 ≤ t.size
  -- the leaders of the word in which `pc` lies
  word  : pc.toNat % 64 ≠ 0 → ∀ q < C.n, q / 64 = pc.toNat / 64 → bit lw q.toUInt32.toUInt64 = C.L.test q
  -- how far the last macro reaches
  mac   : max pc.toNat (m ▷ 32).toNat = max pc.toNat (reach C.M pc.toNat)
  -- the slots
  size  : out.size = 16 * C.n
  zero  : ∀ q, pc.toNat ≤ q → q < C.n → (loW out q, hiW out q) = (0, 0)
  open' : ∀ q, b.toNat ≤ q → q < pc.toNat → (loW out q, hiW out q) = C.wait q
  done  : ∀ q, q < b.toNat → (loW out q, hiW out q) = withMac C.M (loW s.1 q, hiW s.1 q) q
  -- main's group
  at'   : At W R b s
  ble   : b.toNat ≤ pc.toNat
  sfold : ∀ q, b.toNat ≤ q → q < C.n → (loW s.1 q, hiW s.1 q) = C.S q
  sdone : ∀ q, q < b.toNat → IrOpView.byte0 (loW s.1 q) = 7 → ¬ IrOpView.byte3 (loW s.1 q) < 10
  cont  : ∀ c : UInt32, b.toNat < c.toNat → c.toNat < pc.toNat → C.L.test c.toNat = true → quickLoadContinuation C.L s.1 c = true
  -- the first access of the group that may use a window
  none  : ∀ q, b.toNat ≤ q → q < pc.toNat → (g.toNat = C.n ∨ q < g.toNat) → isCand C.win10 (C.F q) = false
  first : g.toNat = C.n ∨ (b.toNat ≤ g.toNat ∧ g.toNat < pc.toNat)

end Trjitt.Ir.QuickFront.Fuse
