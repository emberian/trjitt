import Trjitt.Gpu.Rdna2.Decode

/-! The may-pending set is unioned at every forward join. Only a zero
wait retires an entire class. VSCNT is separate on GFX10. We also refuse
WAW and unordered store/load or store/store dependencies. -/
namespace Trjitt.Gpu.Rdna2

structure Pending where
  regs : List Nat := []
  stores : Bool := false
  deriving Repr

def Pending.join (a b : Pending) : Pending :=
  ⟨(a.regs ++ b.regs).eraseDups, a.stores || b.stores⟩

def Pending.drain (p : Pending) (imm : Nat) : Pending :=
  let vm := bits imm 0 4 + 16 * bits imm 14 2
  let lg := bits imm 8 6
  { p with regs := p.regs.filter fun r => if r ≥ 256 then vm != 0 else lg != 0 }

def span (base count : Nat) := (List.range count).map (base + ·)

def Inst.touches : Inst → List Nat
  | .nop | .wait _ | .waitStore => []
  | .movk d _ => [d]
  | .vmovimm d _ => [256 + d]
  | .smov d a w => span d (1+w.toNat) ++ span a (1+w.toNat)
  | .save d a => span d 2 ++ span a 2
  | .slogic _ d a b w => [d,a,b].flatMap (span · (1+w.toNat))
  | .scmp _ a b => [a,b]
  | .smem d b n _ => span b 2 ++ span d n
  | .vec op d a b md mi =>
    span a (1+op.wideA.toNat) ++ (if op == .mov then [] else span b (1+op.wideB.toNat)) ++
    (if op.readMask then span mi 2 else []) ++ (if op.writeMask then span md 2 else []) ++
    (if op.isCmp then [] else span (256+d) (1+op.wideD.toNat))
  | .buffer _ n d a b s _ => span (256+d) n ++ [256+a,s] ++ span b 4
  | .global _ n d a b _ => span (256+d) n ++
    if b == 125 then span (256+a) 2 else (256+a) :: span b 2

def Pending.issue (p : Pending) (i : Inst) : Option Pending := do
  guard (!p.regs.any i.touches.contains)
  match i with
  | .wait imm => return p.drain imm
  | .waitStore => return { p with stores := false }
  | .smem d _ n _ => return { p with regs := span d n ++ p.regs }
  | .buffer st n d .. | .global st n d .. =>
    guard (!p.stores)
    if st then
      guard (!p.regs.any (· ≥ 256))
      return { p with stores := true }
    return { p with regs := span (256+d) n ++ p.regs }
  | _ => return p

def hazards : Code → Pending → Option Pending
  | .stop, p => some p
  | .next i rest, p => do hazards rest (← p.issue i)
  | .skip _ body rest, p => do hazards rest (p.join (← hazards body p))

def checkWaitcnt (c : Code) : Bool :=
  match hazards c {} with
  | some p => p.regs.isEmpty && !p.stores
  | none => false

end Trjitt.Gpu.Rdna2
