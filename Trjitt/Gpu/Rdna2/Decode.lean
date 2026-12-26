import Std

/-!
Integer Wave64 subset of AMD GPUOpen's amdgpu_isa_rdna2.xml (schema 1.1.1).
Indices 0..127 and 256..511 are scalar and vector operand codes respectively.
Branches count *dwords*, including extension words. Only forward, properly
nested skips are admitted by the structured decoder.
-/
namespace Trjitt.Gpu.Rdna2

inductive Cond where
  | always | execz | execnz | scc0 | scc1 | vccz | vccnz
  deriving Repr, DecidableEq

inductive Logic where
  | band | bor | xor | andn2
  deriving Repr, DecidableEq

inductive Cmp where
  | lt | eq | le | gt | ne | ge
  deriving Repr, DecidableEq

inductive Vec where
  | mov | select | shl | shr | ashr | shl64 | shr64 | ashr64 | mulLo | mulHi
  | logic (op : Logic)
  | add | sub | subrev
  | carry (sub rev ci : Bool)
  | cmp (pred : Cmp) (wide setExec : Bool) (isSigned : Bool := false)
  deriving Repr, DecidableEq

inductive Inst where
  | nop | wait (imm : Nat) | waitStore
  | movk (dst imm : Nat)
  | vmovimm (dst : Nat) (imm : UInt32)
  | smov (dst src : Nat) (wide : Bool)
  | save (dst src : Nat)
  | slogic (op : Logic) (dst a b : Nat) (wide : Bool)
  | scmp (op : Cmp) (a b : Nat)
  | smem (dst base n offset : Nat)
  | vec (op : Vec) (dst a b maskOut maskIn : Nat)
  | buffer (store : Bool) (n data addr base soff offset : Nat)
  | global (store : Bool) (n data addr base : Nat) (offset : Int)
  deriving Repr, DecidableEq

inductive Packet where
  | inst (i : Inst)
  | branch (test : Cond) (displacement : Int)
  | stop
  deriving Repr, DecidableEq

inductive Code where
  | stop
  | next (i : Inst) (rest : Code)
  | skip (test : Cond) (region rest : Code)
  deriving Repr, DecidableEq

def bits (x start width : Nat) := (x >>> start) % (2 ^ width)

def signed (x width : Nat) : Int :=
  if x < 2 ^ (width - 1) then x else (x : Int) - 2 ^ width

def cmpOf : Nat → Option Cmp
  | 1 => some .lt | 2 => some .eq | 3 => some .le
  | 4 => some .gt | 5 => some .ne | 6 => some .ge | _ => none

def vecOf (op : Nat) : Option Vec :=
  match op with
  | 385 => some .mov | 257 => some .select
  | 278 => some .shr | 280 => some .ashr | 282 => some .shl
  | 767 => some .shl64 | 768 => some .shr64 | 769 => some .ashr64
  | 283 => some (.logic .band) | 284 => some (.logic .bor) | 285 => some (.logic .xor)
  | 293 => some .add | 294 => some .sub | 295 => some .subrev
  | 296 => some (.carry false false true)
  | 297 => some (.carry true false true)
  | 298 => some (.carry true true true)
  | 783 => some (.carry false false false)
  | 784 => some (.carry true false false)
  | 793 => some (.carry true true false)
  | 361 => some .mulLo | 362 => some .mulHi
  | _ => if 128 ≤ op && op < 256 then
           (cmpOf (op % 16)).map fun c => .cmp c (bits op 5 1 == 1) (bits op 4 1 == 1) (op < 192)
         else none

def Vec.wideA : Vec → Bool | .cmp _ w _ _ => w | _ => false
def Vec.wideB : Vec → Bool | .shl64 | .shr64 | .ashr64 => true | op => op.wideA
def Vec.wideD : Vec → Bool | .shl64 | .shr64 | .ashr64 => true | _ => false
def Vec.readMask : Vec → Bool | .select | .carry _ _ true => true | _ => false
def Vec.writeMask : Vec → Bool | .cmp .. | .carry .. => true | _ => false
def Vec.isCmp : Vec → Bool | .cmp .. => true | _ => false

def pair (s : Nat) : Bool := s % 2 == 0 && (s ≤ 106 || s == 126)
def source (s : Nat) (wide : Bool) : Bool :=
  if s ≥ 256 then s + wide.toNat < 512
  else if s ≥ 128 then s ≤ 208
  else if wide then pair s else s ≤ 107 || s == 126 || s == 127

def vector (op d a b md mi : Nat) : Option Packet := do
  let v ← vecOf op
  guard (source a v.wideA && (v == .mov || source b v.wideB))
  guard (d + v.wideD.toNat < 256)
  guard (!v.writeMask || pair md)
  if let .cmp _ _ x _ := v then guard ((md == 126) == x)
  guard (!v.readMask || pair mi)
  return .inst (.vec v d a b md mi)

def scalar (w : Nat) : Option Packet := do
  let d := bits w 16 7
  let a := bits w 0 8
  let b := bits w 8 8
  let imm := bits w 0 16
  let op := bits w 23 7
  if op == 127 then
    match d with
    | 0 => return .inst .nop
    | 1 => guard (imm == 0); return .stop
    | 12 => guard (bits imm 7 1 == 0); return .inst (.wait imm)
    | _ =>
      let c ← match d with
        | 2 => some Cond.always | 4 => some .scc0 | 5 => some .scc1
        | 6 => some .vccz | 7 => some .vccnz | 8 => some .execz | 9 => some .execnz
        | _ => none
      return .branch c (signed imm 16)
  if op == 126 then
    guard (source a false && source b false)
    let c ← match d with
      | 0 | 6 => some Cmp.eq | 1 | 7 => some .ne
      | 8 => some .gt | 9 => some .ge | 10 => some .lt | 11 => some .le
      | _ => none
    return .inst (.scmp c a b)
  if op == 125 then
    guard (source a (b != 3) && (if b == 3 then d ≤ 105 else pair d))
    match b with
    | 3 | 4 => return .inst (.smov d a (b == 4))
    | 36 => guard (d < 126); return .inst (.save d a)
    | _ => none
  if op == 96 && d ≤ 105 then return .inst (.movk d imm)
  if op == 119 && d == 125 && imm == 0 then return .inst .waitStore
  let wide := op % 2 == 1
  guard (source a wide && source b wide && (if wide then pair d else d ≤ 105))
  let l ← match op with
    | 14 | 15 => some Logic.band | 16 | 17 => some .bor
    | 18 | 19 => some .xor | 20 | 21 => some .andn2
    | _ => none
  return .inst (.slogic l d a b wide)

def extended (w h : Nat) : Option Packet := do
  let family := w >>> 26
  let op := bits w 18 8
  if family == 61 then -- SMEM, immediate addressing only
    guard (op ≤ 4 && bits w 13 5 == 0 && h >>> 21 == 2000 && h < 0xfa100000)
    let n := 2 ^ op
    let d := bits w 6 7
    let base := 2 * bits w 0 6
    guard (base ≤ 104 && d + n ≤ 106 && d % min n 4 == 0)
    return .inst (.smem d base n (bits h 0 21))
  if family == 53 then -- VOP3A or VOP3B
    let opcode := bits w 16 10
    let v ← vecOf opcode
    let d := bits w 0 8
    let a := bits h 0 9
    let b := bits h 9 9
    let mi := bits h 18 9
    let md := bits w 8 7
    guard (bits w 15 1 == 0 && h >>> 27 == 0 && (v.readMask || mi == 0))
    unless v.isCmp || !v.writeMask do
      guard (md != 126)
    if v.isCmp || !v.writeMask then guard (md == 0)
    if v == .mov then guard (b == 0)
    return ← vector opcode d a b (if v.isCmp then d else md) mi
  guard ((12 ≤ op && op ≤ 15) || (28 ≤ op && op ≤ 31))
  let n := match op % 4 with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 3
  let store := op ≥ 28
  let addr := bits h 0 8
  let data := bits h 8 8
  let off := bits w 0 12
  if family == 56 then -- raw MUBUF, OFFEN
    let base := 4 * bits h 16 5
    let soff := h >>> 24
    guard (bits w 12 6 == 1 && bits h 21 3 == 0 && base ≤ 100 &&
           source soff false && data + n ≤ 256)
    return .inst (.buffer store n data addr base soff off)
  if family == 55 then -- FLAT_GLBL
    let base := bits h 16 7
    let d := h >>> 24
    guard (bits w 12 6 == 8 && bits h 23 1 == 0 &&
           ((base == 125 && addr < 255) || (base ≤ 104 && base % 2 == 0)))
    guard (if store then d == 0 && data + n ≤ 256 else data == 0 && d + n ≤ 256)
    return .inst (.global store n (if store then data else d) addr base (signed off 12))
  none

/-- No implicit literal, DPP, SDWA, cache or arithmetic modifiers. -/
def decodeInst (word : UInt32) (ext : Option UInt32) : Option (Packet × Nat) := do
  let w := word.toNat
  let a := bits w 0 9
  let b := 256 + bits w 9 8
  let d := bits w 17 8
  let op := w >>> 25
  if op < 64 then
    if op == 63 && bits w 9 8 == 1 && a == 255 then
      let h ← ext
      return (.inst (.vmovimm d h), 2)
    let p ← if op == 63 then do
        guard (bits w 9 8 == 1)
        vector 385 d a 0 0 0
      else if op == 62 then vector d 0 a b (if bits d 4 1 == 1 then 126 else 106) 0
      else vector (op + 256) d a b 106 106
    return (p, 1)
  if op < 96 then return (← scalar w, 1)
  let h ← ext
  return (← extended w h.toNat, 2)

/-- A skip must land at the start of an instruction in the same region.
The unique END is consumed only by the outer parser. -/
def parse : Nat → Bool → List UInt32 → Option Code
  | 0, _, _ => none
  | _ + 1, last, [] => if last then none else some .stop
  | fuel + 1, last, w :: ws => do
    let (pkt, k) ← decodeInst w ws.head?
    let tail := ws.drop (k - 1)
    match pkt with
    | .stop => guard (last && tail.isEmpty); return .stop
    | .inst i => return .next i (← parse fuel last tail)
    | .branch c d =>
      guard (d ≥ 0 && d.toNat ≤ tail.length)
      return .skip c (← parse fuel false (tail.take d.toNat)) (← parse fuel last (tail.drop d.toNat))

/-- Stop at the branch target. Looking at the rest of the containing
    region here would make a sequence of short skips quadratic. -/
private def splitRegion : Nat → List UInt32 → List UInt32 → Option (List UInt32 × List UInt32)
  | 0, ws, acc => some (acc.reverse, ws)
  | _ + 1, [], _ => none
  | n + 1, w :: ws, acc => splitRegion n ws (w :: acc)

private theorem splitRegion_spec (n : Nat) (ws acc : List UInt32) :
    splitRegion n ws acc =
      if n ≤ ws.length then some (acc.reverse ++ ws.take n, ws.drop n) else none := by
  induction n generalizing ws acc with
  | zero => simp [splitRegion]
  | succ n ih =>
    cases ws with
    | nil => simp [splitRegion]
    | cons w ws => simp [splitRegion, ih, List.reverse_cons, List.append_assoc]

private def parseFast : Nat → Bool → List UInt32 → Option Code
  | 0, _, _ => none
  | _ + 1, last, [] => if last then none else some .stop
  | fuel + 1, last, w :: ws => do
    let (pkt, k) ← decodeInst w ws.head?
    let tail := ws.drop (k - 1)
    match pkt with
    | .stop => guard (last && tail.isEmpty); return .stop
    | .inst i => return .next i (← parseFast fuel last tail)
    | .branch c d =>
      guard (d ≥ 0)
      let (region, rest) ← splitRegion d.toNat tail []
      return .skip c (← parseFast fuel false region) (← parseFast fuel last rest)

@[csimp] theorem parse_eq_parseFast : parse = parseFast := by
  funext fuel last words
  induction fuel generalizing last words with
  | zero => rfl
  | succ fuel ih =>
    cases words with
    | nil => rfl
    | cons w ws =>
      unfold parse parseFast
      cases decodeInst w ws.head? with
      | none => rfl
      | some pair =>
        obtain ⟨pkt, k⟩ := pair
        cases pkt with
        | stop => rfl
        | inst => simp only [bind, Option.bind, pure, ih]
        | branch c d =>
          by_cases hd : d ≥ 0 <;>
            by_cases hn : d.toNat ≤ (ws.drop (k - 1)).length <;>
              simp only [bind, Option.bind, guard, Alternative.failure, pure,
                splitRegion_spec, ih, Bool.and_eq_true, decide_eq_true_eq, hd, hn,
                and_self, and_false, false_and, ↓reduceIte, List.reverse_nil, List.nil_append]

def decode (words : List UInt32) := parse (words.length + 1) true words

end Trjitt.Gpu.Rdna2
