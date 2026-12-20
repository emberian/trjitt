import Trjitt.Decompile.Token2022Routes
import Trjitt.Decompile.Token2022Model

namespace Trjitt.Decompile.Token2022FullSpec
open Sbpf Layout Sym Token Token2022 Token2022Static

set_option maxRecDepth 48000
set_option maxHeartbeats 3000000

private def programByte (i : Nat) : UInt8 :=
  let w := match i / 8 with
    | 0 => token2022Program.w0
    | 1 => token2022Program.w1
    | 2 => token2022Program.w2
    | _ => token2022Program.w3
  (w >>> (8*(i%8)).toUInt64).toUInt8

private def headerByte (key : UInt8) (n i : Nat) : UInt8 :=
  if i == 0 then 255
  else if i == 2 then 1
  else if i == 8 then key
  else if 40 ≤ i && i < 72 then programByte (i-40)
  else if i == 80 then n.toUInt8
  else if i == 81 then (n/256).toUInt8
  else 0

private def tokenByte (r : Route) (source : Bool) (i : Nat) : UInt8 :=
  if i == 0 then 17
  else if i == 32 && source then 34
  else if i == 108 then if source && r == .frozen then 2 else 1
  else if i == 64 then if source then (if r == .insufficient then 100 else 0x40) else 5
  else if source && r != .insufficient && i == 65 then 0x42
  else if source && r != .insufficient && i == 66 then 0x0f
  else if i < 165 then 0
  else if i == 165 then 2
  else if r == .fee then
    if source then (if i == 166 then 2 else if i == 168 then 8 else 0)
    else if i == 166 || i == 174 then 7 else if i == 170 then 2 else if i == 172 then 8 else 0
  else if r == .hook then if i == 166 then 15 else if i == 168 then 1 else 0
  else if i == 166 then (if source then 11 else 8)
  else if i == 168 || i == 170 then 1 else 0

private def mintByte (r : Route) (i : Nat) : UInt8 :=
  if i == 44 then 6 else if i == 45 || i == 165 then 1
  else if r == .hook then
    if i == 166 then 14 else if i == 168 then 64 else if i == 202 then 171 else 0
  else if r == .fee then
    if i == 166 then 1 else if i == 168 then 108
    else if i == 250 || i == 268 then 0x28
    else if i == 251 || i == 269 then 0x23
    else if i == 258 || i == 276 then 100 else 0
  else 0

def sampleByte (r : Route) (i : Nat) : UInt8 :=
  let a := shape r
  let f := offsets r
  if i < first then if i == 0 then 4 else 0
  else if i < data first then headerByte 85 a.sl (i-first)
  else if i < data first + a.sl then tokenByte r true (i-data first)
  else if i < f.mint then 0
  else if i < data f.mint then headerByte (if r == .wrongMint then 18 else 17) a.ml (i-f.mint)
  else if i < data f.mint + a.ml then mintByte r (i-data f.mint)
  else if i < f.dest then 0
  else if i < f.auth then
    if r == .self then 0
    else if i < data f.dest then headerByte 102 a.dl (i-f.dest)
    else if i < data f.dest + a.dl then tokenByte r false (i-data f.dest) else 0
  else if i == f.auth then 255
  else if i == f.auth+1 then 1
  else if i == f.auth+8 then 34
  else if i == f.ix-8 then 10
  else if i == f.ix then 12
  else if i == f.ix+1 then 101
  else if i == f.ix+9 then (if r == .decimals then 5 else 6)
  else if i ≥ f.ix+10 then programByte (i-(f.ix+10))
  else 0


def materialize (n : Nat) (f : Nat → UInt8) : ByteArray :=
  ⟨(List.range n).toArray.map f⟩

theorem materialize_size (n : Nat) (f : Nat → UInt8) : (materialize n f).size = n := by
  change (materialize n f).data.size = _
  simp [materialize]

theorem materialize_get (n : Nat) (f : Nat → UInt8) (i : Nat) (h : i < n) :
    (materialize n f).get! i = f i := by
  change (materialize n f).data[i]! = _
  rw [getElem!_pos _ _ (by simpa [materialize] using h)]
  simp [materialize]

theorem materialize_input (n : Nat) (f : Nat → UInt8) :
    input (materialize n f) = ⟨n,fun i => if i < n then f i else 0⟩ := by
  unfold input
  rw [materialize_size]
  congr 1
  funext i
  split
  · exact materialize_get n f i (by assumption)
  · rfl

#trjitt_verify_axioms materialize_size
#trjitt_verify_axioms materialize_get
#trjitt_verify_axioms materialize_input

def fixture (r : Route) := materialize ((offsets r).ix+42) (sampleByte r)

theorem witness_size (r : Route) : (fixture r).size = (offsets r).ix+42 :=
  materialize_size _ (sampleByte r)

theorem witness_read (r : Route) (i : Nat) (h : i < (offsets r).ix+42) :
    (fixture r).get! i = sampleByte r i :=
  materialize_get _ (sampleByte r) i h

def sparse (r : Route) : Input :=
  ⟨(offsets r).ix+42, fun i => if i < (offsets r).ix+42 then sampleByte r i else 0⟩

theorem input_witness (r : Route) : input (fixture r) = sparse r :=
  materialize_input ((offsets r).ix+42) (sampleByte r)

def model (r : Route) : SpecOutcome :=
  match r with
  | .insufficient => .reject .insufficient
  | .frozen => .reject .frozen
  | .wrongMint => .reject .wrongMint
  | .decimals => .reject .decimals
  | .guard => .reject .guard
  | .memo => .reject .memo
  | .self => .self
  | .fee => .paid 2 (some (data (offsets .fee).dest + 174))
  | .hook => .hook ⟨171,0,0,0⟩ 0 none

/-- Evaluate the finite set of symbolic reads against a sparse serializer. -/
def observe (b : Input) : E → UInt64
  | .k v => v
  | .var _ => 0
  | .byte j => (b.get j).toUInt64
  | .bsel i v => (observe b v >>> (8*i).toUInt64) &&& 255
  | .cat w a c d e f g h i =>
    readInput (window (observe b a).toUInt8 (observe b c).toUInt8 (observe b d).toUInt8
      (observe b e).toUInt8 (observe b f).toUInt8 (observe b g).toUInt8 (observe b h).toUInt8
      (observe b i).toUInt8) w 0
  | .alu w imm op a c => (evalAlu .v0 w imm op (observe b a) (observe b c)).getD 0
  | .endian kind a => evalEndian kind (observe b a)
  | .rd w i => readInput (window (b.get i) (b.get (i+1)) (b.get (i+2)) (b.get (i+3))
      (b.get (i+4)) (b.get (i+5)) (b.get (i+6)) (b.get (i+7))) w 0

theorem read_input (b : ByteArray) (i : Nat) : (input b).get i = b.get! i := by
  dsimp [input]
  split
  · rfl
  · rename_i hn
    change 0 = b.data[i]!
    rw [getElem!_neg b.data i hn]; rfl

theorem observe_eq (b : ByteArray) (e : E) :
    observe (input b) e = e.eval (envOf b) := by
  induction e with
  | rd w i =>
    simp only [observe, E.eval, read_input]
    cases w <;> rfl
  | var i => simp [observe,E.eval,envOf,List.getD]
  | _ => simp only [observe,E.eval,read_input,envOf, *] <;> rfl

def matchesTest (b : Input) : Cond → Bool
  | .jcc w c a d t => evalJcc w c (observe b a) (observe b d) == t
  | .call _ => false

#trjitt_verify_axioms read_input
#trjitt_verify_axioms observe_eq

#trjitt_verify_axioms witness_size
#trjitt_verify_axioms witness_read
#trjitt_verify_axioms input_witness

end Trjitt.Decompile.Token2022FullSpec
