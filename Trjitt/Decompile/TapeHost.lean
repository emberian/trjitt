-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeStampSpec

/-!
# Kept paths for the host

`lowerTapes` is what `trjitt_lower_tapes` runs: tapes of one structure, as the host's words, become one program, with the tapes it was
made of beside it. What it gives has passed `codeOk`. `Lowered.words` is how the host reads it (`sim/pool_fission_proved.c`).
-/

namespace Trjitt.Decompile.FissionCert
deriving instance DecidableEq for FissionTape
end Trjitt.Decompile.FissionCert

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

/-- A tape as the certificate has it (`FissionCert.parse`): numbers of constants, operations, calls and programs with data, then these. -/
def rdTape : RM FissionTape := do
  let nc ← rdN
  let no ← rdN
  let ncall ← rdN
  let nro ← rdN
  let consts ← many nc rd
  let ops ← many no do
    let x ← rd
    let y ← rd
    match decodeOp x y with
    | some o => pure o
    | none => throw s!"operation {x % 256}"
  let calls ← many ncall do
    let kind ← rdN
    let seeds ← rdN
    let mask ← rdN
    let derive ← match kind with
      | 0 => pure none
      | 1 => pure (some (true, seeds))
      | 2 => pure (some (false, seeds))
      | _ => throw "derivation"
    let prog ← rdN
    let entry ← rdN
    let r10 ← rd
    let ownLo ← rd
    let regs ← many 5 rdN
    let ni ← rdN
    let nout ← rdN
    let ins ← many ni do return (← rd, ← rdW, ← rdN)
    let outs ← many nout do return (← rd, ← rdW)
    if derive.isSome then return { prog, entry, r10, ownLo, regs, ins, outs, derive }
    -- an output at an address up to 5 is what the callee leaves in that register; those come last
    return { prog, entry, r10, ownLo, regs, ins, outs := outs.filter (5 < ·.1), derive
             rets := ((outs.filter (·.1 ≤ 5)).map (·.1.toUInt8)).toList, unread := (List.range 5).filter mask.testBit }
  let ros ← many nro rdN
  return { consts, ops, calls, ros }

/-- Stamped entrypoint beside the full program: dominating version-pure guards `assumed` (covered by
    the per-account word masks `accts`) are elided from `text`/`code` and checked by `codeOkAssuming`. -/
structure StampedReady where
  text : ByteArray
  code : PathCode
  prog : VerifiedProgram
  assumed : List Fact
  accts : Array (Nat × UInt64)

/-- Paths and their code, with an optional proved version-stamped entrypoint. -/
structure Ready where
  plan : Plan
  text : ByteArray
  code : PathCode
  prog : VerifiedProgram
  stamped : Option StampedReady := none

/-- Build and verify the optional stamped entrypoint for `p` (full program `prog`/`L`; callees `known`). -/
def buildStampedReady (Ps : Array Prog) (known : Array Explored) (p : Plan) (prog : VerifiedProgram) (L : Lowered) : Option StampedReady :=
  let (assumed, accts, stampedTree) := extractPurePrefix p.dag p.paths p.tree
  if assumed.isEmpty || accts.isEmpty then none
  else
    match lowerWith Ps known { p with tree := stampedTree } with
    | .error _ => none
    | .ok Lst =>
      match verifyProgramWithConfig .v0 Lst.text 0 (.forVersion .v0) with
      | .error _ => none
      | .ok progSt =>
        if Lst.text.size / 8 < 2 ^ 23 ∧
            codeOkAssuming Ps progSt p.dag p.paths Lst.code assumed = true ∧
            fullDominates Ps prog p.dag L.code assumed = true ∧
            assumedCovered p.dag assumed accts.toList = true then
          some { text := Lst.text, code := Lst.code, prog := progSt, assumed, accts }
        else none

/-- **Tapes to checked code.** -/
def lowerTapes (Ps : Array Prog) (ts : Array FissionTape) : Except String Ready := do
  let p ← mergeTapes ts
  let known ← exploredOf Ps p.dag
  let L ← lowerWith Ps known p
  match verifyProgramWithConfig .v0 L.text 0 (.forVersion .v0) with
  | .error e => .error s!"verifier: {repr e}"
  | .ok prog =>
    if L.text.size / 8 < 2 ^ 23 ∧ codeOk Ps prog p.dag p.paths L.code = true ∧ p.paths.map (·.t) = ts then
      .ok { plan := p, text := L.text, code := L.code, prog, stamped := buildStampedReady Ps known p prog L }
    else .error "code that is not the paths"

/-- The slots of the accounts' memory that the code looks at itself, and the programs whose data it reads there. -/
def Acts.fars (D : Dag) : Acts → List Nat × List Nat
  | .stop _ => ([], [])
  | .seq (.far i) k =>
    let r := k.fars D
    let add (x : Nat) (l : List Nat) := if l.contains x then l else x :: l
    match D.nds[i]! with
    | .op (.load _ a) | .op (.loadx _ a _) => (add (a / 2 ^ 24) r.1, r.2)
    | .ro _ _ p => (r.1, add p r.2)
    | _ => r
  | .seq _ k => k.fars D
  | .fork _ _ a b =>
    let r := a.fars D
    let q := b.fars D
    (q.1.foldl (fun l x => if l.contains x then l else x :: l) r.1, q.2.foldl (fun l x => if l.contains x then l else x :: l) r.2)

def Src.pair : Src → List UInt64
  | .word j => [0, j.toUInt64]
  | .lit c => [1, c]

/-- Magic trailer tag (`"STMPPATH"`) introducing the optional dual-entry stamped section in `Ready.words`. -/
def stampedTrailerMagic : UInt64 := 0x53544D5050415448

/-- 1; the depth of the frame; how many inputs, slots, programs with data, paths; the program whose data lies at its own address, or
`2^64 - 1`; the size of the native code. The tapes of the paths that are in the code, by number: 1 or 0 each. The inputs, as (word, address). The slots. The programs with data, as (number, address of the data, size) and the
data. For every path the number of its results and its units, as 0 and a word or 1 and the value; and the results, as (width, address, the value, how it is moved: 2 0 or a value). The native code.
When `r.stamped` and `nativeStamped` are both present, appends a trailer beginning with `stampedTrailerMagic` containing the stamped
entrypoint's metadata (nest, inputs, slots, program-data indices, stamped accounts/word masks, leaves) and stamped native code. Bytes are filled up to words. -/
def Ready.words (r : Ready) (Ps : Array Prog) (native : ByteArray) (nativeStamped : Option ByteArray := none) : ByteArray :=
  let C := r.code
  let (slots, ros) := C.acts.fars r.plan.dag
  let progs := match C.data with | some p => if ros.contains p then ros else p :: ros | none => ros
  let put (b : ByteArray) (l : List UInt64) := l.foldl (fun b v => (List.range 8).foldl (fun b i => b.push (byteOf v i)) b) b
  let pad (b : ByteArray) : ByteArray := (List.range ((8 - b.size % 8) % 8)).foldl (fun b _ => b.push 0) b
  let on := r.plan.tree.leaves
  let extraCap := match nativeStamped with | some ns => ns.size + 4096 | none => 0
  let b := put (.emptyWithCapacity (native.size + extraCap + 65536)) [1, C.nest.toUInt64, C.inputs.size.toUInt64, slots.length.toUInt64, progs.length.toUInt64, C.leaves.size.toUInt64,
    match C.data with | some p => p.toUInt64 | none => 0xFFFFFFFFFFFFFFFF, native.size.toUInt64]
  let b := put b ((List.range C.leaves.size).map fun i => if on.contains i then 1 else 0)
  let b := C.inputs.foldl (fun b p => put b [p.1.toUInt64, p.2.toUInt64]) b
  let b := put b (slots.map (·.toUInt64))
  let b := progs.foldl (fun b p => match Ps[p]? with
    | some P => pad (put b [p.toUInt64, dataBase P, P.ro.size.toUInt64] ++ P.ro)
    | none => put b [p.toUInt64, 0, 0]) b
  let b := C.leaves.foldl (fun b L => L.puts.foldl (fun b p => put b ([p.w.bytes, p.a.toUInt64] ++ p.x.pair ++ match p.d with | some d => d.pair | none => [2, 0])) (put b ([L.puts.length.toUInt64] ++ L.units.pair))) b
  let b := pad (b ++ native)
  match r.stamped, nativeStamped with
  | some st, some nst =>
    let Cs := st.code
    let (stSlots, stRos) := Cs.acts.fars r.plan.dag
    let stProgs := match Cs.data with | some p => if stRos.contains p then stRos else p :: stRos | none => stRos
    let b := put b [stampedTrailerMagic, Cs.nest.toUInt64, Cs.inputs.size.toUInt64, stSlots.length.toUInt64, stProgs.length.toUInt64, st.accts.size.toUInt64,
      match Cs.data with | some p => p.toUInt64 | none => 0xFFFFFFFFFFFFFFFF, nst.size.toUInt64]
    let b := st.accts.foldl (fun b q => put b [q.1.toUInt64, q.2]) b
    let b := Cs.inputs.foldl (fun b p => put b [p.1.toUInt64, p.2.toUInt64]) b
    let b := put b (stSlots.map (·.toUInt64))
    let b := put b (stProgs.map (·.toUInt64))
    let b := Cs.leaves.foldl (fun b L => L.puts.foldl (fun b p => put b ([p.w.bytes, p.a.toUInt64] ++ p.x.pair ++ match p.d with | some d => d.pair | none => [2, 0])) (put b ([L.puts.length.toUInt64] ++ L.units.pair))) b
    pad (b ++ nst)
  | _, _ => b

/-- The words of `trjitt_lower_tapes`: how many tapes, then each. -/
def rdTapes (w : ByteArray) : Except String (Array FissionTape) := (·.1) <$> (do many (← rdN) rdTape : RM (Array FissionTape)).run { w }

/-- 0 and why there is no code, as text. -/
def refusal (e : String) : ByteArray := (List.range 8).foldl (fun b _ => b.push 0) .empty ++ e.toUTF8

/-- `native` compiles the program, given its text and what the verifier made of it. -/
def lowerTapesWords (native : VerifiedProgram → ByteArray → Except String ByteArray) (Ps : Array Prog) (w : ByteArray) : ByteArray :=
  match do
    let ts ← rdTapes w
    let r ← lowerTapes Ps ts
    let nFull ← native r.prog r.text
    let nSt := match r.stamped with
      | some st => match native st.prog st.text with | .ok b => some b | .error _ => none
      | none => none
    return r.words Ps nFull nSt with
  | .ok b => b
  | .error e => refusal e

end Trjitt.Decompile.TapeCode
