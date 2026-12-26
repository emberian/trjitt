import Trjitt.Backend.LoopWindowHoist
import Trjitt.Backend.TargetBytes
import Trjitt.Ir.LoopLicm
import Trjitt.Ir.OptPreset
import Trjitt.ElfReloc

/-! Static site census. Input is one ELF path per argument. See the lane report
    for the counter definitions and the separate LCNF harness. T lists the
    columns of P, the per-program totals. I and D describe image sizes and edits.
    R records each call-free, base-stable guard in any header slice. W records
    selected loops for inspection. All program locations are slot PCs. -/

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend LoopLicm LoopWindowHoist

namespace LoopSurvey

def readElf (a : String) : IO PackedIrProg := do
  let .ok l := Trjitt.ElfReloc.loadRelocatedElf (← IO.FS.readBinFile a)
    | throw (IO.userError s!"load {a}")
  let some ver := Version.ofFlags l.eFlags | throw (IO.userError s!"flags {a}")
  let .ok p := FastFrontend.verifyAndLiftPacked ver {textVaddr := l.textVaddr} l.text l.entryPc
    | throw (IO.userError s!"verify {a}")
  return p

def fields := ["slots","loops","latches","multiEntry","candidate","movImm","lddw","movReg","lea",
  "guarded","head","backTaken","stable","allStable","host","solo","soloRead","soloWrite","soloDual",
  "soloSelf","soloMulti","soloPre","soloAdj","soloEdge","soloXmm","soloAnyEntryReuse",
  "adj","edge","xmm","adjStable","edgeStable","xmmStable","adjHost","adjPre","adjPreStable",
  "allPre","preStable","preHost","actualReuseStable","actualReuseHost","guardedLatchFall",
  "probe","restore","allPreExact","preExactStable","otherGuard","fullCheckSolo","cleanDom",
  "barrier","indirect","hasCallReg","headerChecks","soloChecks","soloWarmChecks","headerRead","headerWrite",
  "maskStable","maskPre","maskReuse","anyStableGuard","anyStablePre","anyStableCheck",
  "anyStableCheckPre","stableNoOther","stableHead","takenMask","warmMask","warmExact",
  "hasLeadingWindow","onlyEntered","warmSome","leadMaskWarm","maskNoCalls","anyGuard","allChecks",
  "anyNoCallsPre","guardedNoCalls","allMaskPre","firstMaskPre","singleMask","multiEntryOnly",
  "upstream","upstreamChecks","upstreamLeading","upstreamSolo","warmHint","warmHintStable"]

def flag (a : Array Nat) (i : Nat) (b : Bool := true) (byN : Nat := 1) :=
  if b then a.modify i (· + byN) else a

def shape (b : MachBlock) (e : WindowEdges.Entry) : Array MachSlice :=
  if e.reuseNext then b.slices.modify 0 fun s => {s with kind := e.kind} else b.slices

def approved (p : PackedIrProg) (g : Graph) : List Nat :=
  if h : p.numSlots < 2^32 then
    let a := analyze p h
    (candidates p g).filter (eligible a)
  else []

def classify : IrOpView → Nat
  | .alu64Imm .mov .. => 5
  | .lddw .. => 6
  | .alu64Reg .mov .. => 7
  | .macroOp .leaImm64 .. => 8
  | _ => 0

def checkSites (name mode : String) (p : PackedIrProg) (g : Graph) : IO (Array Nat) := do
  let mut v := Array.replicate fields.length 0
  v := v.set! 0 p.numSlots
  v := v.set! 1 g.loops.size
  let cs := candidates p g
  v := v.set! 4 cs.length
  if !cs.isEmpty then
    let hits := approved p g
    let out := loopLicmPass.run p
    if !hits.isEmpty then
      let size := fun ir => (x64Bytes 1 ir (FastFrontend.buildBlockBoundsCfg ir)).size
      IO.println s!"I\t{name}\t{mode}\t{size p}\t{size out}"
    let mut edits := 0
    for pc in [:p.numSlots] do
      let op := p.getSlot pc
      if out.getSlot pc != op then
        unless hits.contains pc && out.getSlot pc == replacement op do
          throw (IO.userError s!"unexpected rewrite {pc}")
        edits := edits+1
        v := flag v (classify op)
        IO.println s!"D\t{name}\t{mode}\t{pc}\t{repr op}"
    unless edits == hits.length do throw (IO.userError "rewrite count")
  return v

/-- Look through arbitrary unchanged intermediate blocks for a covering guard
    on every outside path. This test permits different producers and slots. A
    root, a clobber or a call ends the search. No assumption about actual host
    scratch liveness is made here. The budget covers each CFG edge once. -/
private def walkEntries (g : Graph) (l : Loop) (source clean : Nat → Bool) :
    Nat → List Nat → Std.HashSet Nat → Bool → Bool
  | _, [], _, found => found
  | 0, _::_, _, _ => false
  | n+1, z::zs, seen, found =>
    if seen.contains z then walkEntries g l source clean n zs seen found
    else if l.blocks.contains z then false
    else if source z then walkEntries g l source clean n zs (seen.insert z) true
    else if !clean z || g.preds[z]!.isEmpty || g.dom.getIdom z == noBlockId then false
    else walkEntries g l source clean n (g.preds[z]! ++ zs) (seen.insert z) found

def census (name mode : String) (p : PackedIrProg) : IO Unit := do
  let g := graph p
  let mut v ← checkSites name mode p g
  let cfg := FastFrontend.buildBlockBoundsCfg p
  let bs := (buildMachPlan p cfg).blocks.map X64Stream.localBlock
  let hs := bs.map X64Stream.header
  let edges := X64Emit.streamEdges p hs (fun i => bs[i]!)
  let pro := (X64DirectPro.buildDirectProMap p hs (p.numSlots + 21)).1
  let xmm := X64Xmm.plan p bs.size (fun i => bs[i]!) edges
    (fun pc => pc < pro.size && pro[pc]! != 0xffffffff)
  let mut ix := Array.replicate g.cfg.numBlocks bs.size
  for i in [:bs.size] do
    let b := (g.cfg.blockOfPc bs[i]!.startPc.toNat).toNat
    if b ≥ ix.size then throw (IO.userError "unmapped native block")
    ix := ix.set! b i
  let flow := buildExactFlow p g.cfg
  v := flag v 50 flow.hasCallReg
  for l in g.loops do
    let i := ix[l.header]!
    if i ≥ bs.size then throw (IO.userError s!"missing header {l.header}")
    let b := bs[i]!
    let pc := b.startPc.toNat
    v := flag v 2 true l.latches.length
    v := flag v 3 (l.entries.length != 1)
    let slices := shape b edges[i]!
    let some sl := slices.find? (·.kind != .plain) | continue
    let gs := guards sl.kind
    let head := sl.startPc == b.startPc
    let falls := fun j => j+1 == i && bs[j]!.endPc == b.startPc &&
      !(p.getSlot g.ops[(g.cfg.blockOfPc bs[j]!.startPc.toNat).toNat]!.back! matches .ja .. | .exit)
    let taken := l.latches.all fun z => !falls ix[z]!
    let pcs := l.blocks.flatMap fun z => g.ops[z]!.toList
    let good := fun (w : WindowGuardPlan) => pcs.all fun q => preserves w.baseReg (p.getSlot q)
    let stable := gs.any good
    let allStable := gs.all good
    let host := keep? p sl.kind pcs
    let uniqueGuard := l.blocks.all fun z =>
      let j := ix[z]!
      (shape bs[j]! edges[j]!).all (fun s => s.startPc == sl.startPc || s.kind == .plain)
    let solo := host && uniqueGuard && taken
    let adj := l.entries.length == 1 && falls ix[l.entries.head!]!
    let edge := adj && head && edges[i-1]!.reuseNext
    let hint := X64Xmm.hint xmm sl.startPc.toNat
    let restore := hint.first.xmm != 0 || hint.second.xmm != 0
    let xr := adj && gs.length == (if hint.first.xmm != 0 then 1 else 0) +
      (if hint.second.xmm != 0 then 1 else 0)
    let pre := fun (exactSlot : Bool) (z : Nat) =>
      let j := ix[z]!
      let ss := shape bs[j]! edges[j]!
      gs.all fun w => ss.any fun s =>
        (guards s.kind).any (fun a => if exactSlot then WindowEdges.covers a w else X64Xmm.covers a w) &&
        g.ops[z]!.all fun q => q < s.startPc.toNat || preserves w.baseReg (p.getSlot q)
    let allPre := !l.entries.isEmpty && l.entries.all (pre false)
    let exactPre := !l.entries.isEmpty && l.entries.all (pre true)
    let preAdj := adj && allPre
    let actual := edge || xr
    let wr := gs.any (·.writable)
    let clean := gs.all fun w => g.dom.getDomCleanMask l.header &&& IrOpView.regBit w.baseReg != 0
    v := flag v 9
    v := flag v 10 head
    v := flag v 11 taken
    v := flag v 12 stable
    v := flag v 13 allStable
    v := flag v 14 host
    v := flag v 15 solo
    v := flag v 16 (solo && !wr)
    v := flag v 17 (solo && wr)
    v := flag v 18 (solo && gs.length > 1)
    v := flag v 19 (solo && l.blocks.length == 1)
    v := flag v 20 (solo && l.blocks.length > 1)
    v := flag v 21 (solo && allPre)
    v := flag v 22 (solo && preAdj)
    v := flag v 23 (solo && edge)
    v := flag v 24 (solo && xr)
    v := flag v 25 (solo && actual)
    v := flag v 26 adj
    v := flag v 27 edge
    v := flag v 28 xr
    v := flag v 29 (adj && allStable)
    v := flag v 30 (edge && allStable)
    v := flag v 31 (xr && allStable)
    v := flag v 32 (adj && host)
    v := flag v 33 preAdj
    v := flag v 34 (preAdj && allStable)
    v := flag v 35 allPre
    v := flag v 36 (allPre && allStable)
    v := flag v 37 (allPre && host)
    v := flag v 38 (actual && allStable)
    v := flag v 39 (actual && host)
    v := flag v 40 (!taken)
    v := flag v 41 (!restore)
    v := flag v 42 restore
    v := flag v 43 exactPre
    v := flag v 44 (exactPre && allStable)
    v := flag v 45 (allStable && !uniqueGuard)
    v := flag v 46 (solo && !restore)
    v := flag v 47 clean
    v := flag v 48 (flow.inDegOf pc ≥ 3)
    v := flag v 49 (flow.hasCallReg && p.isLeader pc)
    v := flag v 51 true gs.length
    v := flag v 52 solo gs.length
    v := flag v 53 (solo && actual) gs.length
    v := flag v 54 (!wr)
    v := flag v 55 wr
    -- A broader, independent veto using OpMeta. This deliberately ignores scratch
    -- register conflicts, other guards and the restrictions of the proof.
    let noCall := fun op => !(op matches IrOpView.callImm .. | .callReg .. | .callSyscall .. | .exit)
    let noDefs := fun (w : WindowGuardPlan) (q : Nat) =>
      (p.getSlot q).defRegMask &&& IrOpView.regBit w.baseReg == 0
    let same := fun (w : WindowGuardPlan) => pcs.all (noDefs w)
    let nc := pcs.all fun q => noCall (p.getSlot q)
    let fromPred := fun (w : WindowGuardPlan) (z : Nat) =>
      let j := ix[z]!
      (shape bs[j]! edges[j]!).any fun s =>
        (guards s.kind).any (fun a => X64Xmm.covers a w) &&
        g.ops[z]!.all fun q => q < s.startPc.toNat || (noDefs w q && noCall (p.getSlot q))
    let covered := fun w => !l.entries.isEmpty && l.entries.all (fromPred w)
    let allGs := slices.toList.flatMap (fun s => guards s.kind)
    let matching := allGs.filter same
    let matchPre := matching.filter covered
    let mask := nc && gs.all same
    let warm := gs.any fun w => same w && l.entries.any (fromPred w)
    let single := uniqueGuard && mask
    v := flag v 56 mask
    v := flag v 57 (mask && gs.all covered)
    v := flag v 58 (mask && actual)
    v := flag v 59 (nc && !matching.isEmpty)
    v := flag v 60 (nc && !matchPre.isEmpty)
    v := flag v 61 nc matching.length
    v := flag v 62 nc matchPre.length
    v := flag v 63 (allStable && uniqueGuard)
    v := flag v 64 (allStable && head)
    v := flag v 65 (mask && taken)
    v := flag v 66 (nc && warm)
    v := flag v 67 (mask && exactPre)
    v := flag v 68 (head && uniqueGuard && mask)
    v := flag v 69 (l.entries.length == 1)
    v := flag v 70 (!matchPre.isEmpty)
    v := flag v 71 (nc && head && warm)
    v := flag v 72 (gs.all same)
    v := flag v 73 true
    v := flag v 74 true allGs.length
    v := flag v 75 (nc && allGs.any covered)
    v := flag v 76 nc
    v := flag v 77 (nc && allGs.all (fun w => covered w && same w))
    v := flag v 78 (nc && gs.any (fun w => same w && covered w))
    v := flag v 79 single
    v := flag v 80 (l.entries.length > 1)
    let upstream := if nc then matching.filter fun w =>
        walkEntries g l (fromPred w) (fun z => g.ops[z]!.all fun q =>
          noDefs w q && noCall (p.getSlot q)) (3*g.cfg.numBlocks+1) l.entries ∅ false
      else []
    let viaHint := slices.any fun s =>
      let h := X64Xmm.hint xmm s.startPc.toNat
      let ws := guards s.kind
      (h.first.xmm != 0 && ws.head?.any same) || (h.second.xmm != 0 && ws[1]?.any same)
    v := flag v 81 (!upstream.isEmpty)
    v := flag v 82 true upstream.length
    v := flag v 83 (head && gs.any fun w => upstream.contains w)
    v := flag v 84 (solo && !upstream.isEmpty)
    v := flag v 85 (adj && viaHint)
    v := flag v 86 (adj && nc && viaHint)
    -- Keep one record per eligible base and guard. In particular, a hint
    -- within a block need not have come from outside the block. Check the
    -- incoming mask and exclude copies overwritten before the use.
    if nc && !matching.isEmpty then
      let bodySlices := l.blocks.flatMap fun z =>
        let j := ix[z]!
        (shape bs[j]! edges[j]!).toList
      let writes := fun (x : UInt8) (s : MachSlice) =>
        let h := X64Xmm.hint xmm s.startPc.toNat
        x != 0 && (h.save0 == x || h.save1 == x)
      let store := bodySlices.any fun s => (guards s.kind).any (·.writable)
      let rawStore := pcs.any fun q => p.getSlot q matches .stImm .. | .stx ..
      let carriesAll := pcs.all fun q => carries (p.getSlot q)
      for s in slices do
        let h := X64Xmm.hint xmm s.startPc.toNat
        for (w, t) in (guards s.kind).zip [h.first, h.second] do
          if !same w then continue
          let x := t.xmm
          let door := x != 0 && (X64Xmm.hint xmm pc).incoming &&& (1 <<< x.toUInt16) != 0 &&
            !slices.any (fun a => a.startPc < s.startPc && writes x a)
          let saved := bodySlices.any (writes x)
          let live := door && adj && taken && !saved && !store && !rawStore && carriesAll
          let self := l.blocks.length == 1 && adj && taken && door && keepXmm? p xmm b pcs w x
          IO.println s!"R\t{name}\t{mode}\t{pc}\t{s.startPc}\t{w.baseReg}\t{w.minOff}\t{w.span}\t{w.writable}\t{taken}\t{adj}\t{upstream.contains w}\t{x}\t{door}\t{saved}\t{store}\t{rawStore}\t{carriesAll}\t{live}\t{good w}\t{self}"
    if solo || !upstream.isEmpty || (nc && viaHint) || (allStable && (allPre || actual)) || (nc && (warm || !matchPre.isEmpty || single)) then
      IO.println s!"W\t{name}\t{mode}\t{pc}\t{sl.startPc}\t{gs.length}\t{l.blocks.length}\t{l.latches.length}\t{l.entries.length}\t{solo}\t{wr}\t{allPre}\t{edge}\t{xr}\t{exactPre}\t{head}\t{taken}\t{uniqueGuard}\t{host}\t{restore}\t{mask}\t{matchPre.length}\t{warm}\t{single}\t{upstream.length}\t{viaHint}"
  IO.println s!"P\t{name}\t{mode}\t{String.intercalate "\t" (v.toList.map toString)}"

def both (name : String) (p : PackedIrProg) : IO Unit := do
  census name "Quick" (OptPreset.quick.pass.run p)
  census name "Full" (OptPreset.full.pass.run p)

end LoopSurvey

def main (args : List String) : IO Unit := do
  IO.println ("T\tname\tmode\t" ++ String.intercalate "\t" LoopSurvey.fields)
  for a in args do
    let p ← LoopSurvey.readElf a
    LoopSurvey.both ((a.splitOn "/").getLast!) p
    (← IO.getStdout).flush

