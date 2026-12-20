#!/usr/bin/env python3
"""Add a compact multi-slot consecutive mainnet chain dumper (`dump-chain`) to a private Svm build tree.

Applies on top of the block-replay `SVMRUN04` instrumentation (`scripts/block-replay/instrument.py`),
replaying consecutive `block-<slot>.blockctx` + `.footer` + `.wire` captures with carried account state
and `ProgramHistory`, verifying every slot's bank hash, capitalization, LtHash, and account overlaps,
and writing deduplicated ELFs (`elf/<text_hash>.so`) plus trailing-zero-trimmed per-slot run packs
(`slots/slot-<slot>.bin`, magic `SVMSLOT1`) and `chain.tsv`.
"""
from pathlib import Path


def edit(path: str, *pairs: tuple[str, str]) -> None:
    p = Path(path)
    s = p.read_text()
    for old, new in pairs:
        assert s.count(old) == 1, (p, old, s.count(old))
        s = s.replace(old, new)
    p.write_text(s)


edit(
    "Svm/Harness/MainnetBlock.lean",
    ("private structure Pending where", "structure Pending where"),
    ("private def beginStep ", "def beginStep "),
    ("private def Pending.finish ", "def Pending.finish "),
)

DUMP_CHAIN_LEAN = """
def trimZeros (d : ByteArray) : ByteArray := Id.run do
  let mut n := d.size
  while n > 0 && d.get! (n - 1) == 0 do
    n := n - 1
  return d.extract 0 n

def appendSlotRun (b : ByteArray) (tx id : Nat) (r : DumpRun)
    (callees : Std.HashMap (Nat × Nat) Nat) : ByteArray := Id.run do
  let mut b := b
  b := putU64 b tx
  b := putU64 b id
  b := putU64 b r.depth
  let (pr, ps) := r.parent.getD (none64, none64)
  b := putU64 (putU64 b pr) ps
  for x in [r.version, r.entryPc, r.textOff, r.textHash.toNat, r.textWords, if r.vasAdjust then 1 else 0] do
    b := putU64 b x
  b := putU64 b r.regs.size
  for x in r.regs do b := putU64 b x.toNat
  for x in [r.cu, r.heapSize, r.stackSize, r.input.size] do
    b := putU64 b x
  for g in r.input do
    b := putU64 (putU64 (putU64 (putU64 b g.vaddrOffset) g.addressSpaceReserved)
      (if g.writable then 1 else 0)) g.hostBase
    b := putBytes b g.data
  b := putU64 b r.sys.size
  for h : j in [0:r.sys.size] do
    let e := r.sys[j]
    b := putU64 (putU64 b e.key.toNat) e.pc
    for x in e.args do b := putU64 b x.toNat
    for x in [e.cuBefore, e.cuAfter, e.r0.toNat, e.status, (callees.get? (id, j)).getD none64,
        e.changes.size] do
      b := putU64 b x
    for (va, bytes) in e.changes do
      b := putBytes (putU64 b va.toNat) bytes
    b := putU64 b e.regionSizes.size
    for x in e.regionSizes do b := putU64 b x
  for x in [r.status.getD 4, r.steps, r.r0.toNat, r.cuLeft] do
    b := putU64 b x
  let w := (r.final.zipIdx).filter fun (g, _) => g.writable
  b := putU64 b w.size
  for (g, i) in w do
    b := putBytes (putU64 b i) g.data
  b := putBytes b (trimZeros r.stack)
  b := putBytes b (trimZeros r.heap)
  return b

def harvestBankElfs (f : FeatureSet) (b : SlotBank)
    (known : Std.HashMap UInt64 ByteArray) : Std.HashMap UInt64 ByteArray := Id.run do
  let mut out := known
  for (_, oa) in b.changes.toList do
    if let some sub := oa then
      let a := sub.val
      if a.data.size ≥ 64 then
        if let some img := Exec.prepareImage f a then
          let th := textHash img.ready.program
          if !out.contains th then
            let elf :=
              if a.owner == Pubkey.bpfLoaderUpgradeable then
                a.data.extract programdataMetadataSize a.data.size
              else a.data
            out := out.insert th elf
  return out

def dumpChain (chainDir : System.FilePath) (startSlot count : Nat) (out : System.FilePath) : IO Unit := do
  IO.FS.createDirAll (out / "elf")
  IO.FS.createDirAll (out / "slots")
  let chainTsv := out / "chain.tsv"
  IO.FS.writeFile chainTsv (tab ["slot", "txns", "votes", "ok_txns", "txn_cu", "vm_cu",
    "runs", "unique_progs_slot", "new_progs_slot", "bank_hash", "overlap", "diverged"] ++ "\\n")
  let mut chain : Option MainnetBlock.Chain := none
  let mut history : Option Exec.ProgramHistory := none
  let mut writtenElfs : Std.HashSet UInt64 := {}
  let mut allElfs : Std.HashMap UInt64 ByteArray := {}
  for idx in [0:count] do
    let slot := startSlot + idx
    let base := chainDir / s!"block-{slot}"
    let ctxPath := System.FilePath.mk (base.toString ++ ".blockctx")
    let sidePath := System.FilePath.mk (base.toString ++ ".footer")
    let wirePath := System.FilePath.mk (base.toString ++ ".wire")
    let ctx ← IO.FS.readBinFile ctxPath
    let side ← IO.FS.readBinFile sidePath
    let wire ← IO.FS.readBinFile wirePath
    let p ← IO.ofExcept (MainnetBlock.beginStep chain ctx side wire)
    let b0 ← IO.ofExcept (p.bank.prepareBlock.mapError BlockTest.blockError)
    let (cache, nextHist) := Exec.ProgramHistory.select history p.setup.programs b0.features
    for (th, elf) in (elfByText cache).toList do
      if !allElfs.contains th then allElfs := allElfs.insert th elf
    let mut b := b0
    let mut sysvars := Exec.SysvarMemo.empty
    let txns := p.admitted.verified.txns
    let mut results : List TxnOutcome := []
    let mut slotBuf := ByteArray.emptyWithCapacity (32 * 1024 * 1024)
    let mut runCount := 0
    let mut votes := 0
    let mut okTxns := 0
    let mut txnCu := 0
    let mut vmCu := 0
    let mut slotProgs : Std.HashSet UInt64 := {}
    let mut newProgs := 0
    let mut txIdx := 0
    for tx in txns do
      dumpRef.set { on := true }
      sysvars := sysvars.refresh b
      let bank := Exec.bankWith b sysvars.cache
      let r ← IO.lazyPure fun _ => Exec.executeTxn cache bank tx
      dumpRef.modify fun st => { st with on := false }
      let r ← IO.ofExcept (r.mapError fun g => BlockTest.blockError (.gap g))
      b := ← IO.ofExcept ((b.commit tx r).mapError (BlockTest.blockError ∘ Halt.failed))
      results := r :: results
      let isVote := tx.instrs.any fun ix => tx.staticKeys[ix.programIdx]? == some Pubkey.voteProgram
      if isVote then votes := votes + 1
      if r.error.isNone then okTxns := okTxns + 1
      txnCu := txnCu + (r.unitLimit - r.computeUnitsLeft)
      let st ← dumpRef.get
      if st.runs.size > 0 then
        let mut callees : Std.HashMap (Nat × Nat) Nat := {}
        for h : q in [0:st.runs.size] do
          if let some (pr, j) := st.runs[q].parent then callees := callees.insert (pr, j) q
        for h : id in [0:st.runs.size] do
          let dr := st.runs[id]
          if !allElfs.contains dr.textHash then
            allElfs := harvestBankElfs b.features b allElfs
          let some elf := allElfs.get? dr.textHash
            | throw (IO.userError s!"slot {slot} tx {txIdx} run {id}: missing ELF for textHash {hex dr.textHash.toNat 16}")
          if !writtenElfs.contains dr.textHash then
            IO.FS.writeBinFile (out / "elf" / s!"{hex dr.textHash.toNat 16}.so") elf
            writtenElfs := writtenElfs.insert dr.textHash
            newProgs := newProgs + 1
          slotProgs := slotProgs.insert dr.textHash
          if dr.depth == 0 then vmCu := vmCu + (dr.cu - dr.cuLeft)
          slotBuf := appendSlotRun slotBuf txIdx id dr callees
          runCount := runCount + 1
      dumpRef.set {}
      txIdx := txIdx + 1
    let some afterFooter := (b.applyFooter p.side.footer).toOption
      | throw (IO.userError s!"slot {slot}: footer failed")
    let some (bFinal, bankHash) := afterFooter.finalize p.setup.poh
      | throw (IO.userError s!"slot {slot}: finalization failed")
    let step ← IO.ofExcept (p.finish ⟨bFinal, bankHash, results.reverse⟩)
    unless step.errs.isEmpty do
      throw (IO.userError s!"slot {slot} verification failed: {step.errs}")
    chain := some step.chain
    history := some nextHist
    let mut header := "SVMSLOT1".toUTF8
    header := putU64 (putU64 (putU64 header slot) txIdx) runCount
    IO.FS.writeBinFile (out / "slots" / s!"slot-{slot}.bin") (header.append slotBuf)
    let row := tab [toString slot, toString txIdx, toString votes, toString okTxns,
      toString txnCu, toString vmCu, toString runCount, toString slotProgs.size,
      toString newProgs, BlockTest.hex bankHash, toString step.overlap, toString step.diverged]
    let h ← IO.FS.Handle.mk chainTsv .append
    h.putStrLn row
    h.flush
    IO.println s!"dumped slot {slot} ({idx + 1}/{count}): txns={txIdx} runs={runCount} progs={slotProgs.size} (+{newProgs} new) vm_cu={vmCu} bank={BlockTest.hex bankHash}"
    (← IO.getStdout).flush

end Svm.Harness.TraceStatsRun
"""

edit(
    "Svm/Harness/TraceStatsRun.lean",
    ("end Svm.Harness.TraceStatsRun", DUMP_CHAIN_LEAN.lstrip()),
)

edit(
    "Main.lean",
    (
        '  | ["dump-block", path, out] => do',
        '''  | ["dump-chain", chainDir, startStr, countStr, out] => do
    let some startSlot := startStr.toNat? | IO.eprintln "bad start slot"; return 2
    let some count := countStr.toNat? | IO.eprintln "bad slot count"; return 2
    TraceStatsRun.dumpChain chainDir startSlot count out
    return 0
  | ["dump-block", path, out] => do''',
    ),
)
