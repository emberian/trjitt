"""Adapt the pinned SVMRUN02 writer to a whole signed block, in a private build tree."""
from pathlib import Path


def edit(path, *pairs):
    p = Path(path)
    s = p.read_text()
    for old, new in pairs:
        assert s.count(old) == 1, (p, old)
        s = s.replace(old, new)
    p.write_text(s)


edit("Svm/Exec/TraceStats.lean",
     ("regionSizes := after.mem.input.map (·.data.size)", """regionSizes := after.mem.input.map fun g =>
          g.data.size + (if g.writable then 2 ^ 63 else 0)"""),
     ("  final : Array InputRegion := #[]", """  final : Array InputRegion := #[]
  stack : ByteArray := .empty
  heap : ByteArray := .empty"""),
     ("final := s.mem.input }", "final := s.mem.input, stack := s.mem.stack, heap := s.mem.heap }"),
     ("    if s.cu == 0 then return none\n    dumpRef", "    dumpRef"),
     ("  let mut out : Array Change := #[]", """  if a == b then return #[]
  let mut out : Array Change := #[]"""))
edit("Svm/Exec/Vm.lean",
     ("TraceStats.dumpLeave id 1 (steps", "TraceStats.dumpLeave id (10 + f.ctorIdx) (steps"))
edit("Svm/Harness/TraceStatsRun.lean",
     ('"SVMRUN02".toUTF8', '"SVMRUN04".toUTF8'),
     ("  return b\n\ndef nameOf", "  return putBytes (putBytes b r.stack) r.heap\n\ndef nameOf"),
     ("def dumpTx (ctx side wire : ByteArray) (first last : Nat)",
      "def dumpBlock (ctx side wire : ByteArray)"),
     ("  let (setup, _) ← IO.ofExcept parsed", """  let (setup, s) ← IO.ofExcept parsed
  let first := 0
  let last := setup.txns.size - 1
  unless s.parentObserved && setup.txns.size == setup.sigs.size do
    throw (IO.userError "expected a standalone capture with signatures")"""),
     ('"ok", "cu", "runs"', '"ok", "cu", "runs", "vote", "programs"'),
     ("toString st.runs.size]", """toString st.runs.size,
        toString (tx.instrs.any fun ix => tx.staticKeys[ix.programIdx]? == some Pubkey.voteProgram),
        ",".intercalate (Bench.programs tx)]"""),
     ('  IO.println s!"transactions {first}', '''  let some afterFooter := (b.applyFooter s.footer).toOption | throw (IO.userError "footer failed")
  let some (_, bankHash) := afterFooter.finalize setup.poh | throw (IO.userError "finalization failed")
  unless i == setup.txns.size && bankHash == s.bankHash do
    throw (IO.userError "incomplete replay or bank hash mismatch")
  IO.FS.writeFile (out / "bank.txt") s!"{s.slot} {i} {BlockTest.hex bankHash}\\n"
  IO.println s!"transactions {first}'''))
edit("Main.lean", ("import Svm.Harness\n", "import Svm.Harness\nimport Svm.Harness.TraceStatsRun\n"),
     ('  | ["instr", dir] => runInstr dir', '''  | ["dump-block", path, out] => do
    let ctx : System.FilePath := path
    TraceStatsRun.dumpBlock (← IO.FS.readBinFile ctx)
      (← IO.FS.readBinFile (ctx.withExtension "footer")) (← readWire ctx) out
    return 0
  | ["instr", dir] => runInstr dir'''))
