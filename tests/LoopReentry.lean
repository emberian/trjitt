-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindReentryStitch

/-! Run via tests/loop_reentry.sh. One caller instruction counts as one
    unit, whatever the handler charges separately. The two Braid calls
    model transfer-checked fee writes with a fixed child debit. -/
open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Decompile.Kind

def config (P : Loaded) : SyscallCfg := { vm := P.prog.cfg, sysvars := [(SYSVAR_CLOCK_ID, pushW .empty 484000001 ++ zeroByteArray 32)] }
def lim : Lims := { stack := 65536, heap := 32768 }
def xfer (s : VmState) : Option Callee := do
  let load := s.mem.load .b8
  let ia ← load (s.getReg 1 + 24)
  let n ← load (ia + 1)
  let addr := fun i => load (s.getReg 2 + 56 * i + 24)
  let a ← addr 0
  let m ← addr 1
  let b ← addr 2
  let rate ← s.mem.load .b2 (m+48)
  let fee := min (← load (m+56)) ((n * rate + 9999) / 10000)
  let change := fun (r x : UInt64) => (r, pushW .empty x)
  return {
    r0 := 0, units := (s.cu - 1000).toUInt64,
    patches := [change (a+64) ((← load (a+64)) - n),change (b+64) ((← load (b+64)) + n - fee),
                change (a+120) ((← load (a+120))+1),change (a+128) ((← load (a+128))+n),
                change (b+112) ((← load (b+112))+fee),change (b+120) ((← load (b+120))+1)],
    data := pushW .empty (n-fee) }
def host (P : Loaded) : SyscallHandler := fun h s =>
  if invokes.contains h then if s.cu < 1000 then .halt .syscallAbort { s with cu := 0 } else match (xfer s).bind (·.answer s) with
    | some t => .cont { t with pc := s.pc }
    | none => .halt .syscallAbort s
  else solanaBuiltinSyscallHandler (config P) h s
def poolRun (b : ByteArray) (amount : UInt64) : Launch :=
  { input := (pushW .empty amount).copySlice 0 b (b.size-48) 8, r2 := 0, units := 500000 }

def learn (P : Loaded) (l : Launch) : Launch := Id.run do
  let mut q := l.state P.prog lim P.ro P.roAt
  let mut calls := []
  for _ in [0:500000] do
    if let some (.callSyscall h) := P.prog.insns.getD q.pc none then
      if invokes.contains h then
        if let some c := xfer { q with cu := q.cu - 1 } then calls := c :: calls
    match stepInsn P.prog (host P) q with
    | .halt _ _ => break
    | .cont t => q := t
  return { l with calls := calls.reverse }

def compileWalk (P : Loaded) (training : Array Launch) (head after : Nat)
    (headers : List (UInt64 × MemWidth)) : IO (KeptSandwich P everywhere) := do
  let job : KindJob := { lims := lim, sysvars := (config P).sysvars, runs := training }
  match keepReentry P job head headers with
  | .error e => throw (IO.userError e)
  | .ok artifact =>
    let K := artifact.code
    unless K.cut.pc == head && K.post.entry.pc == after do throw (IO.userError "wrong exit")
    for i in (LoopExit.writes P.prog ((LoopExit.atHead P.prog head).getD default)) do
      unless K.post.entry.reg i == some (.v i 0) do throw (IO.userError "pinned loop output")
    return K

def compareRun (P : Loaded) (K : KeptSandwich P everywhere) (l : Launch)
    (expectedHit : Bool) (sys : SyscallHandler) : IO (Nat × Nat × Nat) := do
  let p := l.state P.prog lim P.ro P.roAt
  let mut q := p
  let mut pre := 0
  let mut atExit := 0
  let mut payout := 0
  for n in [0:500000] do
    if q.pc == K.cut.pc && q.frames.isEmpty && pre == 0 then pre := n
    if q.pc == K.post.entry.pc && q.frames.isEmpty && atExit == 0 then atExit := n
    if let some (.callSyscall h) := P.prog.insns.getD q.pc none then
      if invokes.contains h && atExit > 0 then payout := payout+1
    match stepInsn P.prog sys q with
    | .cont t => q := t
    | .halt c y =>
      match K.execute sys 500000 p with
      | some (.graph o) =>
        unless expectedHit && pre > 0 && atExit > pre &&
          c == .ok && y.getReg 0 == o.r0 && y.cu.toUInt64 == o.units &&
          y.returnData == o.returnData && y.returnProgramId == o.returnProgramId &&
          y.mem.input.data == o.mem.input.data do throw (IO.userError "wrong compiled outcome")
        unless (K.beforeCode sys 500000 p).isSome do throw (IO.userError "no prefix spill")
        if P.ro.size > 0 && (payout != 1 || y.returnData.size != 8) then
          throw (IO.userError "missing payout")
        return (pre, n + 1 - atExit, n + 1)
      | some (.vm d z) =>
        unless c == d && y.cu == z.cu && y.pc == z.pc && y.regs == z.regs &&
          y.faultKind == z.faultKind && y.faultVaddr == z.faultVaddr && y.faultLen == z.faultLen &&
          y.returnData == z.returnData && y.returnProgramId == z.returnProgramId &&
          y.mem.input.data == z.mem.input.data && y.mem.stack.data == z.mem.stack.data &&
          y.mem.heap.data == z.mem.heap.data do throw (IO.userError "wrong fallback")
        if expectedHit then throw (IO.userError s!"no settlement hit at {K.post.entry.pc}, {K.pre.why}, {K.post.kind.synth.why}")
        return (0, 0, n+1)
      | none => throw (IO.userError "ran out of evaluator fuel")
  throw (IO.userError "reference timeout")

def braid (dir : System.FilePath) : IO Unit := do
  let .ok P := loadElf (← IO.FS.readBinFile (dir / "braid_venues.so")) | throw (IO.userError "ELF")
  for (name,head) in [("pool8",3698),("pool16",3688)] do
    let b ← IO.FS.readBinFile (dir / name)
    let training := #[10000000,44000000000000].map fun n => learn P (poolRun b n)
    let K ← compileWalk P training head (head+1) [(0x400000060,.b8),(0x400000068,.b8)]
    unless K.post.entry.words.any (fun w => w.1 == 0x400000060) do
      throw (IO.userError "pool header lost")
    let mut before := 0
    let mut added := 0
    let mut total := 0
    for n in [11000000,1000000000000,38000000000000] do
      let (a,x,t) ← compareRun P K (poolRun b n) true (host P)
      before := before+a
      added := added+x
      total := total+t
    unless added == 966 do throw (IO.userError "incomplete settlement")
    IO.println s!"braid_venues {name}, three held-out swaps {before} -> {before+added} / {total}"
    let l := poolRun b 1000000000000
    let failPayout : SyscallHandler := fun h s =>
      if invokes.contains h && s.getReg 5 != 0 then .halt .syscallAbort s else host P h s
    let _ ← compareRun P K l false failPayout
    let _ ← compareRun P K { l with units := 3000 } false (host P)
    let _ ← compareRun P K { l with units := 0 } false (host P)

def router (dir : System.FilePath) : IO Unit := do
  let .ok P := loadCodeWithRegistries (← IO.FS.readBinFile (dir / "router.bin"))
    .empty 0 3 0 0 64 4096 0 .empty .empty | throw (IO.userError "router")
  let input ← IO.FS.readBinFile (dir / "router.input")
  let sample := fun k => ({ input := input.extract (k*256) ((k+1)*256), r2 := 0, units := 200000 } : Launch)
  let mut saved := 0
  let mut specialized := 0
  let mut calls := 0
  let mut units := 0
  for (tag, head, exit) in [(1,47,52),(2,59,64),(3,32,37)] do
    let K ← compileWalk P (#[tag-1,tag+2].map sample) head exit []
    for k in [0:192] do
      let l := sample k
      if l.input.get! 56 == tag.toUInt8 then
        let (a,x,t) ← compareRun P K l true (host P)
        saved := saved+x
        specialized := specialized+a+x
        calls := calls+1
        units := units+t
    for n in [0,4815,4820,4959] do
      let _ ← compareRun P K { sample (tag-1) with units := n } false (host P)
  unless calls == 70 && saved > 0 && units == 350798 do throw (IO.userError "wrong cold coverage")
  IO.println s!"complected_defi_slot DLMM {calls} cold, {saved} post, {specialized} / {units} cold units"

def main (args : List String) : IO Unit := do
  let dir := System.FilePath.mk (args.headD ".")
  if (← (dir / "braid_venues.so").pathExists) then braid dir
  router dir
