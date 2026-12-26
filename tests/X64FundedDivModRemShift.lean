-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedShift128
import Trjitt.Backend.X64FundedShift128Static
import Trjitt.ElfReloc
import Trjitt.Backend.X64Machine

/-! Pass a directory containing the five pinned race ELFs. An optional second
argument names an existing directory for the C differential runner's inputs.
If the rest of the fixture is present, include its router and four support programs. -/
open Trjitt Sbpf Ir Backend Decompile.Summary Decompile.Udiv128
open Backend.X64FundedDivModRem Backend.X64FundedDivModRem.Native Backend.X64FundedShift128
open Backend.X64FundedUdiv128 (compileEffects)

private def plans : List (String × List (Nat × Nat × Kind)) :=
  [("raydium_cpmm", [(83833,83839,.divmod),(84228,84878,.shl),(84109,84899,.shr)]),
   ("orca_whirlpool", [(172967,172973,.divmod),(44001,173922,.shl),(44011,172691,.shr)]),
   ("meteora_dlmm", [(214814,213721,.divmod),(83098,214818,.rem),
     (48140,214915,.shl),(49671,214786,.shr)]),
   ("pump_fun", [(224879,224885,.divmod),(225271,225668,.shl),(225147,225534,.shr)]),
   ("spl_token_2022", [(63781,63787,.divmod),(64153,65422,.shl),(64050,66106,.shr)])]

private abbrev OperandVector := UInt64 × UInt64 × UInt64 × UInt64

private def vectors (k : Kind) : List OperandVector :=
  let m := (0xffffffffffffffff : UInt64)
  if k = .shl ∨ k = .shr then
    [0,1,31,32,63,64,65,127,128,129,m].flatMap fun b =>
      [(1,2,b,91),(m,m,b,0),(0,0,b,m),(0x8123456789abcdef,0xf123456789abcdef,b,3)]
  else
    [1,2,0x100000000,0x3ffffffff,m].flatMap (fun d =>
      [0,d-1,d,m].flatMap fun hi => [(0,hi,d,0),(m,hi,d,0)]) ++
      [(1,0,0,0),(m,m,0,1),(7,0,2,1),(0x5fffffffa8000000,1,0x3ffffffff,0),
       (0x60000003a7fffffe,1,0x3ffffffff,0)]

private def bytes (xs : List ZellicX86.Byte) : ByteArray :=
  ⟨(xs.map (fun x => x.toNat.toUInt8)).toArray⟩

private def dumpCall (dir : String) (f : Nat) (s : Spec) (e t : VmState) (a : Prepared)
    (rs : Array UInt64) (j : Nat) : IO Unit := do
  let pr := X64Machine.zellicBaseProfile
  let wide := s.kind == .rem && !(s.arg (regs e) 1 < s.arg (regs e) 2)
  let body := a.bytes pr 4096 s e
  let doneCode := Emit.X64Encoder.mov32ri Emit.X64Encoder.rax 1 ++ Emit.X64Encoder.ret
  let cold := Emit.X64Encoder.mov32ri Emit.X64Encoder.rax 0 ++ Emit.X64Encoder.ret
  let image := a.stub pr 4096 s e doneCode ++ cold
  let head := #[s.bound.toUInt64, (s.steps (regs e)).toUInt64, s.depth.toUInt64,
    s.regs.toNat.toUInt64, s.kind.code, body.length.toUInt64, image.length.toUInt64,
    a.trace.writes.length.toUInt64, wide.toNat.toUInt64]
  let data := (head ++ rs ++ t.regs).foldl pushWord .empty
  IO.FS.writeBinFile s!"{dir}/{f}-{j}.case" (data ++ bytes image ++ t.mem.stack.data)

private def check (p : VerifiedProgram) (ir : PackedIrProg) (pc f : Nat) (s : Spec)
    (dir : Option String) : IO Unit := do
  let fx := compileEffects p f s.bound
  let mem := canonicalStackGuestMem p.version 16384
  let some ws := codeOf s.cost | throw (IO.userError s!"cost {f}")
  if let some path := dir then
    IO.FS.writeBinFile s!"{path}/{f}.cost" (ws.foldl pushWord .empty)
  let mut hits := 0
  let mut misses := 0
  for (lo,hi,b,d) in vectors s.kind do
    let rs := if s.regs then #[77,lo,hi,b,d,5,6,7,8,9,0x200001000]
              else #[77,0x200000fe0,lo,hi,b,d,6,7,8,9,0x200001000]
    let c : VmState := { regs := rs, pc, cu := Int64.ofInt (s.bound+1), frames := #[], mem }
    let e := enterCall p c f
    let r := regs e
    let on := match s.kind with
      | .divmod => d == 0 && hi < b
      | .rem => d == 0 && b != 0
      | _ => b < 128
    unless room p s e && !(room p s {e with cu := e.cu - 1}) do
      throw (IO.userError s!"funding {f}")
    for depth in [62,63] do
      let deep := enterCall p {c with frames := Array.replicate depth default} f
      unless room p s deep == decide (depth+1+s.depth < 64) do throw (IO.userError "depth")
    let chosen := choose s r
    let opt := prepare p s fx 4096 e
    unless opt.isSome == on && (prepare p s fx 4096 {e with cu := e.cu - 1}).isNone do
      throw (IO.userError "dispatch")
    if !on then
      unless (emit X64Machine.zellicBaseProfile 4096 s e opt).isEmpty do
        throw (IO.userError "fallback bytes")
    unless chosen.isSome == on do throw (IO.userError "operand guard")
    if let some k := chosen then
      unless k.answer.words == s.words r do throw (IO.userError "word mismatch")
      hits := hits + 1
    else misses := misses + 1
    if !s.kind.divides || b != 0 || d != 0 then
      let t := returnedState p.cfg s fx e
      if let some a := opt then
        unless a.trace.r.arr.extract 0 6 == t.regs.extract 0 6 &&
            (applyStores c.mem a.trace.writes).stack.data == t.mem.stack.data do
          throw (IO.userError "trace")
        if let some path := dir then dumpCall path f s e t a rs hits
      let n := debit s r
      unless n == s.steps r && n ≤ s.bound do throw (IO.userError "debit")
      if s.kind == .shl || s.kind == .shr then
        let some q := X64FundedShift128Static.recognize ir f | throw (IO.userError "static miss")
        unless X64FundedShift128Static.debit q r == n &&
          (X64FundedShift128Static.result q r).arr.extract 0 6 == t.regs.extract 0 6 do
          throw (IO.userError "static effects")
      let out := if s.regs then [t.getReg 0,t.getReg 1] else
        (List.range (s.len/8)).map fun i => readU64LE t.mem.stack.data (4064+8*i)
      unless out == s.words r do throw (IO.userError s!"ABI {f} {out} {s.words r}")
      for actual in [Sbpf.runFuel p defaultSyscallHandler (n+1) c,
          packedSemantics.runFuel ir defaultSyscallHandler (n+1) c] do
        let .halt .outOfCompute u := actual | throw (IO.userError "halt")
        unless t.regs == u.regs && t.mem.stack.data == u.mem.stack.data && t.cu == u.cu &&
            t.pc == u.pc && t.pc == pc+1 && t.frames == u.frames && t.frames.isEmpty do
          throw (IO.userError s!"mismatch {pc} {lo} {hi} {b} {d}")
  IO.println s!"{f} {repr s.kind} regs={s.regs} bound={s.bound} hits={hits} misses={misses}"


/-- One table per program, one code prefix per eligible direct caller.
    A bounded backward search only proposes a displacement. Each prefix
    contains its own equality guard. -/
private def staticSites (ir : PackedIrProg) (p : VerifiedProgram) (name : String)
    (dir : Option String) : IO Unit := do
  let ts := X64FundedShift128Static.targets ir
  for (f,q) in ts do
    let some spec := certifyAt p f | throw (IO.userError "static certificate")
    unless spec.kind == (if q.left then .shl else .shr) && spec.regs == q.byReg &&
      spec.bound == q.bound && spec.depth == 0 do throw (IO.userError "shape")
    let mut hits := 0
    let mut sites := 0
    for pc in [:ir.numSlots] do
      if ir.rawText[8*pc]! != 0x85 || ir.getSlot pc != .callImm f.toUInt32 then continue
      sites := sites + 1
      for n in [:min (pc+1) 129] do
        let first := some (pc-n)
        let some (_,d) := X64FundedShift128Static.Native.site ir ts 0 first pc f | continue
        let bs := X64FundedShift128Static.Native.siteBytes ir ts 0 first pc f
        unless bs == X64FundedShift128Static.Native.guardedBytes q 0 d &&
          bs.drop (bs.length-2) == Emit.X64Encoder.jmpRel8 10 do throw (IO.userError "layout")
        if let some path := dir then
          IO.FS.writeBinFile s!"{path}/site-{f}-{pc}.bin" (bytes bs)
        IO.println s!"SITE {name} {f} {pc} {d.toInt} {bs.length}"
        hits := hits + 1
        break
    unless hits == sites && sites > 0 do throw (IO.userError s!"missing prefix {name} {f}")
    IO.println s!"STATIC {name} {f} {q.byReg.toNat} {q.left.toNat} {q.alt.toNat} {sites} {hits}"

def main (args : List String) : IO Unit := do
  let root :: rest := args | throw (IO.userError "expected race ELF directory")
  if let some path := rest.head? then
    for reg in [false,true] do
      for (name,bs) in [("divmod",divBytes reg false),("rem",remBytes reg false),
          ("wide",remBytes reg true),("shl",shiftBytes reg true),("shr",shiftBytes reg false)] do
        IO.FS.writeBinFile s!"{path}/{name}{reg.toNat}.bin" (bytes bs)
        IO.println s!"{name}{reg.toNat} {bs.length} bytes"
  let extra : List (String × List (Nat × Nat × Kind)) :=
    [("storm_router", [(1240,1534,.shl),(1137,1555,.shr)]),
     ("pump_fees", []), ("spl_ata", []), ("spl_memo", []), ("spl_token", [])]
  for (name,sites) in plans ++ extra do
    if sites.isEmpty || name == "storm_router" then
      unless ← System.FilePath.pathExists s!"{root}/{name}.so" do continue
    let .ok l := ElfReloc.loadRelocatedElf (← IO.FS.readBinFile s!"{root}/{name}.so")
      | throw (IO.userError "ELF")
    let some ver := Version.ofFlags l.eFlags | throw (IO.userError "version")
    let cfg : AgaveConfig := {textVaddr := l.textVaddr, enableStackFrameGaps := false}
    let .ok ir := FastFrontend.verifyAndLiftPacked ver cfg l.text l.entryPc
      | throw (IO.userError "packed")
    let .ok p := verifyProgramWithConfig ir.version ir.rawText ir.entryPc ir.cfg
      | throw (IO.userError "verify")
    if let some path := rest.head? then IO.FS.writeBinFile s!"{path}/{name}.raw" ir.rawText
    IO.println name
    let shifts := sites.filter fun (_,_,k) => k == .shl || k == .shr
    unless (X64FundedShift128Static.targets ir).length == shifts.length do
      throw (IO.userError s!"shift target count {name}")
    staticSites ir p name rest.head?
    for (pc,f,kind) in sites do
      unless p.insns[pc]! == some (.callImm f) do throw (IO.userError "caller")
      let some s := certifyAt p f | throw (IO.userError s!"certificate {f}")
      unless s.kind == kind do throw (IO.userError s!"kind {f}")
      check p ir pc f s rest.head?
