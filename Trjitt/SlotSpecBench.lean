import Trjitt.MainnetBench
import Trjitt.Decompile.Replay
import Trjitt.Decompile.CheckedToken
import Trjitt.Ir.SlotSpecialize

/-!
# Per-slot partial evaluation on the mainnet corpus (`trjitt slot-spec`)

For each program and call envelope this driver

1. derives the slot environment from several concrete calls of the same envelope: an input
   byte is *unknown* when it differs between two calls, when a call writes it, or when it is a
   lamports field; every other byte, the registers, the stack and the heap are frozen;
2. runs `SlotSpecialize.specialize` and reports the certified prefix length, the branches it
   decided, and the slots and blocks left reachable;
3. checks outcome parity between the original and the residual program on every call of the
   envelope, in the reference `PackedIr` semantics and in host-native code;
4. flips one frozen byte as a control: a state outside the environment must be able to tell
   the two programs apart, otherwise the specialization proved nothing about that byte;
5. times specialization, per-slot re-certification, native compilation and native execution;
6. optionally writes the residual as a patch list plus hot-pc bitmap for the GPU pipeline.
-/

namespace Trjitt.SlotSpecBench

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Ir Trjitt.Backend Trjitt.NativeExec
open Trjitt.MainnetBench Trjitt.Ir.SlotSpec Trjitt.Ir.SlotSpecialize

/-! ## 1. Envelopes -/

/-- Calls of one envelope: same accounts and instruction shape, different per-call data. -/
structure Envelope where
  label : String
  calls : Array ByteArray
  /-- Offset of one frozen input byte whose change must be observable (control). -/
  frozenProbe? : Option Nat := none

private def u64le (v : UInt64) : ByteArray :=
  ByteArray.mk ((List.range 8).toArray.map fun i => (v >>> (8 * i).toUInt64).toUInt8)

/-- SPL Token `Transfer` between two token accounts of one mint. -/
def splTransferInput (amount srcBal dstBal : UInt64) : ByteArray :=
  let tokenAcct (mint owner : ByteArray) (bal : UInt64) : ByteArray :=
    mint ++ owner ++ u64le bal ++ zeroByteArray 36 ++ ByteArray.mk #[1] ++ zeroByteArray (12 + 8 + 36)
  let mintKey := keyOf 0x11
  let authKey := keyOf 0x22
  let src : SolanaAccountInput := {
    key := keyOf 0x55, owner := splTokenProgramId, lamports := 2039280,
    data := tokenAcct mintKey authKey srcBal }
  let dst : SolanaAccountInput := {
    key := keyOf 0x66, owner := splTokenProgramId, lamports := 2039280,
    data := tokenAcct mintKey (keyOf 0x77) dstBal }
  let auth : SolanaAccountInput := {
    key := authKey, owner := zeroByteArray 32, lamports := 1000000000, data := ByteArray.empty,
    isSigner := true, isWritable := false }
  (serializeSolanaInput splTokenProgramId #[src, dst, auth] (ByteArray.mk #[3] ++ u64le amount)).1

/-- Offset of the instruction data in a serialized input (after the last account). -/
def ixDataOffset (input : ByteArray) : Nat := Id.run do
  let n := (readU64LE input 0).toNat
  let mut off := 8
  for _ in [0:n] do
    if input.get! off == 0xFF then
      let len := (readU64LE input (off + 80)).toNat
      off := off + 88 + len + 10240
      off := (off + 7) / 8 * 8
      off := off + 8
    else
      off := off + 8
  return off + 8

/-- Marker array with the lamports field of every account set. -/
def lamportsMask (input : ByteArray) : ByteArray := Id.run do
  let n := (readU64LE input 0).toNat
  let mut mk := zeroByteArray input.size
  let mut off := 8
  for _ in [0:n] do
    if input.get! off == 0xFF then
      for k in [0:8] do
        mk := mk.set! (off + 72 + k) 1
      let len := (readU64LE input (off + 80)).toNat
      off := off + 88 + len + 10240
      off := (off + 7) / 8 * 8
      off := off + 8
    else
      off := off + 8
  return mk

/-- Set markers wherever `a` and `b` differ. -/
def orDiff (mk a b : ByteArray) : ByteArray := Id.run do
  let mut mk := mk
  for i in [0:mk.size] do
    if a.get! i != b.get! i then
      mk := mk.set! i 1
  return mk

def countMarked (mk : ByteArray) : Nat := Id.run do
  let mut c := 0
  for i in [0:mk.size] do
    if mk.get! i != 0 then c := c + 1
  return c

def envelopesFor (file : String) : Array Envelope :=
  if file == "spl_token.so" then
    let a := splTransferInput 250000 1000000 5
    let b := splTransferInput 777 31337000 4242
    let c := splTransferInput 1 2 3
    #[{ label := "Transfer", calls := #[a, b, c], frozenProbe? := some (ixDataOffset a) },
      { label := "TransferChecked",
        calls := #[Trjitt.Decompile.SplToken.transferCheckedInput ByteArray.empty] }]
  else if file == "spl_token_2022.so" then
    let a := Trjitt.Decompile.Token2022.exampleInput true false 250000
    let b := Trjitt.Decompile.Token2022.exampleInput true false 777
    let p := Trjitt.Decompile.Token2022.exampleInput false false 250000
    let q := Trjitt.Decompile.Token2022.exampleInput false false 4242
    #[{ label := "TransferChecked+TransferFeeConfig", calls := #[a, b],
        frozenProbe? := some (ixDataOffset a) },
      { label := "TransferChecked", calls := #[p, q], frozenProbe? := some (ixDataOffset p) }]
  else
    let acc : SolanaAccountInput := {
      key := keyOf 0x33, owner := keyOf 0x44, lamports := 5000000,
      data := zeroByteArray 64, isSigner := true, isWritable := true }
    let mk (tail : UInt8) : ByteArray :=
      (serializeSolanaInput (keyOf 0x44) #[acc]
        (ByteArray.mk #[0xf8, 0xc6, 0x9e, 0x91, 0xe1, 0x75, 0x87, 0xc8, tail, 1, 2, 3, 4, 5, 6, 7])).1
    let a := mk 9
    #[{ label := "anchor-ix(swap discriminator, 1 account)", calls := #[a, mk 200],
        frozenProbe? := some (ixDataOffset a) }]

/-! ## 2. Measurements -/

def countBits (bs : BitSet) (n : Nat) : Nat := Id.run do
  let mut c := 0
  for i in [0:n] do
    if bs.test i then c := c + 1
  return c

/-- Live slots, block-ending slots and conditional branches among slots selected by `live`. -/
def shape (p : PackedIrProg) (live : Nat → Bool) : Nat × Nat × Nat := Id.run do
  let mut slots := 0
  let mut blocks := 0
  let mut conds := 0
  for pc in [0:p.numSlots] do
    if live pc then
      match p.getSlot pc with
      | .empty => pure ()
      | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _ =>
        slots := slots + 1; blocks := blocks + 1; conds := conds + 1
      | .ja _ | .callImm _ | .callReg _ | .callSyscall _ | .exit =>
        slots := slots + 1; blocks := blocks + 1
      | _ => slots := slots + 1
  return (slots, blocks, conds)

def pct (part whole : Nat) : String :=
  if whole == 0 then "-" else fixed1 (part * 100) whole ++ "%"

def usOf (ns : Nat) : String := fixed3 ns 1000

/-- Best of `n` timings of `f`. -/
def bestOf {α : Type} (n : Nat) (f : Unit → α) (force : α → Nat) : IO (α × Nat) := do
  let (r0, t0) ← timed f force
  let mut best := t0
  let mut r := r0
  for _ in [1:n] do
    let (ri, ti) ← timed f force
    if ti < best then best := ti
    r := ri
  return (r, best)

structure Outcome where
  code  : ExitCode
  pc    : Nat
  cu    : Int64
  r0    : UInt64
  input : ByteArray
  stack : ByteArray
  heap  : ByteArray

def outcomeOf (r : StepOutcome) : Option Outcome :=
  match r with
  | .halt c s => some ⟨c, s.pc, s.cu, s.getReg 0, s.mem.input.data, s.mem.stack.data, s.mem.heap.data⟩
  | .cont _ => none

def sameOutcome (a b : Outcome) : Bool :=
  a.code == b.code && a.pc == b.pc && a.cu == b.cu && (a.code != .ok || a.r0 == b.r0) &&
  a.input == b.input && a.stack == b.stack && a.heap == b.heap

/-- Residual patch list and hot-pc bitmap for the GPU transpiler:
    `"TRJSPEC1"`, `numSlots:u32`, `entryPc:u32`, `prefixSteps:u32`, `patches:u32`,
    then `patches × (pc:u32, 8 raw sBPF bytes)`, then `numSlots` hot bytes. -/
def encodeSpec (base : PackedIrProg) (res : SpecResult) : ByteArray := Id.run do
  let u32le (v : Nat) : ByteArray :=
    ByteArray.mk #[v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]
  let mut patches := ByteArray.empty
  let mut n := 0
  for pc in [0:base.numSlots] do
    match res.prog.getSlot pc, base.getSlot pc with
    | .ja off, .jcc64Imm _ _ _ _ | .ja off, .jcc64Reg _ _ _ _
    | .ja off, .jcc32Imm _ _ _ _ | .ja off, .jcc32Reg _ _ _ _ =>
      let o := off.toUInt16
      patches := patches ++ u32le pc ++
        ByteArray.mk #[0x05, 0, o.toUInt8, (o >>> 8).toUInt8, 0, 0, 0, 0]
      n := n + 1
    | _, _ => pure ()
  let mut hot := zeroByteArray base.numSlots
  for pc in [0:base.numSlots] do
    if res.keep.test pc || res.path.test pc then hot := hot.set! pc 1
  return "TRJSPEC1".toUTF8 ++ u32le base.numSlots ++ u32le base.entryPc ++ u32le res.steps ++
    u32le n ++ patches ++ hot

def runEnvelope (file : String) (loaded : LoadedElf) (prog : VerifiedProgram) (ir0 : PackedIrProg)
    (env : Envelope) (dumpDir? : Option System.FilePath) (iters : Nat) : IO (Array String) := do
  let arch ← hostArch
  let cuLimit : Int64 := 1400000
  let fuel : Nat := 1400016
  let sys := nativeBuiltinHandler prog
  let tag := s!"{file}/{env.label}"
  let mut out : Array String := #[]
  -- Unknown bytes: lamports, bytes that differ between calls, bytes a call writes.
  let a := env.calls[0]!
  let mut mask := lamportsMask a
  for c in env.calls do
    if c.size != a.size then throw <| IO.userError s!"{tag}: calls of one envelope differ in length"
    mask := orDiff mask a c
    match outcomeOf (Trjitt.Sbpf.runFuel prog sys fuel (scenarioVm loaded prog c cuLimit)) with
    | some o => mask := orDiff mask c o.input
    | none => throw <| IO.userError s!"{tag}: reference run did not halt"
  progress s!"[slot-spec] {tag}: environment derived"
  let template := scenarioVm loaded prog a cuLimit
  let marks : Marks := {
    regs := zeroByteArray 16, stack := zeroByteArray template.mem.stack.data.size,
    heap := zeroByteArray template.mem.heap.data.size, input := mask }
  let senv : SlotEnv := { template, marks, maxSteps := 16384 }
  -- Specialize.
  -- As in the C-ABI path: reduce the landing set on the unmodified program first, so the
  -- optimizer keeps the same freedom on the residual as on the original.
  let irD := DirectEntries.specialize.run ir0
  let (res, specNs) ← bestOf 5 (fun _ => specialize senv irD) (fun r => r.steps + r.prog.slots.size)
  progress s!"[slot-spec] {tag}: specialized (certified={res.certified}, steps={res.steps})"
  if !res.certified then
    out := out.push s!"{tag}: NOT CERTIFIED (specialize returned the original program)"
    return out
  let entry := template.pc
  let genericReach := closureLoop ir0 (2 * ir0.numSlots + 2) (#[].push entry) (BitSet.empty ir0.numSlots)
  let (gSlots, gBlocks, gConds) := shape ir0 (fun pc => genericReach.test pc)
  let (rSlots, rBlocks, rConds) := shape res.prog (fun pc => res.keep.test pc || res.path.test pc)
  let (allSlots, allBlocks, _) := shape ir0 (fun _ => true)
  let mut decided := 0
  for pc in [0:ir0.numSlots] do
    match res.prog.getSlot pc, ir0.getSlot pc with
    | .ja _, .jcc64Imm _ _ _ _ | .ja _, .jcc64Reg _ _ _ _
    | .ja _, .jcc32Imm _ _ _ _ | .ja _, .jcc32Reg _ _ _ _ => decided := decided + 1
    | _, _ => pure ()
  out := out.push s!"{tag}: frozen input bytes {a.size - countMarked mask}/{a.size}, certified prefix {res.steps} steps, {decided} branches decided, specialize {usOf specNs} us, mode {if res.callxFree then "call-free (no run premise, native-ready)" else "indirect call kept (lands only at entry; native backend not used)"}"
  -- Why the prefix ended: the first operation the evaluator refuses to step.
  let stopWhy : String :=
    match replay ir0 res.steps senv.template senv.marks with
    | none => "unknown"
    | some (tk, _) =>
      match ir0.getSlot tk.pc with
      | .callSyscall h => s!"syscall {syscallName h} at pc {tk.pc}, call depth {tk.frames.size}"
      | .callReg _ => s!"indirect call at pc {tk.pc}, call depth {tk.frames.size}"
      | .exit => s!"exit at pc {tk.pc}, call depth {tk.frames.size}"
      | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _ =>
        s!"branch on per-call data at pc {tk.pc}, call depth {tk.frames.size}"
      | _ => s!"per-call address, callee-saved register or possible fault at pc {tk.pc}, call depth {tk.frames.size}"
  out := out.push s!"{tag}: prefix ends at {stopWhy}"
  out := out.push s!"{tag}: slots {allSlots} total, {gSlots} reachable generic, {rSlots} residual ({pct (gSlots - rSlots) gSlots} pruned); blocks {allBlocks} total, {gBlocks} generic, {rBlocks} residual ({pct (gBlocks - rBlocks) gBlocks} pruned); conditional branches {gConds} -> {rConds}"
  -- Re-certification for the other calls of the envelope (per-slot cost).
  if h : 1 < env.calls.size then
    let b := env.calls[1]
    let senvB : SlotEnv := { senv with template := scenarioVm loaded prog b cuLimit }
    let (ok, reNs) ← bestOf 5 (fun _ => recertify senvB irD res.prog res.keep res.steps res.callxFree)
      (fun r => if r then 1 else 2)
    out := out.push s!"{tag}: re-certify for a second frozen image: {if ok then "accepted" else "REJECTED"} in {usOf reNs} us"
  -- Parity in the reference semantics on every call of the envelope.
  let mut parity := true
  for c in env.calls do
    let st := scenarioVm loaded prog c cuLimit
    match outcomeOf (packedSemantics.runFuel ir0 sys fuel st),
          outcomeOf (packedSemantics.runFuel res.prog sys fuel st) with
    | some o, some r =>
      if !sameOutcome o r then
        parity := false
        out := out.push s!"{tag}: PARITY FAILURE in PackedIr semantics (orig exit={repr o.code} cu={o.cu} pc={o.pc}; residual exit={repr r.code} cu={r.cu} pc={r.pc})"
      else
        out := out.push s!"{tag}: call parity exit={repr o.code} CU used={(cuLimit - o.cu).toInt} r0={o.r0}"
    | _, _ => parity := false; out := out.push s!"{tag}: run did not halt"
  -- Out-of-compute boundary parity: every budget below the full cost must stop identically.
  let st0 := scenarioVm loaded prog a cuLimit
  match outcomeOf (packedSemantics.runFuel ir0 sys fuel st0) with
  | some full =>
    let used := (cuLimit - full.cu).toInt.toNat
    let mut oocOk := true
    let mut tested := 0
    for budget in [0:used + 2] do
      if budget % 7 == 0 || budget + 3 ≥ used then
        let st := { st0 with cu := Int64.ofNat budget }
        match outcomeOf (packedSemantics.runFuel ir0 sys fuel st),
              outcomeOf (packedSemantics.runFuel res.prog sys fuel st) with
        | some o, some r => tested := tested + 1; if !sameOutcome o r then oocOk := false
        | _, _ => oocOk := false
    out := out.push s!"{tag}: out-of-compute boundary parity over {tested} budgets in [0, {used + 1}]: {if oocOk then "identical" else "MISMATCH"}"
    if !oocOk then parity := false
  | none => pure ()
  -- Control: a state that violates the environment must be distinguishable.
  match env.frozenProbe? with
  | some off =>
    let bad := a.set! off (a.get! off ^^^ 0x40)
    let st := scenarioVm loaded prog bad cuLimit
    match outcomeOf (packedSemantics.runFuel ir0 sys fuel st),
          outcomeOf (packedSemantics.runFuel res.prog sys fuel st) with
    | some o, some r =>
      out := out.push s!"{tag}: control (frozen byte {off} flipped, environment violated): original and residual {if sameOutcome o r then "AGREE (byte was not specialized on)" else "differ, as they must"}"
    | _, _ => out := out.push s!"{tag}: control run did not halt"
  | none => pure ()
  progress s!"[slot-spec] {tag}: semantic parity done"
  -- Native code. A residual that keeps an indirect call lands calls only at the entry; the
  -- native backend needs the standard landing set, so that mode stays in the IR semantics.
  let fullPass := FusedPipeline.optimizePackedFusedFull
  match (if res.callxFree then hostCompiler arch else none) with
  | none => out := out.push s!"{tag}: native code not generated ({if res.callxFree then "no native backend on this host" else "residual keeps an indirect call"})"
  | some (bName, compile) =>
    let compileFull (p : PackedIrProg) : ByteArray :=
      let o := fullPass.run p
      compile o (buildMachPlan o (buildCfgSummary o))
    let (codeO, cNsO) ← bestOf 3 (fun _ => compileFull ir0) (·.size)
    let (codeR, cNsR) ← bestOf 3 (fun _ => compileFull res.prog) (·.size)
    progress s!"[slot-spec] {tag}: native compiled"
    out := out.push s!"{tag}: native {bName} code {codeO.size} -> {codeR.size} bytes ({pct (codeO.size - codeR.size) codeO.size} smaller), compile {msOf cNsO} -> {msOf cNsR} ms"
    let mut nativeOk := true
    let mut refOk := true
    for c in env.calls do
      let st := scenarioVm loaded prog c cuLimit
      match outcomeOf (Trjitt.Sbpf.runFuel prog sys fuel st) with
      | none => nativeOk := false
      | some ref =>
        let rO ← execNativeSvmFull codeO 0 st.regs st.cu st.mem.rodata.data st.mem.rodata.vaddr
          st.mem.stack.data st.mem.heap.data st.mem.input.data true 1
        let rR ← execNativeSvmFull codeR 0 st.regs st.cu st.mem.rodata.data st.mem.rodata.vaddr
          st.mem.stack.data st.mem.heap.data st.mem.input.data true 1
        -- The residual must match the original native code exactly.
        if rR.exitCode != rO.exitCode || rR.cuLeft != rO.cuLeft || rR.regs[0]! != rO.regs[0]! ||
           rR.input != rO.input || rR.stack != rO.stack || rR.heap != rO.heap then
          nativeOk := false
          out := out.push s!"{tag}: native residual differs from native original (exit {rR.exitCode} vs {rO.exitCode}, cu {rR.cuLeft} vs {rO.cuLeft}, r0 {rR.regs[0]!} vs {rO.regs[0]!}, input {rR.input == rO.input}, stack {rR.stack == rO.stack}, heap {rR.heap == rO.heap})"
        -- Both are also compared with the reference interpreter.
        if rO.exitCode != ref.code.toUInt32 || rO.cuLeft != ref.cu ||
           (ref.code == .ok && rO.regs[0]! != ref.r0) || rO.input != ref.input ||
           rO.stack != ref.stack || rO.heap != ref.heap then
          refOk := false
          out := out.push s!"{tag}: note: native ORIGINAL differs from the reference interpreter (exit {rO.exitCode} vs {ref.code.toUInt32}, cu {rO.cuLeft} vs {ref.cu}, r0 {rO.regs[0]!} vs {ref.r0}, input {rO.input == ref.input}, stack {rO.stack == ref.stack}, heap {rO.heap == ref.heap}); not caused by specialization"
    if !nativeOk then
      -- Attribute the native difference: landing set alone, or residual slots alone.
      let st := scenarioVm loaded prog a cuLimit
      let run (code : ByteArray) := execNativeSvmFull code 0 st.regs st.cu st.mem.rodata.data
        st.mem.rodata.vaddr st.mem.stack.data st.mem.heap.data st.mem.input.data true 1
      let rO ← run codeO
      let rL ← run (compileFull (baseOf ir0 st.pc))
      let rS ← run (compileFull { res.prog with leaders := ir0.leaders })
      let rQ ← run (compile res.prog (buildMachPlan res.prog (buildCfgSummary res.prog)))
      out := out.push s!"{tag}: diagnosis: landing-set-only variant cu {rL.cuLeft} (original {rO.cuLeft}); residual-slots-with-original-landing-set cu {rS.cuLeft}; residual without optimizer passes cu {rQ.cuLeft}"
    out := out.push s!"{tag}: native residual vs native original on {env.calls.size} call(s): {if nativeOk then "identical exit, CU, r0, input, stack, heap" else "FAIL"}; native original vs reference interpreter: {if refOk then "identical" else "differs (see note)"}"
    if !nativeOk then parity := false
    let st := scenarioVm loaded prog a cuLimit
    let mut bestO := 0
    let mut bestR := 0
    for round in [0:5] do
      let tO ← execNativeSvm codeO 0 st.regs st.cu st.mem.rodata.data st.mem.rodata.vaddr
        st.mem.stack.data st.mem.heap.data st.mem.input.data true iters
      let tR ← execNativeSvm codeR 0 st.regs st.cu st.mem.rodata.data st.mem.rodata.vaddr
        st.mem.stack.data st.mem.heap.data st.mem.input.data true iters
      if round == 0 || tO.elapsedNs.toNat < bestO then bestO := tO.elapsedNs.toNat
      if round == 0 || tR.elapsedNs.toNat < bestR then bestR := tR.elapsedNs.toNat
    out := out.push s!"{tag}: native exec {fixed3 bestO (iters * 1000)} -> {fixed3 bestR (iters * 1000)} us/call (best of 5 x {iters}, interleaved)"
  match dumpDir? with
  | some dir =>
    let path := dir / s!"{file}.{env.label.replace " " "_" |>.replace "/" "_"}.trjspec"
    IO.FS.writeBinFile path (encodeSpec ir0 res)
    for (c, i) in env.calls.zipIdx do
      IO.FS.writeBinFile (dir / s!"{file}.{env.label.replace " " "_" |>.replace "/" "_"}.input{i}.bin") c
    out := out.push s!"{tag}: wrote {path}"
  | none => pure ()
  out := out.push s!"{tag}: {if parity then "PARITY PASS" else "PARITY FAIL"}"
  return out

def main (args : List String) : IO UInt32 := do
  let rec parse (as : List String) (dir : String) (only : List String) (dump : Option String)
      (iters : Nat) : String × List String × Option String × Nat :=
    match as with
    | "--dir" :: d :: tl => parse tl d only dump iters
    | "--only" :: f :: tl => parse tl dir (f :: only) dump iters
    | "--dump" :: d :: tl => parse tl dir only (some d) iters
    | "--iters" :: n :: tl => parse tl dir only dump (n.toNat?.getD iters)
    | _ :: tl => parse tl dir only dump iters
    | [] => (dir, only, dump, iters)
  let (dir, only, dump, iters) := parse args "corpus/mainnet" [] none 2000
  let entries ← System.FilePath.readDir dir
  let files := (entries.filter fun e => e.fileName.endsWith ".so" &&
      (only.isEmpty || only.contains e.fileName)).qsort (fun a b => a.fileName < b.fileName)
  let mut failures : UInt32 := 0
  for e in files do
    let elf ← IO.FS.readBinFile e.path
    match parseElf elf with
    | .error err => IO.println s!"{e.fileName}: parseElf failed: {repr err}"; failures := failures + 1
    | .ok loaded =>
      match verifyProgram loaded.version loaded.text loaded.entryPc with
      | .error err => IO.println s!"{e.fileName}: verify failed: {repr err}"; failures := failures + 1
      | .ok prog =>
        let ir0 := liftVerifiedProgramWithRaw prog loaded.text
        for env in envelopesFor e.fileName do
          try
            let lines ← runEnvelope e.fileName loaded prog ir0 env (dump.map System.FilePath.mk) iters
            for l in lines do
              IO.println s!"- {l}"
              if (l.splitOn "FAIL").length > 1 || (l.splitOn "MISMATCH").length > 1 ||
                 (l.splitOn "NOT CERTIFIED").length > 1 then
                failures := failures + 1
          catch err =>
            IO.println s!"- {e.fileName}/{env.label}: ERROR {err}"
            failures := failures + 1
  return failures

end Trjitt.SlotSpecBench
