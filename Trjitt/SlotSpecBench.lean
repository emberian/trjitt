import Trjitt.MainnetBench
import Trjitt.Decompile.Replay
import Trjitt.Decompile.CheckedToken
import Trjitt.Ir.SlotSpecialize
import Trjitt.SlotSpecEnvelope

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

`--recorded <program.so> <file.env>...` runs recorded mainnet calls instead (`Trjitt.SlotSpecEnvelope`).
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
      { label := "TransferChecked", calls := #[p, q], frozenProbe? := some (ixDataOffset p) },
      { label := "TransferChecked+TransferHook",
        calls := #[Trjitt.Decompile.Token2022.exampleInput false false 250000 true,
                   Trjitt.Decompile.Token2022.exampleInput false false 777 true] }]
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

/-- Syscall configuration of the reference and native handlers used by this driver. -/
def benchCfg (prog : VerifiedProgram) : SyscallCfg :=
  let rent := ByteArray.mk #[0x98, 0x0d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40, 0x32]
  let clock := ByteArray.mk #[1] ++ zeroByteArray 39
  { SyscallCfg.ofProgram prog with sysvars := [(SYSVAR_RENT_ID, rent), (SYSVAR_CLOCK_ID, clock)] }

/-- Where the paths of a prefix end, as a histogram over the operation at each leaf. -/
def leafSummary (p : PackedIrProg) (leaves : Array Nat) : String := Id.run do
  let mut kinds : Array (String × Nat) := #[]
  for pc in leaves do
    let k : String :=
      if pc ≥ p.numSlots then "out of range"
      else match p.getSlot pc with
        | .callSyscall h => s!"syscall {syscallName h}"
        | .callReg _ => "indirect call"
        | .exit => "program exit"
        | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _ =>
          "branch on per-call data"
        | .ldx _ _ _ _ | .stx _ _ _ _ | .stImm _ _ _ _ => "per-call address or fault"
        | _ => "possible fault or budget"
    match kinds.findIdx? (·.1 == k) with
    | some i => kinds := kinds.modify i (fun (n, c) => (n, c + 1))
    | none => kinds := kinds.push (k, 1)
  let sorted := kinds.qsort (fun x y => x.2 > y.2)
  return ", ".intercalate (sorted.toList.map fun (k, c) => s!"{c}× {k}")

def countCpiSlots (p : PackedIrProg) (live : Nat → Bool) : Nat := Id.run do
  let mut c := 0
  for pc in [0:p.numSlots] do
    if live pc then
      match p.getSlot pc with
      | .callSyscall h => if isCpiHash h then c := c + 1
      | _ => pure ()
  return c

/-- Snapshot for the GPU and host resume paths:
    `"TRJRSM01"`, `numSlots:u32`, `resumePc:u32`, `skippedSteps:u32`, `residualPrefix:u32`,
    11 × `u64` registers, `stackLen:u32`, stack bytes, `heapLen:u32`, heap bytes,
    `numSlots` hot bytes (slots the residual can execute). -/
def encodeResume (rs : ResumeSpec) : ByteArray := Id.run do
  let u32le (v : Nat) : ByteArray :=
    ByteArray.mk #[v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]
  let n := rs.spec.prog.numSlots
  let mut regs := ByteArray.empty
  for i in [0:11] do
    regs := regs ++ u64le (rs.state.regs[i]!)
  let mut hot := zeroByteArray n
  for pc in [0:n] do
    if rs.spec.keep.test pc || rs.spec.path.test pc then hot := hot.set! pc 1
  return "TRJRSM01".toUTF8 ++ u32le n ++ u32le rs.state.pc ++ u32le rs.steps ++ u32le rs.spec.steps ++
    regs ++ u32le rs.state.mem.stack.data.size ++ rs.state.mem.stack.data ++
    u32le rs.state.mem.heap.data.size ++ rs.state.mem.heap.data ++ hot

def runEnvelope (file : String) (loaded : LoadedElf) (prog : VerifiedProgram) (ir0 : PackedIrProg)
    (env : Envelope) (dumpDir? : Option System.FilePath) (iters : Nat) (forks : Nat := 1024) :
    IO (Array String) := do
  let arch ← hostArch
  let cuLimit : Int64 := 1400000
  let fuel : Nat := 1400016
  let cfg := benchCfg prog
  let sys := slotHandler cfg
  let M := builtinModel cfg
  let far : UInt32 → Bool := fun _ => false
  let tag := s!"{file}/{env.label}"
  let mut out : Array String := #[]
  let mut ok := true
  -- Unknown bytes: lamports, bytes that differ between calls, bytes a call writes.
  let a := env.calls[0]!
  let mut mask := lamportsMask a
  for c in env.calls do
    if c.size != a.size then throw <| IO.userError s!"{tag}: calls of one envelope differ in length"
    mask := orDiff mask a c
    match outcomeOf (Trjitt.Sbpf.runFuel prog sys fuel (scenarioVm loaded prog c cuLimit)) with
    | some o => mask := orDiff mask c o.input
    | none => throw <| IO.userError s!"{tag}: reference run did not halt"
  let template := scenarioVm loaded prog a cuLimit
  let marks : Marks := {
    regs := zeroByteArray 16, stack := zeroByteArray template.mem.stack.data.size,
    heap := zeroByteArray template.mem.heap.data.size, input := mask }
  let senv : SlotEnv := { template, marks, maxSteps := 200000, maxForks := forks }
  let senv1 : SlotEnv := { senv with maxForks := 0 }
  let irD := DirectEntries.specialize.run ir0
  let entry := template.pc
  let genericReach := closureLoop far ir0 (2 * ir0.numSlots + 2) (#[].push entry) (BitSet.empty ir0.numSlots)
  let (gSlots, gBlocks, _) := shape ir0 (fun pc => genericReach.test pc)
  let gCpi := countCpiSlots ir0 (fun pc => genericReach.test pc)
  out := out.push s!"{tag}: frozen input bytes {a.size - countMarked mask}/{a.size}; generic cone {gSlots} slots, {gBlocks} blocks, {gCpi} CPI call sites"
  -- Before: no syscall model (the prefix stops at the first syscall).
  let res0 := specialize SysModel.stop senv1 irD
  let (s0, _, _) := shape res0.prog (fun pc => res0.keep.test pc || res0.path.test pc)
  out := out.push s!"{tag}: pass 1 (no syscall model, one path): prefix {res0.steps} steps, residual {s0} slots ({pct (gSlots - s0) gSlots} pruned), ends at {leafSummary irD res0.leaves}"
  let res1 := specialize M senv1 irD
  let (s1, _, _) := shape res1.prog (fun pc => res1.keep.test pc || res1.path.test pc)
  out := out.push s!"{tag}: + syscall model (one path): prefix {res1.steps} steps, residual {s1} slots ({pct (gSlots - s1) gSlots} pruned), CPI call sites {countCpiSlots res1.prog (fun pc => res1.keep.test pc || res1.path.test pc)}, ends at {leafSummary irD res1.leaves}"
  -- After: builtin syscall model.
  let (res, specNs) ← bestOf 3 (fun _ => specialize M senv irD) (fun r => r.steps + r.prog.slots.size)
  progress s!"[slot-spec] {tag}: specialized (certified={res.certified}, steps={res.steps})"
  if !res.certified then
    out := out.push s!"{tag}: NOT CERTIFIED (specialize returned the original program)"
    return out
  let live (r : SpecResult) (pc : Nat) : Bool := r.keep.test pc || r.path.test pc
  let (rSlots, rBlocks, _) := shape res.prog (live res)
  out := out.push s!"{tag}: + forking (up to {forks} forks): {res.forks} forks, {res.joins} merges, {res.leaves.size} leaves, {res.steps} steps, residual {rSlots} slots ({pct (gSlots - rSlots) gSlots} pruned), {rBlocks} blocks; specialize {usOf specNs} us; mode {if res.callxFree then "call-free" else "indirect call kept"}; leaves: {leafSummary irD res.leaves}"
  out := out.push s!"{tag}: facts: cpiFree={res.use.cpiFree} syscallFree={res.use.syscallFree} callees {if res.use.openCpi then "open" else toString res.use.callees.size} CPI call sites {gCpi} -> {countCpiSlots res.prog (live res)}; live syscalls: {", ".intercalate (res.use.hashes.toList.map syscallName)}"
  -- Snapshot resume.
  let (rs, rsNs) ← bestOf 3 (fun _ => specializeResume M senv irD) (fun r => r.steps + r.spec.prog.slots.size)
  let (qSlots, qBlocks, _) := shape rs.spec.prog (live rs.spec)
  out := out.push s!"{tag}: snapshot resume: ok={rs.ok}, skip {rs.steps} clean steps, enter at pc {rs.state.pc}, then {rs.spec.steps} steps over {rs.spec.leaves.size} paths, residual {qSlots} slots ({pct (gSlots - qSlots) gSlots} pruned), {qBlocks} blocks; build {usOf rsNs} us"
  if h : 1 < env.calls.size then
    let b := env.calls[1]
    let senvB : SlotEnv := { senv with template := scenarioVm loaded prog b cuLimit }
    let (okA, reNs) ← bestOf 5 (fun _ => recertify M senvB irD res)
      (fun r => if r then 1 else 2)
    let (okR, rrNs) ← bestOf 5 (fun _ => recertifyResume M senvB irD rs)
      (fun r => match r with | some t => t.pc + 1 | none => 0)
    out := out.push s!"{tag}: re-certify for a second frozen image: residual {if okA then "accepted" else "REJECTED"} in {usOf reNs} us; resume snapshot {if okR.isSome then "accepted" else "REJECTED"} in {usOf rrNs} us"
  -- Parity in the reference semantics on every call of the envelope.
  for c in env.calls do
    let st := scenarioVm loaded prog c cuLimit
    match outcomeOf (packedSemantics.runFuel ir0 sys fuel st),
          outcomeOf (packedSemantics.runFuel res.prog sys fuel st) with
    | some o, some r =>
      if !sameOutcome o r then
        ok := false
        out := out.push s!"{tag}: PARITY FAILURE residual (orig exit={repr o.code} cu={o.cu} pc={o.pc}; residual exit={repr r.code} cu={r.cu} pc={r.pc})"
      if rs.ok then
        match outcomeOf (packedSemantics.runFuel rs.spec.prog sys fuel (resumeState st rs.state rs.steps)) with
        | some q =>
          if !sameOutcome o q then
            ok := false
            out := out.push s!"{tag}: PARITY FAILURE resume (orig exit={repr o.code} cu={o.cu} pc={o.pc}; resume exit={repr q.code} cu={q.cu} pc={q.pc})"
        | none => ok := false
      out := out.push s!"{tag}: call exit={repr o.code} CU used={(cuLimit - o.cu).toInt} r0={o.r0}"
    | _, _ => ok := false; out := out.push s!"{tag}: run did not halt"
  -- Compute-budget boundary parity.
  let st0 := scenarioVm loaded prog a cuLimit
  match outcomeOf (packedSemantics.runFuel ir0 sys fuel st0) with
  | some full =>
    let used := (cuLimit - full.cu).toInt.toNat
    let mut oocOk := true
    let mut tested := 0
    let mut testedR := 0
    for budget in [0:used + 2] do
      if budget % 13 == 0 || budget + 3 ≥ used || (budget ≤ rs.steps + 2 && budget + 2 ≥ rs.steps) then
        let st := { st0 with cu := Int64.ofNat budget }
        match outcomeOf (packedSemantics.runFuel ir0 sys fuel st) with
        | some o =>
          match outcomeOf (packedSemantics.runFuel res.prog sys fuel st) with
          | some r => tested := tested + 1; if !sameOutcome o r then oocOk := false
          | none => oocOk := false
          if rs.ok && budget ≥ rs.steps then
            match outcomeOf (packedSemantics.runFuel rs.spec.prog sys fuel (resumeState st rs.state rs.steps)) with
            | some q => testedR := testedR + 1; if !sameOutcome o q then oocOk := false
            | none => oocOk := false
        | none => oocOk := false
    out := out.push s!"{tag}: compute-budget boundary parity: residual over {tested} budgets in [0, {used + 1}], resume over {testedR} budgets in [{rs.steps}, {used + 1}]: {if oocOk then "identical" else "MISMATCH"}"
    if !oocOk then ok := false
  | none => pure ()
  -- Control: a state that violates the environment must be distinguishable.
  match env.frozenProbe? with
  | some off =>
    let bad := a.set! off (a.get! off ^^^ 0x40)
    let st := scenarioVm loaded prog bad cuLimit
    match outcomeOf (packedSemantics.runFuel ir0 sys fuel st),
          outcomeOf (packedSemantics.runFuel res.prog sys fuel st) with
    | some o, some r =>
      out := out.push s!"{tag}: control (frozen byte {off} flipped): original and residual {if sameOutcome o r then "agree (byte not specialized on)" else "differ, as they must"}"
    | _, _ => out := out.push s!"{tag}: control run did not halt"
  | none => pure ()
  progress s!"[slot-spec] {tag}: semantic parity done"
  -- Native code.
  let fullPass := FusedPipeline.optimizePackedFusedFull
  match hostCompiler arch with
  | none => out := out.push s!"{tag}: no native backend on this host"
  | some (bName, compile) =>
    let compileFull (p : PackedIrProg) : ByteArray :=
      let o := fullPass.run p
      compile o (buildMachPlan o (buildCfgSummary o))
    let (codeO, cNsO) ← bestOf 3 (fun _ => compileFull ir0) (·.size)
    let run (code : ByteArray) (st : VmState) (n : Nat) := execNativeSvmFull code 0 st.regs st.cu
      st.mem.rodata.data st.mem.rodata.vaddr st.mem.stack.data st.mem.heap.data st.mem.input.data true n
    let time (code : ByteArray) (st : VmState) := execNativeSvm code 0 st.regs st.cu
      st.mem.rodata.data st.mem.rodata.vaddr st.mem.stack.data st.mem.heap.data st.mem.input.data true iters
    let mut variants : Array (String × ByteArray × Bool) := #[]
    if res.certified then
      let (codeA, cNsA) ← bestOf 3 (fun _ => compileFull res.prog) (·.size)
      out := out.push s!"{tag}: native {bName} residual: code {codeO.size} -> {codeA.size} bytes, compile {msOf cNsO} -> {msOf cNsA} ms"
      variants := variants.push ("residual", codeA, false)
    if rs.ok then
      let (codeR, cNsR) ← bestOf 3 (fun _ => compileFull rs.spec.prog) (·.size)
      out := out.push s!"{tag}: native {bName} resume: code {codeO.size} -> {codeR.size} bytes, compile {msOf cNsO} -> {msOf cNsR} ms"
      variants := variants.push ("resume", codeR, true)
    if variants.isEmpty then
      out := out.push s!"{tag}: native code not generated (not certified)"
    progress s!"[slot-spec] {tag}: native compiled"
    for (vname, code, isResume) in variants do
      let mut nativeOk := true
      for c in env.calls do
        let st := scenarioVm loaded prog c cuLimit
        let stV := if isResume then resumeState st rs.state rs.steps else st
        let rO ← run codeO st 1
        let rV ← run code stV 1
        if rV.exitCode != rO.exitCode || rV.cuLeft != rO.cuLeft || rV.regs[0]! != rO.regs[0]! ||
           rV.input != rO.input || rV.stack != rO.stack || rV.heap != rO.heap then
          nativeOk := false
          out := out.push s!"{tag}: native {vname} differs from native original (exit {rV.exitCode} vs {rO.exitCode}, cu {rV.cuLeft} vs {rO.cuLeft}, r0 {rV.regs[0]!} vs {rO.regs[0]!}, input {rV.input == rO.input}, stack {rV.stack == rO.stack}, heap {rV.heap == rO.heap})"
      let st := scenarioVm loaded prog a cuLimit
      let stV := if isResume then resumeState st rs.state rs.steps else st
      let mut bestO := 0
      let mut bestV := 0
      for round in [0:5] do
        let tO ← time codeO st
        let tV ← time code stV
        if round == 0 || tO.elapsedNs.toNat < bestO then bestO := tO.elapsedNs.toNat
        if round == 0 || tV.elapsedNs.toNat < bestV then bestV := tV.elapsedNs.toNat
      out := out.push s!"{tag}: native {vname} vs original on {env.calls.size} call(s): {if nativeOk then "identical exit, CU, r0, input, stack, heap" else "FAIL"}; exec {fixed3 bestO (iters * 1000)} -> {fixed3 bestV (iters * 1000)} us/call (harness-dominated, best of 5 x {iters})"
      if !nativeOk then ok := false
  match dumpDir? with
  | some dir =>
    let base := s!"{file}.{env.label.replace " " "_" |>.replace "/" "_"}"
    IO.FS.writeBinFile (dir / s!"{base}.trjspec") (encodeSpec ir0 res)
    if rs.ok then IO.FS.writeBinFile (dir / s!"{base}.trjresume") (encodeResume rs)
    for (c, i) in env.calls.zipIdx do
      IO.FS.writeBinFile (dir / s!"{base}.input{i}.bin") c
    out := out.push s!"{tag}: wrote {dir / base}.trjspec{if rs.ok then " and .trjresume" else ""}"
  | none => pure ()
  out := out.push s!"{tag}: {if ok then "PARITY PASS" else "PARITY FAIL"}"
  return out

def main (args : List String) : IO UInt32 := do
  if let "--recorded" :: elf :: files := args then
    return ← Trjitt.SlotSpecEnvelope.report elf files 200000 16384
  let rec parse (as : List String) (dir : String) (only : List String) (dump : Option String)
      (iters forks : Nat) : String × List String × Option String × Nat × Nat :=
    match as with
    | "--dir" :: d :: tl => parse tl d only dump iters forks
    | "--only" :: f :: tl => parse tl dir (f :: only) dump iters forks
    | "--dump" :: d :: tl => parse tl dir only (some d) iters forks
    | "--iters" :: n :: tl => parse tl dir only dump (n.toNat?.getD iters) forks
    | "--forks" :: n :: tl => parse tl dir only dump iters (n.toNat?.getD forks)
    | _ :: tl => parse tl dir only dump iters forks
    | [] => (dir, only, dump, iters, forks)
  let (dir, only, dump, iters, forks) := parse args "corpus/mainnet" [] none 2000 1024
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
            let lines ← runEnvelope e.fileName loaded prog ir0 env (dump.map System.FilePath.mk) iters forks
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
