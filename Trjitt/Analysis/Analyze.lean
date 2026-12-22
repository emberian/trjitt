import Trjitt.Analysis.MemCalls

/-!
# Path-sensitive abstract interpreter (`Trjitt.Analysis`)

`astep` executes one sBPF instruction on an abstract state. A value is either fixed by the
entry precondition (unmarked: every concrete state has the template's value) or unknown
(marked). The step is refused (`stuck`) when the instruction's memory address, call target or
fault behaviour depends on an unknown value, and at a host call outside the modeled set
(`sysKind`: `abort`, `sol_panic_`, the logging calls, and the memory calls `sol_memcpy_`,
`sol_memmove_`, `sol_memset_`, `sol_memcmp_`). A conditional branch on an unknown value forks.

`explore` follows every path from the entry state to a top-level `exit` or a host call that
never returns, accumulating
* a compute-unit bound for the most expensive path (one unit per instruction plus the declared
  cost of each modeled host call),
* the set of input bytes any path may read (host calls included),
* the set of input bytes any path may write (host calls included), and
* the number of host-call nodes on the explored paths.

It answers only when no path is stuck. Its soundness is `Trjitt.Analysis.explore_trace`.
-/

namespace Trjitt.Analysis

open Trjitt.Sbpf Trjitt.Ir.SlotSpec

/-- Sign-extended 16-bit memory displacement, as `stepInsn` computes it. -/
@[inline] def sextOff (off : Int16) : UInt64 := Int64.toUInt64 (Int64.ofInt off.toInt)

/-! ## Memory accesses -/

/-- One located memory access: region, host offset and width. -/
structure Access where
  store : Bool
  rid   : MemRegionId
  off   : Nat
  w     : MemWidth
  deriving Inhabited

def accessInsn (cfg : AgaveConfig) (st : VmState) : Insn → Option Access
  | .ldx w _ src off =>
    (locate cfg st.mem w.bytes (st.getReg src + sextOff off)).map fun p => ⟨false, p.1, p.2, w⟩
  | .stx w dst _ off =>
    (locate cfg st.mem w.bytes (st.getReg dst + sextOff off)).map fun p => ⟨true, p.1, p.2, w⟩
  | .stImm w dst off _ =>
    (locate cfg st.mem w.bytes (st.getReg dst + sextOff off)).map fun p => ⟨true, p.1, p.2, w⟩
  | _ => none

/-- The memory access the instruction at `st.pc` performs in state `st`, if it is a located
    load or store. -/
def accessOf (prog : VerifiedProgram) (st : VmState) : Option Access :=
  if st.pc ≥ prog.numSlots then none
  else
    match prog.insns[st.pc]! with
    | none => none
    | some insn => accessInsn prog.cfg st insn

def isSyscallAt (prog : VerifiedProgram) (pc : Nat) : Bool :=
  match prog.insns[pc]! with
  | some (.callSyscall _) => true
  | _ => false

/-! ## Modeled host calls -/

/-- Host calls the analysis follows. -/
inductive SysKind where
  | abort      -- `abort`: never returns
  | panic      -- `sol_panic_(file, len, line, col)`: never returns
  | logMsg     -- `sol_log_(ptr, len)`
  | logFixed   -- `sol_log_64_`, `sol_log_compute_units_`
  | logPubkey  -- `sol_log_pubkey(ptr)`
  | memcpy     -- `sol_memcpy_(dst, src, n)`
  | memmove    -- `sol_memmove_(dst, src, n)`
  | memset     -- `sol_memset_(dst, byte, n)`
  | memcmp     -- `sol_memcmp_(a, b, n, result)`
  deriving Repr, BEq, DecidableEq, Inhabited

def sysKind (h : UInt32) : Option SysKind :=
  if h == Trjitt.SvmSyscalls.SYS_ABORT then some .abort
  else if h == Trjitt.SvmSyscalls.SYS_SOL_PANIC then some .panic
  else if h == Trjitt.SvmSyscalls.SYS_SOL_LOG then some .logMsg
  else if h == Trjitt.SvmSyscalls.SYS_SOL_LOG_64 ||
          h == Trjitt.SvmSyscalls.SYS_SOL_LOG_COMPUTE_UNITS then some .logFixed
  else if h == Trjitt.SvmSyscalls.SYS_SOL_LOG_PUBKEY then some .logPubkey
  else if h == Trjitt.SvmSyscalls.SYS_SOL_MEMCPY then some .memcpy
  else if h == Trjitt.SvmSyscalls.SYS_SOL_MEMMOVE then some .memmove
  else if h == Trjitt.SvmSyscalls.SYS_SOL_MEMSET then some .memset
  else if h == Trjitt.SvmSyscalls.SYS_SOL_MEMCMP then some .memcmp
  else none

def SysKind.halts : SysKind → Bool
  | .abort | .panic => true
  | _ => false

/-- The memory calls: they read and write guest memory over ranges given by their arguments. -/
def SysKind.isMem : SysKind → Bool
  | .memcpy | .memmove | .memset | .memcmp => true
  | _ => false

/-- Whether the call takes a pointer in `r4` (the result of `sol_memcmp_`). -/
def SysKind.resultInR4 : SysKind → Bool
  | .memcmp => true
  | _ => false

/-- Whether the (non-memory) call reads guest memory at `r1`. -/
def SysKind.reads : SysKind → Bool
  | .panic | .logMsg | .logPubkey => true
  | _ => false

/-- Whether the length of that read is `r2`. -/
def SysKind.lenInR2 : SysKind → Bool
  | .panic | .logMsg => true
  | _ => false

/-- Number of guest bytes at `r1` the call reads. -/
def sysReadLen (k : SysKind) (st : VmState) : UInt64 :=
  match k with
  | .panic | .logMsg => st.getReg 2
  | .logPubkey => 32
  | _ => 0

/-- Upper bound on the compute units the call itself charges when it returns. -/
def sysCost (k : SysKind) (st : VmState) : Nat :=
  match k with
  | .logMsg => max (st.getReg 2).toNat 100
  | .logFixed | .logPubkey => 100
  | .memcpy | .memmove | .memset | .memcmp =>
    (Trjitt.SvmSyscalls.memOpCuCost (st.getReg 3)).toNat
  | _ => 0

/-- Input ranges `(offset, length)` the modeled host call at `st.pc` reads. A range is where
    the syscall slice translation (`resolveReadSlice`) places the read in the input region. -/
def sysReadOf (prog : VerifiedProgram) (st : VmState) : List (Nat × Nat) :=
  if st.pc ≥ prog.numSlots then []
  else
    match prog.insns[st.pc]! with
    | some (.callSyscall h) =>
      match sysKind h with
      | some k =>
        if k.isMem then
          memReadsOf prog.cfg h (st.getReg 1) (st.getReg 2) (st.getReg 3) st.mem
        else if k.reads then
          (inputReadAt prog.cfg st.mem (st.getReg 1) (sysReadLen k st)).toList
        else []
      | none => []
    | _ => []

/-- Input range `(offset, length)` the memory call at `st.pc` may write, if any. -/
def sysWriteOf (prog : VerifiedProgram) (st : VmState) : Option (Nat × Nat) :=
  if st.pc ≥ prog.numSlots then none
  else
    match prog.insns[st.pc]! with
    | some (.callSyscall h) =>
      match sysKind h with
      | some k =>
        if k.isMem then memWriteOf prog.cfg h (st.getReg 1) (st.getReg 3) (st.getReg 4) st.mem
        else none
      | none => none
    | _ => none

/-- Input range `(offset, length)` the instruction at `st.pc` may write: its located store, or
    the destination of its memory call. -/
def writeOf (prog : VerifiedProgram) (st : VmState) : Option (Nat × Nat) :=
  match accessOf prog st with
  | some ⟨true, .input, o, w⟩ => some (o, w.bytes.toNat)
  | _ => sysWriteOf prog st

/-- What the theorems assume of the host's syscall handler, for the modeled calls only:
* `abort` and `sol_panic_` never return;
* a modeled call never halts the program with `ExitCode.ok`;
* a logging call that returns has set `r0 := 0`, charged at most its declared cost, and changed
  nothing else;
* the outcome of `abort`, `sol_panic_` or a logging call does not depend on input bytes outside
  the bytes at `r1` it reads (`inputReadAt`: where the syscall slice translation places the
  read in the input region);
* on the memory calls the handler is the reference handler
  `solanaBuiltinSyscallHandler (SyscallCfg.ofProgram prog)`.
Nothing is assumed about any other syscall: the analysis refuses a path that reaches one. -/
structure SysContract (prog : VerifiedProgram) (sys : SyscallHandler) : Prop where
  halts : ∀ h k st, sysKind h = some k → k.halts = true → ∃ c st', sys h st = .halt c st'
  noOkHalt : ∀ h k st c st', sysKind h = some k → sys h st = .halt c st' → c ≠ .ok
  returns : ∀ h k st st', sysKind h = some k → k.isMem = false → sys h st = .cont st' →
    st' = { st with regs := st.regs.set! 0 0, cu := st'.cu } ∧
    st.cu.toInt - sysCost k st ≤ st'.cu.toInt ∧ st'.cu.toInt ≤ st.cu.toInt
  oblivious : ∀ h k st d, sysKind h = some k → k.isMem = false →
    d.size = st.mem.input.data.size →
    (k.reads = true → ∀ o n,
      inputReadAt prog.cfg st.mem (st.getReg 1) (sysReadLen k st) = some (o, n) →
      ∀ j, j < n → d.get! (o + j) = st.mem.input.data.get! (o + j)) →
    sys h (withInput st d) = mapVm (fun x => withInput x d) (sys h st)
  memOps : ∀ h k st, sysKind h = some k → k.isMem = true →
    sys h st =
      Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler
        (Trjitt.SvmSyscalls.SyscallCfg.ofProgram prog) h st

/-! ## Summaries -/

/-- What `explore` has established so far. `reads` and `writes` hold one byte per input byte;
    non-zero means some explored path may read (write) that byte. `hostCalls` counts the
    explored host-call nodes; `0` means no explored path reaches a host call. -/
structure Summary where
  maxCu    : Nat
  reads    : ByteArray
  writes   : ByteArray
  steps    : Nat := 0
  exits    : Nat := 0
  forks    : Nat := 0
  hostCalls : Nat := 0
  deriving Inhabited

def Summary.empty (inputSize : Nat) : Summary :=
  { maxCu := 0, reads := zeroByteArray inputSize, writes := zeroByteArray inputSize }

/-- Add an access to the footprint. Fails when an input access would not fit the footprint
    arrays (so a recorded access is always inside them). -/
def Summary.record (sum : Summary) : Option Access → Option Summary
  | none => some sum
  | some ⟨st, .input, o, w⟩ =>
    if st then
      if o + w.bytes.toNat ≤ sum.writes.size then
        some { sum with writes := markBytes sum.writes o w 1 }
      else none
    else
      if o + w.bytes.toNat ≤ sum.reads.size then
        some { sum with reads := markBytes sum.reads o w 1 }
      else none
  | some _ => some sum

/-- Set the markers of `[o, o + n)`. -/
def markRange (b : ByteArray) (o n : Nat) : ByteArray :=
  Trjitt.SvmSyscalls.fillBytes b o n 1

/-- Set the markers of every listed range; fails when a range does not fit the array. -/
def markRanges (b : ByteArray) : List (Nat × Nat) → Option ByteArray
  | [] => some b
  | (o, n) :: rest => if o + n ≤ b.size then markRanges (markRange b o n) rest else none

/-- Add a host call's input reads and its input write to the footprint. Fails when a range
    would not fit the footprint arrays (so a recorded range is always inside them). -/
def Summary.recordSys (sum : Summary) (reads : List (Nat × Nat)) (write : Option (Nat × Nat)) :
    Option Summary :=
  -- taken apart so that uniquely referenced footprint arrays are marked in place
  match sum with
  | ⟨maxCu, rd, wr, steps, exits, forks, hostCalls⟩ =>
    match markRanges rd reads with
    | none => none
    | some rd' =>
      match write with
      | none => some ⟨maxCu, rd', wr, steps, exits, forks, hostCalls⟩
      | some (o, n) =>
        if o + n ≤ wr.size then
          some ⟨maxCu, rd', markRange wr o n, steps, exits, forks, hostCalls⟩
        else none

/-! ## One abstract step -/

/-- Why a step was refused (diagnostics only). -/
inductive Why where
  | pcOutOfRange | lddwSecondSlot | badRegister | aluFault | aluUnknownFault
  | unknownAddress | unmappedAccess | storeRejected | callTarget | callDepth
  | unknownFramePointer | unknownCallTarget | syscall
  deriving Repr, BEq, DecidableEq, Inhabited

inductive AOut where
  | next (A : AState)
  | fork (taken fall : AState)
  | exit
  /-- A modeled host call that may return into `A` after charging at most `cost` extra units. -/
  | sys (A : AState) (cost : Nat)
  /-- A modeled host call that never returns. -/
  | sysHalt
  | stuck (why : Why)
  deriving Inhabited

def AOut.isStuck : AOut → Bool
  | .stuck _ => true
  | _ => false

/-- The outcome is a host-call node. -/
def AOut.isSys : AOut → Bool
  | .sys _ _ | .sysHalt => true
  | _ => false

/-- Conditions on unmarked arguments under which the reference handler stops a memory call
    whatever the memory holds: an overlapping `sol_memcpy_`, a misaligned `sol_memcmp_`
    result. -/
def memRefuses (prog : VerifiedProgram) (h : UInt32) (t : VmState) : Bool :=
  (h == Trjitt.SvmSyscalls.SYS_SOL_MEMCPY &&
    (t.getReg 3 > 0 && Trjitt.SvmSyscalls.absDiffU64 (t.getReg 1) (t.getReg 2) < t.getReg 3)) ||
  (h == Trjitt.SvmSyscalls.SYS_SOL_MEMCMP &&
    !Trjitt.SvmSyscalls.hostAligned (Trjitt.SvmSyscalls.SyscallCfg.ofProgram prog) t.mem
      (t.getReg 4) 4 4)

/-- Conditional branch: decided when no operand is marked, a fork otherwise. -/
def ajcc (A : AState) (marked taken : Bool) (tgt nextPc : Nat) : AOut :=
  if marked then .fork (A.jump tgt) (A.jump nextPc)
  else .next (A.jump (if taken then tgt else nextPc))

/-- Push a frame and enter `tgt`. Saved `r6..r9` keep their markers in the frame. -/
def acall (prog : VerifiedProgram) (A : AState) (tgt nextPc : Nat) : AState :=
  let t := A.t
  let frame : CallFrame := {
    savedR6 := t.getReg 6, savedR7 := t.getReg 7, savedR8 := t.getReg 8, savedR9 := t.getReg 9,
    savedR10 := t.getReg 10, returnPc := nextPc }
  { t := { t.setReg 10 (t.getReg 10 + callFrameBump prog.version prog.cfg) with
             frames := t.frames.push frame, pc := tgt },
    T := A.T.setReg 10 false,
    fm := A.fm.push ⟨A.T.reg 6, A.T.reg 7, A.T.reg 8, A.T.reg 9⟩ }

def astepInsn (prog : VerifiedProgram) (A : AState) (insn : Insn) : AOut :=
  let t := A.t
  let T := A.T
  let nextPc := t.pc + insn.slots
  match insn with
  | .alu64Imm op dst imm =>
    if dst.toNat < 11 then
      match evalAlu64 prog.version op true (t.getReg dst) (sext32To64 imm) with
      | none => .stuck .aluFault
      | some v =>
        if ((((!(isMovOp op)) && T.reg dst) || false) && !aluTotal64 op) then
          .stuck .aluUnknownFault
        else .next { A with t := { t.setReg dst v with pc := nextPc },
                            T := T.setReg dst (((!(isMovOp op)) && T.reg dst) || false) }
    else .stuck .badRegister
  | .alu64Reg op dst src =>
    if dst.toNat < 11 then
      match evalAlu64 prog.version op false (t.getReg dst) (t.getReg src) with
      | none => .stuck .aluFault
      | some v =>
        if ((((!(isMovOp op)) && T.reg dst) || T.reg src) && !aluTotal64 op) then
          .stuck .aluUnknownFault
        else .next { A with t := { t.setReg dst v with pc := nextPc },
                            T := T.setReg dst (((!(isMovOp op)) && T.reg dst) || T.reg src) }
    else .stuck .badRegister
  | .alu32Imm op dst imm =>
    if dst.toNat < 11 then
      match evalAlu32 prog.version op true (t.getReg dst) (sext32To64 imm) with
      | none => .stuck .aluFault
      | some v =>
        if ((((!(isMovOp op)) && T.reg dst) || false) && !aluTotal32 op) then
          .stuck .aluUnknownFault
        else .next { A with t := { t.setReg dst v with pc := nextPc },
                            T := T.setReg dst (((!(isMovOp op)) && T.reg dst) || false) }
    else .stuck .badRegister
  | .alu32Reg op dst src =>
    if dst.toNat < 11 then
      match evalAlu32 prog.version op false (t.getReg dst) (t.getReg src) with
      | none => .stuck .aluFault
      | some v =>
        if ((((!(isMovOp op)) && T.reg dst) || T.reg src) && !aluTotal32 op) then
          .stuck .aluUnknownFault
        else .next { A with t := { t.setReg dst v with pc := nextPc },
                            T := T.setReg dst (((!(isMovOp op)) && T.reg dst) || T.reg src) }
    else .stuck .badRegister
  | .endian k dst =>
    if dst.toNat < 11 then
      .next { A with t := { t.setReg dst (evalEndian k (t.getReg dst)) with pc := nextPc },
                     T := T.setReg dst (T.reg dst) }
    else .stuck .badRegister
  | .lddw dst imm =>
    if dst.toNat < 11 then
      .next { A with t := { t.setReg dst imm with pc := nextPc }, T := T.setReg dst false }
    else .stuck .badRegister
  | .ldx w dst src off =>
    if dst.toNat < 11 then
      if T.reg src then .stuck .unknownAddress
      else
        match locate prog.cfg t.mem w.bytes (t.getReg src + sextOff off) with
        | none => .stuck .unmappedAccess
        | some (rid, o) =>
          .next { A with
            t := { t.setReg dst (readRegionBytes (getRegion t.mem rid) w o) with pc := nextPc },
            T := T.setReg dst (anyMarked (T.region rid) o w) }
    else .stuck .badRegister
  | .stx w dst src off =>
    if T.reg dst then .stuck .unknownAddress
    else
      match locate prog.cfg t.mem w.bytes (t.getReg dst + sextOff off) with
      | none => .stuck .unmappedAccess
      | some (rid, o) =>
        match storeAt t.mem rid o w (t.getReg src) with
        | none => .stuck .storeRejected
        | some m' =>
          .next { A with t := { t with mem := m', pc := nextPc },
                         T := T.markRegion rid o w (T.reg src) }
  | .stImm w dst off imm =>
    if T.reg dst then .stuck .unknownAddress
    else
      match locate prog.cfg t.mem w.bytes (t.getReg dst + sextOff off) with
      | none => .stuck .unmappedAccess
      | some (rid, o) =>
        match storeAt t.mem rid o w (sext32To64 imm) with
        | none => .stuck .storeRejected
        | some m' =>
          .next { A with t := { t with mem := m', pc := nextPc },
                         T := T.markRegion rid o w false }
  | .ja off => .next (A.jump (jumpTargetPc t.pc off))
  | .jcc64Imm c dst off imm =>
    ajcc A (T.reg dst) (evalJcc64 c (t.getReg dst) (sext32To64 imm)) (jumpTargetPc t.pc off) nextPc
  | .jcc64Reg c dst src off =>
    ajcc A (T.reg dst || T.reg src) (evalJcc64 c (t.getReg dst) (t.getReg src))
      (jumpTargetPc t.pc off) nextPc
  | .jcc32Imm c dst off imm =>
    ajcc A (T.reg dst) (evalJcc32 c (t.getReg dst) (sext32To64 imm)) (jumpTargetPc t.pc off) nextPc
  | .jcc32Reg c dst src off =>
    ajcc A (T.reg dst || T.reg src) (evalJcc32 c (t.getReg dst) (t.getReg src))
      (jumpTargetPc t.pc off) nextPc
  | .callImm tgt =>
    if tgt ≥ prog.numSlots || prog.insns[tgt]!.isNone then .stuck .callTarget
    else if t.frames.size + 1 ≥ prog.cfg.maxCallDepth then .stuck .callDepth
    else if T.reg 10 then .stuck .unknownFramePointer
    else .next (acall prog A tgt nextPc)
  | .callSyscall h =>
    match sysKind h with
    | none => .stuck .syscall
    | some k =>
      if k.isMem then
        -- pointers and length must be known; the successor is the reference handler's effect
        -- on the template, with the destination markers the copy, fill or comparison gives
        if T.reg 1 || T.reg 2 || T.reg 3 || (k.resultInR4 && T.reg 4) then .stuck .unknownAddress
        else if memRefuses prog h t then .stuck .syscall
        else
          match memModel (Trjitt.SvmSyscalls.SyscallCfg.ofProgram prog) h
              { t with pc := nextPc } T with
          | none => .stuck .unmappedAccess
          | some (t', T') => .sys { A with t := t', T := T' } (sysCost k t)
      else if k.reads && T.reg 1 then .stuck .unknownAddress
      else if k.lenInR2 && T.reg 2 then .stuck .unknownAddress
      else if k.halts then .sysHalt
      else .sys { A with t := { t.setReg 0 0 with pc := nextPc }, T := T.setReg 0 false }
             (sysCost k t)
  | .callReg r =>
    if t.frames.size + 1 ≥ prog.cfg.maxCallDepth then .stuck .callDepth
    else if T.reg r then .stuck .unknownCallTarget
    else if T.reg 10 then .stuck .unknownFramePointer
    else if t.getReg r < prog.cfg.textVaddr then .stuck .callTarget
    else if (t.getReg r - prog.cfg.textVaddr).toNat / 8 ≥ prog.numSlots then .stuck .callTarget
    else .next (acall prog A ((t.getReg r - prog.cfg.textVaddr).toNat / 8) nextPc)
  | .exit =>
    if t.frames.size > 0 then
      let f := t.frames.back!
      let m := A.fm.back!
      .next {
        t := { ((((t.setReg 6 f.savedR6).setReg 7 f.savedR7).setReg 8 f.savedR8).setReg 9
                  f.savedR9).setReg 10 f.savedR10 with frames := t.frames.pop, pc := f.returnPc },
        T := ((((T.setReg 6 m.m6).setReg 7 m.m7).setReg 8 m.m8).setReg 9 m.m9).setReg 10 false,
        fm := A.fm.pop }
    else .exit

/-- One abstract step at the template's pc. -/
def astep (prog : VerifiedProgram) (A : AState) : AOut :=
  if A.t.pc ≥ prog.numSlots then .stuck .pcOutOfRange
  else
    match prog.insns[A.t.pc]! with
    | none => .stuck .lddwSecondSlot
    | some insn => astepInsn prog A insn

/-! ## Path exploration -/

/-- Where and why the exploration gave up (diagnostics only). -/
inductive Refusal where
  | fuel (pc spent : Nat)
  | budget (pc spent : Nat)
  | footprint (pc spent : Nat)
  | stuck (pc spent : Nat) (why : Why)
  deriving Repr, Inhabited

/-- Follow every path from `A`. `fuel` bounds the length of one path, `budget` the total number
    of abstract steps. `spent` bounds the compute units already consumed on this path. -/
def explore (prog : VerifiedProgram) (budget : Nat) :
    Nat → AState → Nat → Summary → Except Refusal Summary
  | 0, A, spent, _ => .error (.fuel A.t.pc spent)
  | fuel + 1, A, spent, sum =>
    if sum.steps ≥ budget then .error (.budget A.t.pc spent)
    else
      match sum.record (accessOf prog A.t) with
      | none => .error (.footprint A.t.pc spent)
      | some sum =>
        match sum.recordSys (sysReadOf prog A.t) (sysWriteOf prog A.t) with
        | none => .error (.footprint A.t.pc spent)
        | some sum =>
          let sum := { sum with steps := sum.steps + 1 }
          match astep prog A with
          | .stuck why => .error (.stuck A.t.pc spent why)
          | .exit =>
            .ok { sum with maxCu := max sum.maxCu (spent + 1), exits := sum.exits + 1 }
          | .sysHalt =>
            .ok { sum with maxCu := max sum.maxCu (spent + 1), exits := sum.exits + 1,
                           hostCalls := sum.hostCalls + 1 }
          | .next A' => explore prog budget fuel A' (spent + 1) sum
          | .sys A' cost =>
            explore prog budget fuel A' (spent + 1 + cost)
              { sum with hostCalls := sum.hostCalls + 1 }
          | .fork A1 A2 =>
            match explore prog budget fuel A1 (spent + 1) { sum with forks := sum.forks + 1 } with
            | .error e => .error e
            | .ok sum1 => explore prog budget fuel A2 (spent + 1) sum1

/-! ## Entry preconditions -/

/-- An entry precondition: the template entry state and the markers of what a call may vary. -/
structure EntryShape where
  tmpl  : VmState
  marks : Marks
  deriving Inhabited

def EntryShape.init (sh : EntryShape) : AState := { t := sh.tmpl, T := sh.marks, fm := #[] }

/-- A concrete entry state satisfies the precondition: same pc, same region layout and
    permissions, no external regions, identical `.rodata`, an empty call stack of the
    template's depth, and registers, stack, heap and input bytes equal to the template's
    wherever unmarked. Compute units are free. -/
def EntryShape.Holds (sh : EntryShape) (s : VmState) : Prop := ARel sh.init s

/-- Analyze `prog` from the entry shape. -/
def analyze (prog : VerifiedProgram) (sh : EntryShape) (budget fuel : Nat) :
    Except Refusal Summary :=
  explore prog budget fuel sh.init 0 (Summary.empty sh.tmpl.mem.input.data.size)

end Trjitt.Analysis
