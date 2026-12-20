import Trjitt.Gpu.Rdna2.Semantics
import Trjitt.Gpu.Rdna2.Waitcnt
import Trjitt.AxiomGate

/-!
# Asynchronous Queue & Concurrent Weak-Memory RDNA 2 Hardware Model

Eliminates three idealizations in synchronous single-wave shader models:

1. **Asynchronous In-Flight Hardware Queues (`AsyncWaveState`)**:
   - `vmQueue`: in-order VMEM load FIFO; `s_waitcnt vmcnt(k)` drains oldest entries until
     `vmQueue.length ≤ k`, writing destination VGPRs upon retirement; reading or overwriting
     any VGPR still pending in `vmQueue` faults (`unwaitedVmemHazard`).
   - `lgkmQueue`: in-order LDS FIFO (`ldsFifo`) plus out-of-order SMEM pending buffer (`smemSet`).
     Following AMD RDNA 2 ISA Manual §4.4 & §7.3, SMEM loads are unordered relative to LDS and
     each other: when any SMEM load is pending, only `lgkmcnt(0)` retires `smemSet`, whereas
     `lgkmcnt(k > 0)` leaves pending SMEM entries unretired under legal schedules and reading
     or overwriting their SGPRs faults (`unwaitedLgkmHazard`).
   - `vsQueue`: pending VMEM stores committed to the wave's `gl0Dirty` write buffer via background
     retirement or upon `s_waitcnt_vscnt 0` / `s_endpgm`; issuing unordered VMEM/global traffic
     while `vsQueue` is non-empty faults (`unorderedStoreHazard`).
   - `asyncWave_eq_syncWave_of_waitcnt`: for every `Code` satisfying `checkWaitcnt`, under every
     legal hardware completion schedule, asynchronous wave execution never faults on a queue
     hazard, drains all queues, and yields the exact same architectural state and memory writes
     as synchronous wave execution.

2. **Concurrent Out-of-Order Multi-Wave Weak-Memory Dispatch (`MultiWaveState`)**:
   - Models `N` waves stepping under an arbitrary interleaved schedule `sched` of instruction
     issues and background queue retirements. Each wave reads from its incoherent private
     `gl0Dirty` write buffer overlaid on `initVram` (other waves' `gl0Dirty` buffers remain
     invisible throughout the dispatch), and any cross-wave write-read or write-write overlap
     sets `raceFault = true`.
   - `concurrentDispatch_confluent_of_disjoint_lanes`: when distinct `(waveId, laneId)` pairs own
     disjoint writable dword footprints disjoint from shared read-only memory, every complete
     concurrent schedule is race-free (`raceFault = false`) and commits the exact same final VRAM.

3. **Architectural Command Processor Wave Entry & 128-bit `V#` `OOB_SELECT_RAW` Semantics**:
   - Models Command Processor wave launch (`COMPUTE_USER_DATA` SGPRs, `TGID_X` workgroup SGPR,
     `v0 = tid ∈ 0..63`, `EXEC` active-lane mask; AMD Manual §3.12) and 128-bit `V#` raw buffer
     descriptors (`stride = 0`, `OOB_SELECT_RAW = 3`; AMD Manual §8.1.4), where out-of-bounds
     raw loads return `0` and out-of-bounds raw stores drop silently without corrupting neighbors.
-/

namespace Trjitt.Gpu.Rdna2

/-! ## 1. Global VRAM, 128-bit `V#` Raw Buffer Descriptors, and Command Processor Launch -/

/-- Dword-addressed global device memory (4-byte aligned byte VA `va` maps to `va >>> 2`). -/
abbrev Vram := UInt64 → UInt32

/-- Decoded 128-bit RDNA 2 `V#` buffer resource descriptor (AMD RDNA 2 Manual §8.1.4). -/
structure VSharpRawDesc where
  baseAddr   : UInt64
  stride     : UInt32
  numRecords : UInt32
  oobSelect  : UInt32
  deriving DecidableEq, Repr

/-- `OOB_SELECT_RAW` mode (`3` in `desc[3]` bits `29:28`): byte range check `offset < num_records`
    when `stride = 0`. -/
abbrev OOB_SELECT_RAW : UInt32 := 3

/-- Build a 128-bit raw buffer `V#` descriptor (`ac_build_raw_buffer_descriptor` layout). -/
def encodeVSharpRaw (baseAddr : UInt64) (numBytes : UInt32) : Fin 4 → UInt32
  | ⟨0, _⟩ => baseAddr.toUInt32
  | ⟨1, _⟩ => ((baseAddr >>> 32) &&& 0xFFFF).toUInt32
  | ⟨2, _⟩ => numBytes
  | ⟨3, _⟩ => (OOB_SELECT_RAW <<< 28) ||| ((1 : UInt32) <<< 24)

/-- Decode a 128-bit `V#` descriptor from 4 consecutive SGPRs `s[base .. base+3]`. -/
def decodeVSharp (w0 w1 w2 w3 : UInt32) : VSharpRawDesc where
  baseAddr   := join64 w0 (w1 &&& 0xFFFF)
  stride     := (w1 >>> 16) &&& 0x3FFF
  numRecords := w2
  oobSelect  := (w3 >>> 28) &&& 3

theorem decodeVSharp_encodeVSharpRaw (baseAddr : UInt64) (numBytes : UInt32)
    (h48 : baseAddr.toNat < 2 ^ 48) :
    let f := encodeVSharpRaw baseAddr numBytes
    decodeVSharp (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) =
      { baseAddr := baseAddr, stride := 0, numRecords := numBytes, oobSelect := OOB_SELECT_RAW } := by
  dsimp only [encodeVSharpRaw, decodeVSharp, OOB_SELECT_RAW]
  congr 1
  · apply UInt64.toNat_inj.mp
    have hhi : (((baseAddr >>> 32) &&& 0xFFFF).toUInt32 &&& 0xFFFF) = (hi baseAddr) := by
      apply UInt32.toNat_inj.mp
      simp only [UInt32.toNat_and, UInt64.toNat_toUInt32, UInt64.toNat_and, UInt64.toNat_shiftRight,
        Nat.shiftRight_eq_div_pow, hi_nat,
        show (32 : UInt64).toNat % 64 = 32 from rfl,
        show (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 from rfl,
        show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    rw [hhi]
    exact congrArg UInt64.toNat (join_split baseAddr)
  · apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt64.toNat_toUInt32,
      UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      show (32 : UInt64).toNat % 64 = 32 from rfl,
      show (16 : UInt32).toNat % 32 = 16 from rfl,
      show (0 : UInt32).toNat = 0 from rfl,
      show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl,
      show (0x3FFF : UInt32).toNat = 2 ^ 14 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- Valid 4-byte aligned raw buffer descriptor (`stride = 0`, `oobSelect = OOB_SELECT_RAW`,
    48-bit aligned base address). -/
def VSharpRawDesc.isValidRaw (d : VSharpRawDesc) : Bool :=
  d.stride == 0 && d.oobSelect == OOB_SELECT_RAW &&
  d.baseAddr.toNat % 4 == 0 && d.baseAddr.toNat < 2 ^ 48

/-- Hardware raw buffer range check for one 32-bit dword at byte offset `byteOff` (AMD Manual §8.1.4):
    - Requires valid raw `V#` descriptor and 4-byte aligned offset.
    - When `byteOff + 4 ≤ numRecords` (no 32-bit/48-bit overflow), resolves to VRAM dword
      `(baseAddr + byteOff) >>> 2`.
    - When out of bounds (`byteOff + 4 > numRecords`), returns `.ok none`: raw loads return `0`
      and raw stores are dropped without modifying memory. -/
def VSharpRawDesc.resolveRawDword (d : VSharpRawDesc) (byteOff : UInt64) :
    Except String (Option UInt64) :=
  if !d.isValidRaw || byteOff.toNat % 4 != 0 then
    .error "invalid V# raw descriptor or unaligned buffer offset"
  else if byteOff.toNat + 4 ≤ d.numRecords.toNat then
    .ok (some ((d.baseAddr + byteOff) >>> 2))
  else
    .ok none

/-- Out-of-bounds raw buffer loads resolve to `none` (returning `0` without faulting). -/
theorem vsharp_oob_resolves_none (d : VSharpRawDesc) (byteOff : UInt64)
    (hvalid : d.isValidRaw = true) (halign : byteOff.toNat % 4 = 0)
    (hoob : d.numRecords.toNat < byteOff.toNat + 4) :
    d.resolveRawDword byteOff = .ok none := by
  unfold VSharpRawDesc.resolveRawDword
  have hc1 : (!d.isValidRaw || (byteOff.toNat % 4 != 0)) = false := by
    simp [hvalid, halign]
  have hc2 : ¬ (byteOff.toNat + 4 ≤ d.numRecords.toNat) := by omega
  simp [hc1, hc2]

/-- Command Processor wave initialization payload (AMD RDNA 2 Manual §3.12). -/
structure CpLaunchConfig where
  /-- `COMPUTE_USER_DATA_0 ..` SGPRs placed in `s[0 .. userData.length - 1]`. -/
  userData    : List UInt32 := [0, 0, 0x1000]
  /-- Workgroup X index (`TGID_X`) placed in `s[userData.length]` (e.g. `s3` on RADV). -/
  tgidX       : UInt32 := 0
  /-- Active threads in this Wave64 (`1..64`); initializes `EXEC` mask bits `0 .. activeLanes-1`. -/
  activeLanes : Nat := 64
  deriving DecidableEq, Repr

/-- Architectural register state of a single Wave64. -/
structure ArchRegs where
  sgpr : Nat → UInt32
  vgpr : Nat → Lane → UInt32
  mask : Nat → Lane → Bool
  scc  : Bool
  err  : Option String := none

/-- Hardware Command Processor wave entry state (AMD Manual §3.12.1–3.12.2):
    - `s[0 .. userData.length - 1] := userData`
    - `s[userData.length] := tgidX`
    - `v0[i] := i` (`tid ∈ 0..63`)
    - `EXEC[i] := (i < activeLanes)`
    - Remaining registers initialized from universally quantified `Scratch`. -/
def initArchRegs (cp : CpLaunchConfig) (raw : Scratch := {}) : ArchRegs where
  sgpr n :=
    if h : n < cp.userData.length then cp.userData[n]
    else if n == cp.userData.length then cp.tgidX
    else raw.scalar n
  vgpr n := if n == 0 then (fun i => i.val.toUInt32) else raw.vector n
  mask n :=
    if n == 126 then (fun i => decide (i.val < cp.activeLanes))
    else raw.masks n
  scc := raw.scc
  err := none

@[simp] theorem initArchRegs_v0 (cp : CpLaunchConfig) (raw : Scratch) (i : Lane) :
    (initArchRegs cp raw).vgpr 0 i = i.val.toUInt32 := rfl

@[simp] theorem initArchRegs_exec (cp : CpLaunchConfig) (raw : Scratch) (i : Lane) :
    (initArchRegs cp raw).mask 126 i = decide (i.val < cp.activeLanes) := rfl

@[simp] theorem initArchRegs_tgid (cp : CpLaunchConfig) (raw : Scratch) :
    (initArchRegs cp raw).sgpr cp.userData.length = cp.tgidX := by
  simp [initArchRegs]

/-! ## 2. Wave-Private `Gl0Dirty` Write Buffer & Unified Instruction Evaluator -/

/-- Wave-private incoherent L0/GL0 write buffer (`(dwordAddr, value)` pairs, newest at head). -/
abbrev Gl0Dirty := List (UInt64 × UInt32)

/-- Read dword `addr` through a wave's private `gl0Dirty` buffer overlaid on `vram`. -/
def gl0Read (vram : Vram) : Gl0Dirty → UInt64 → UInt32
  | [], a => vram a
  | (k, v) :: rest, a => if k == a then v else gl0Read vram rest a

/-- Commit a batch of `(dwordAddr, value)` writes in order into `dirty`. -/
def gl0WriteBatch (writes : List (UInt64 × UInt32)) (dirty : Gl0Dirty) : Gl0Dirty :=
  writes.foldl (fun acc kv => kv :: acc) dirty

@[simp] theorem gl0WriteBatch_nil (dirty : Gl0Dirty) :
    gl0WriteBatch [] dirty = dirty := rfl

theorem gl0WriteBatch_append (w1 w2 : List (UInt64 × UInt32)) (dirty : Gl0Dirty) :
    gl0WriteBatch (w1 ++ w2) dirty = gl0WriteBatch w2 (gl0WriteBatch w1 dirty) :=
  List.foldl_append

/-- Per-wave VRAM read/write address footprint log for concurrent data-race detection. -/
structure AccessLog where
  reads  : List UInt64 := []
  writes : List UInt64 := []
  deriving DecidableEq, Repr

/-- Read a 32-bit operand (`0..105` SGPR, `128..192` inline `0..64`, `193..208` inline `-1..-16`,
    `256..511` VGPR) per lane. -/
def readSrc32 (r : ArchRegs) (src : Nat) (i : Lane) : UInt32 :=
  if src ≥ 256 then r.vgpr (src - 256) i
  else if src ≥ 193 then 0 - (src - 192).toUInt32
  else if src ≥ 128 then (src - 128).toUInt32
  else r.sgpr src

/-- Read upper 32-bit limb of a 64-bit operand (`src` + `src+1` for regs, sign-ext for inline). -/
def readUpper32 (r : ArchRegs) (src : Nat) (i : Lane) : UInt32 :=
  if src ≥ 256 || src < 128 then readSrc32 r (src + 1) i
  else if src ≥ 193 then 0xFFFFFFFF
  else 0

/-- Read a 64-bit lane mask (`pair m`, `128` = `0`, `193` = `-1`). -/
def readMaskOp (r : ArchRegs) (src : Nat) (i : Lane) : Bool :=
  if src == 193 then true
  else if src == 128 then false
  else r.mask src i

def validScalarOp (src : Nat) : Bool := src ≤ 105 || (128 ≤ src && src ≤ 208)
def validVecOp (src : Nat) (wide : Bool) : Bool :=
  if src ≥ 256 then src + wide.toNat ≤ 512
  else if src ≥ 128 then src ≤ 208
  else src + wide.toNat ≤ 106
def validMaskOp (src : Nat) : Bool := pair src || src == 128 || src == 193

def setSgpr (r : ArchRegs) (d : Nat) (v : UInt32) : ArchRegs :=
  { r with sgpr := fun k => if k == d then v else r.sgpr k }

def setSgprBatch (r : ArchRegs) (dst : Nat) (vals : List UInt32) : ArchRegs :=
  (List.range vals.length).foldl
    (fun acc j => setSgpr acc (dst + j) (vals[j]?.getD 0)) r

def setVgprMasked (r : ArchRegs) (d : Nat) (execSnap : Lane → Bool) (v : Lane → UInt32) : ArchRegs :=
  { r with vgpr := fun k i => if k == d then (if execSnap i then v i else r.vgpr k i) else r.vgpr k i }

def setVgprBatch (r : ArchRegs) (dst : Nat) (execSnap : Lane → Bool)
    (vals : List (Lane → UInt32)) : ArchRegs :=
  (List.range vals.length).foldl
    (fun acc j => setVgprMasked acc (dst + j) execSnap (vals[j]?.getD (fun _ => 0))) r

def setMask (r : ArchRegs) (d : Nat) (m : Lane → Bool) : ArchRegs :=
  { r with mask := fun k => if k == d then m else r.mask k }

def anyLaneTrue (m : Lane → Bool) : Bool :=
  (List.finRange 64).any m

def anyLaneNonzero (v : Lane → UInt32) : Bool :=
  (List.finRange 64).any (fun i => v i != 0)

/-- Evaluate wave-uniform branch condition (`s_branch` / `s_cbranch_*`). -/
def evalCond (r : ArchRegs) : Cond → Bool
  | .always => true
  | .execz  => !anyLaneTrue (r.mask 126)
  | .execnz => anyLaneTrue (r.mask 126)
  | .vccz   => !anyLaneTrue (r.mask 106)
  | .vccnz  => anyLaneTrue (r.mask 106)
  | .scc0   => !r.scc
  | .scc1   => r.scc

/-- Architectural effect of a single instruction at issue time (shared between synchronous
    and asynchronous execution so queue latency is the sole distinction). -/
inductive InstEffect where
  | fault (msg : String)
  | nop
  | waitVmLgkm (vmLimit lgkmLimit : Nat)
  | waitVs
  | pureRegs (next : ArchRegs)
  | smemLoad (dst : Nat) (vals : List UInt32) (reads : List UInt64)
  | vmemLoad (dst : Nat) (execSnap : Lane → Bool) (vals : List (Lane → UInt32)) (reads : List UInt64)
  | vmemStore (writes : List (UInt64 × UInt32))

/-- Evaluate a VOP1/VOP2/VOPC/VOP3 vector ALU or comparison instruction. -/
def evalVecAlu (r : ArchRegs) (op : Vec) (d a b md mi : Nat) : InstEffect :=
  if !validVecOp a op.wideA || (op != .mov && !validVecOp b op.wideB) ||
     (!op.isCmp && d + 1 + op.wideD.toNat > 256) ||
     (op.writeMask && !pair md) || (op.readMask && !validMaskOp mi) then
    .fault "invalid vector ALU operand encoding"
  else
    let exec := r.mask 126
    let x := readSrc32 r a
    let y := readSrc32 r b
    let cin := readMaskOp r mi
    let doArith (sub rev co ci : Bool) : ArchRegs :=
      let stepLane (i : Lane) :=
        let lhs := if rev then y i else x i
        let rhs := if rev then x i else y i
        let cbit := if ci then cin i else false
        if sub then subCi lhs rhs cbit else addCi lhs rhs cbit
      let r1 := setVgprMasked r d exec (fun i => (stepLane i).1)
      if co then setMask r1 md (fun i => exec i && (stepLane i).2) else r1
    let doWideShift (isAshr left : Bool) : ArchRegs :=
      let res64 (i : Lane) : UInt64 :=
        let v64 := join64 (y i) (readUpper32 r b i)
        if isAshr then ashr64 v64 (x i).toUInt64 else shift left v64 (x i).toUInt64
      let r1 := setVgprMasked r d exec (fun i => lo (res64 i))
      setVgprMasked r1 (d + 1) exec (fun i => hi (res64 i))
    match op with
    | .mov => .pureRegs (setVgprMasked r d exec x)
    | .select => .pureRegs (setVgprMasked r d exec (fun i => if cin i then y i else x i))
    | .shl => .pureRegs (setVgprMasked r d exec (fun i => y i <<< (x i &&& 31)))
    | .shr => .pureRegs (setVgprMasked r d exec (fun i => y i >>> (x i &&& 31)))
    | .ashr => .pureRegs (setVgprMasked r d exec (fun i => ashr32 (y i) (x i)))
    | .shl64 => .pureRegs (doWideShift false true)
    | .shr64 => .pureRegs (doWideShift false false)
    | .ashr64 => .pureRegs (doWideShift true false)
    | .mulLo => .pureRegs (setVgprMasked r d exec (fun i => mulLo (x i) (y i)))
    | .mulHi => .pureRegs (setVgprMasked r d exec (fun i => mulHi (x i) (y i)))
    | .logic l => .pureRegs (setVgprMasked r d exec (fun i => l.eval (x i) (y i)))
    | .add => .pureRegs (doArith false false false false)
    | .sub => .pureRegs (doArith true false false false)
    | .subrev => .pureRegs (doArith true true false false)
    | .carry sub rev ci => .pureRegs (doArith sub rev true ci)
    | .cmp c isWide _ isSigned =>
      let xHi := readUpper32 r a
      let yHi := readUpper32 r b
      let pred (i : Lane) : Bool :=
        if isSigned then
          if isWide then c.testSigned64 (join64 (x i) (xHi i)) (join64 (y i) (yHi i))
          else c.testSigned32 (x i) (y i)
        else
          if isWide then c.test (join64 (x i) (xHi i)) (join64 (y i) (yHi i))
          else c.testUnsigned32 (x i) (y i)
      .pureRegs (setMask r md (fun i => exec i && pred i))

/-- Resolve one component across lanes for `buffer_load_dword*`. -/
def evalBufferLoadLanes (vram : Vram) (dirty : Gl0Dirty) (desc : VSharpRawDesc)
    (exec : Lane → Bool) (vaddr : Lane → UInt32) (soffVal : UInt32) (compOff : Nat) :
    List Lane → Except String ((Lane → UInt32) × List UInt64)
  | [] => .ok ((fun _ => 0), [])
  | i :: is => do
    let (restFn, restRds) ← evalBufferLoadLanes vram dirty desc exec vaddr soffVal compOff is
    if !exec i then
      .ok (restFn, restRds)
    else
      let byteOff : UInt64 := (vaddr i).toUInt64 + soffVal.toUInt64 + compOff.toUInt64
      match desc.resolveRawDword byteOff with
      | .error msg => .error msg
      | .ok none =>
        .ok ((fun l => if l == i then 0 else restFn l), restRds)
      | .ok (some dwAddr) =>
        let val := gl0Read vram dirty dwAddr
        .ok ((fun l => if l == i then val else restFn l), dwAddr :: restRds)

/-- Resolve active-lane `V#` raw buffer load across `n` dwords (`buffer_load_dword*`). -/
def evalBufferLoad (vram : Vram) (dirty : Gl0Dirty) (r : ArchRegs)
    (desc : VSharpRawDesc) (n _d a : Nat) (soffVal : UInt32) (off : Nat) :
    Except String (List (Lane → UInt32) × List UInt64) :=
  let rec loop (k : Nat) (idx : Nat) : Except String (List (Lane → UInt32) × List UInt64) :=
    match k with
    | 0 => .ok ([], [])
    | k' + 1 => do
      let (fn, rds) ← evalBufferLoadLanes vram dirty desc (r.mask 126) (r.vgpr a) soffVal (off + 4 * idx) (List.finRange 64)
      let (restFns, restRds) ← loop k' (idx + 1)
      .ok (fn :: restFns, rds ++ restRds)
  loop n 0

/-- Resolve one component across lanes for `buffer_store_dword*`. -/
def evalBufferStoreLanes (desc : VSharpRawDesc) (exec : Lane → Bool)
    (vaddr vsrc : Lane → UInt32) (soffVal : UInt32) (compOff : Nat) :
    List Lane → Except String (List (UInt64 × UInt32))
  | [] => .ok []
  | i :: is => do
    let restWrs ← evalBufferStoreLanes desc exec vaddr vsrc soffVal compOff is
    if !exec i then
      .ok restWrs
    else
      let byteOff : UInt64 := (vaddr i).toUInt64 + soffVal.toUInt64 + compOff.toUInt64
      match desc.resolveRawDword byteOff with
      | .error msg => .error msg
      | .ok none => .ok restWrs
      | .ok (some dwAddr) => .ok ((dwAddr, vsrc i) :: restWrs)

/-- Resolve active-lane `V#` raw buffer store across `n` dwords (`buffer_store_dword*`). -/
def evalBufferStore (r : ArchRegs) (desc : VSharpRawDesc) (n d a : Nat)
    (soffVal : UInt32) (off : Nat) : Except String (List (UInt64 × UInt32)) :=
  let rec loop (k : Nat) (idx : Nat) : Except String (List (UInt64 × UInt32)) :=
    match k with
    | 0 => .ok []
    | k' + 1 => do
      let wrs ← evalBufferStoreLanes desc (r.mask 126) (r.vgpr a) (r.vgpr (d + idx)) soffVal (off + 4 * idx) (List.finRange 64)
      let restWrs ← loop k' (idx + 1)
      .ok (wrs ++ restWrs)
  loop n 0

/-- Evaluate one decoded RDNA 2 instruction against current `ArchRegs` and wave memory view. -/
def evalInstCore (vram : Vram) (dirty : Gl0Dirty) (r : ArchRegs) : Inst → InstEffect
  | .nop => .nop
  | .wait imm =>
    let vm := bits imm 0 4 + 16 * bits imm 14 2
    let lg := bits imm 8 6
    .waitVmLgkm vm lg
  | .waitStore => .waitVs
  | .movk d imm =>
    if d ≤ 105 then
      .pureRegs (setSgpr r d (Int32.ofInt (signed imm 16)).toUInt32)
    else .fault "s_movk destination out of range"
  | .vmovimm d imm =>
    if d < 256 then
      .pureRegs (setVgprMasked r d (r.mask 126) (fun _ => imm))
    else .fault "v_mov_b32 destination out of range"
  | .smov d a false =>
    if d ≤ 105 && validScalarOp a then
      .pureRegs (setSgpr r d (readSrc32 r a ⟨0, by decide⟩))
    else .fault "invalid s_mov_b32 operand"
  | .smov d a true =>
    if pair d && validMaskOp a then
      .pureRegs (setMask r d (readMaskOp r a))
    else .fault "invalid s_mov_b64 mask operand"
  | .save d a =>
    if pair d && d < 126 && validMaskOp a then
      let oldExec := r.mask 126
      let newExec := fun i => oldExec i && readMaskOp r a i
      let r1 := setMask r d oldExec
      let r2 := setMask r1 126 newExec
      .pureRegs { r2 with scc := anyLaneTrue newExec }
    else .fault "invalid s_and_saveexec_b64 operand"
  | .slogic op d a b true =>
    if pair d && validMaskOp a && validMaskOp b then
      let ma := readMaskOp r a
      let mb := readMaskOp r b
      let m : Lane → Bool := fun i =>
        match op with
        | .band  => ma i && mb i
        | .bor   => ma i || mb i
        | .xor   => (ma i != mb i)
        | .andn2 => ma i && !mb i
      let r1 := setMask r d m
      .pureRegs { r1 with scc := anyLaneTrue m }
    else .fault "invalid 64-bit scalar logic mask operand"
  | .slogic op d a b false =>
    if d ≤ 105 && validScalarOp a && validScalarOp b then
      let va := readSrc32 r a ⟨0, by decide⟩
      let vb := readSrc32 r b ⟨0, by decide⟩
      let v := op.eval va vb
      let r1 := setSgpr r d v
      .pureRegs { r1 with scc := (v != 0) }
    else .fault "invalid 32-bit scalar logic operand"
  | .scmp c a b =>
    if validScalarOp a && validScalarOp b then
      let va := readSrc32 r a ⟨0, by decide⟩
      let vb := readSrc32 r b ⟨0, by decide⟩
      .pureRegs { r with scc := c.testUnsigned32 va vb }
    else .fault "invalid s_cmp operand"
  | .smem d base n off =>
    if 0 < n && base ≤ 104 && base % 2 == 0 && d + n ≤ 106 && off % 4 == 0 then
      let baseVa := join64 (r.sgpr base) (r.sgpr (base + 1))
      if baseVa.toNat % 4 != 0 then
        .fault "unaligned SMEM base address"
      else
        let addrs := (List.range n).map (fun j => (baseVa + (off + 4 * j).toUInt64) >>> 2)
        -- AMD RDNA 2 Manual §7.1: SMEM reads through the read-only Scalar Data Cache (K$) from VRAM.
        let vals := addrs.map vram
        .smemLoad d vals addrs
    else .fault "invalid SMEM load encoding"
  | .vec op d a b md mi => evalVecAlu r op d a b md mi
  | .buffer st n d a base soff off =>
    if 0 < n && base ≤ 100 && base % 4 == 0 && validScalarOp soff && d + n ≤ 256 && a < 256 then
      let desc := decodeVSharp (r.sgpr base) (r.sgpr (base + 1)) (r.sgpr (base + 2)) (r.sgpr (base + 3))
      let soffVal := readSrc32 r soff ⟨0, by decide⟩
      if st then
        match evalBufferStore r desc n d a soffVal off with
        | .error msg => .fault msg
        | .ok wrs => .vmemStore wrs
      else
        match evalBufferLoad vram dirty r desc n d a soffVal off with
        | .error msg => .fault msg
        | .ok (vals, rds) => .vmemLoad d (r.mask 126) vals rds
    else .fault "invalid MUBUF operand encoding"
  | .global .. => .fault "FLAT_GLBL disabled in V# raw-buffer compute profile"

/-- Out-of-bounds raw `buffer_load_dword` returns `0` for active OOB lanes without faulting. -/
theorem vsharp_oob_buffer_load_zero (vram : Vram) (dirty : Gl0Dirty) (r : ArchRegs)
    (baseVa : UInt64) (numBytes : UInt32) (i : Lane)
    (halign : baseVa.toNat % 4 = 0) (h48 : baseVa.toNat < 2 ^ 48)
    (hsgpr : ∀ k : Fin 4, r.sgpr k.val = encodeVSharpRaw baseVa numBytes k)
    (hsoff : r.sgpr 4 = 0)
    (hexec : r.mask 126 = fun l => l == i)
    (hvaddr : (r.vgpr 0 i).toNat % 4 = 0 ∧ numBytes.toNat < (r.vgpr 0 i).toNat + 4) :
    ∃ vals rds,
      evalInstCore vram dirty r (.buffer false 1 2 0 0 4 0) = .vmemLoad 2 (r.mask 126) vals rds ∧
      vals.length = 1 ∧ (vals[0]?.getD (fun _ => 1)) i = 0 ∧ rds = [] := by
  have hdesc : decodeVSharp (r.sgpr 0) (r.sgpr 1) (r.sgpr 2) (r.sgpr 3) =
      { baseAddr := baseVa, stride := 0, numRecords := numBytes, oobSelect := OOB_SELECT_RAW } := by
    rw [hsgpr ⟨0, by omega⟩, hsgpr ⟨1, by omega⟩, hsgpr ⟨2, by omega⟩, hsgpr ⟨3, by omega⟩]
    exact decodeVSharp_encodeVSharpRaw baseVa numBytes h48
  let desc : VSharpRawDesc :=
    { baseAddr := baseVa, stride := 0, numRecords := numBytes, oobSelect := OOB_SELECT_RAW }
  have hvalid : desc.isValidRaw = true := by
    simp [VSharpRawDesc.isValidRaw, desc, OOB_SELECT_RAW, halign, h48]
  have hboff : ((r.vgpr 0 i).toUInt64 + (0 : UInt32).toUInt64 + (0 : Nat).toUInt64) = (r.vgpr 0 i).toUInt64 := by
    simp
  have hres : desc.resolveRawDword ((r.vgpr 0 i).toUInt64 + (0 : UInt32).toUInt64 + (0 : Nat).toUInt64) = .ok none := by
    rw [hboff]
    apply vsharp_oob_resolves_none desc (r.vgpr 0 i).toUInt64 hvalid
    · simpa [UInt32.toNat_toUInt64] using hvaddr.1
    · simpa [UInt32.toNat_toUInt64] using hvaddr.2
  have hlanes : ∀ ls : List Lane,
      evalBufferLoadLanes vram dirty desc (r.mask 126) (r.vgpr 0) 0 0 ls =
        Except.ok ((fun _ => 0), []) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      unfold evalBufferLoadLanes
      rw [ih]
      simp only [bind, Except.bind]
      rw [hexec]
      by_cases hli : l == i
      · have hle : l = i := beq_iff_eq.mp hli
        subst hle
        simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, ite_self]
      · simp [hli]
  have hsoffv : readSrc32 r 4 ⟨0, by decide⟩ = 0 := by
    simp [readSrc32, hsoff]
  unfold evalInstCore
  simp only [show (0 < 1 && 0 ≤ 100 && 0 % 4 == 0 && validScalarOp 4 && 2 + 1 ≤ 256 && 0 < 256) = true by decide,
    ↓reduceIte, Bool.false_eq_true]
  rw [hdesc, hsoffv]
  unfold evalBufferLoad evalBufferLoad.loop
  rw [show 0 + 4 * 0 = 0 from rfl, hlanes (List.finRange 64)]
  simp only [bind, Except.bind, evalBufferLoad.loop, List.append_nil]
  exact ⟨[fun _ => 0], [], rfl, rfl, rfl, rfl⟩

/-- Out-of-bounds raw `buffer_store_dword` drops the write silently without touching VRAM. -/
theorem vsharp_oob_buffer_store_dropped (vram : Vram) (dirty : Gl0Dirty) (r : ArchRegs)
    (baseVa : UInt64) (numBytes : UInt32) (i : Lane)
    (halign : baseVa.toNat % 4 = 0) (h48 : baseVa.toNat < 2 ^ 48)
    (hsgpr : ∀ k : Fin 4, r.sgpr k.val = encodeVSharpRaw baseVa numBytes k)
    (hsoff : r.sgpr 4 = 0)
    (hexec : r.mask 126 = fun l => l == i)
    (hvaddr : (r.vgpr 0 i).toNat % 4 = 0 ∧ numBytes.toNat < (r.vgpr 0 i).toNat + 4) :
    evalInstCore vram dirty r (.buffer true 1 2 0 0 4 0) = .vmemStore [] := by
  have hdesc : decodeVSharp (r.sgpr 0) (r.sgpr 1) (r.sgpr 2) (r.sgpr 3) =
      { baseAddr := baseVa, stride := 0, numRecords := numBytes, oobSelect := OOB_SELECT_RAW } := by
    rw [hsgpr ⟨0, by omega⟩, hsgpr ⟨1, by omega⟩, hsgpr ⟨2, by omega⟩, hsgpr ⟨3, by omega⟩]
    exact decodeVSharp_encodeVSharpRaw baseVa numBytes h48
  let desc : VSharpRawDesc :=
    { baseAddr := baseVa, stride := 0, numRecords := numBytes, oobSelect := OOB_SELECT_RAW }
  have hvalid : desc.isValidRaw = true := by
    simp [VSharpRawDesc.isValidRaw, desc, OOB_SELECT_RAW, halign, h48]
  have hboff : ((r.vgpr 0 i).toUInt64 + (0 : UInt32).toUInt64 + (0 : Nat).toUInt64) = (r.vgpr 0 i).toUInt64 := by
    simp
  have hres : desc.resolveRawDword ((r.vgpr 0 i).toUInt64 + (0 : UInt32).toUInt64 + (0 : Nat).toUInt64) = .ok none := by
    rw [hboff]
    apply vsharp_oob_resolves_none desc (r.vgpr 0 i).toUInt64 hvalid
    · simpa [UInt32.toNat_toUInt64] using hvaddr.1
    · simpa [UInt32.toNat_toUInt64] using hvaddr.2
  have hlanes : ∀ ls : List Lane,
      evalBufferStoreLanes desc (r.mask 126) (r.vgpr 0) (r.vgpr 2) 0 0 ls = Except.ok [] := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      unfold evalBufferStoreLanes
      rw [ih]
      simp only [bind, Except.bind]
      rw [hexec]
      by_cases hli : l == i
      · have hle : l = i := beq_iff_eq.mp hli
        subst hle
        rw [hboff] at hres
        simp [hres]
      · simp [hli]
  have hsoffv : readSrc32 r 4 ⟨0, by decide⟩ = 0 := by
    simp [readSrc32, hsoff]
  unfold evalInstCore
  simp only [show (0 < 1 && 0 ≤ 100 && 0 % 4 == 0 && validScalarOp 4 && 2 + 1 ≤ 256 && 0 < 256) = true by decide,
    ↓reduceIte]
  rw [hdesc, hsoffv]
  unfold evalBufferStore evalBufferStore.loop
  rw [show 0 + 4 * 0 = 0 from rfl, show 2 + 0 = 2 from rfl, hlanes (List.finRange 64)]
  simp only [bind, Except.bind, evalBufferStore.loop, List.append_nil]

/-! ## 3. Synchronous Wave Execution (`SyncWaveState`, `syncRunCode`, `syncStepStack`) -/

structure SyncWaveState where
  regs     : ArchRegs
  gl0Dirty : Gl0Dirty := []
  log      : AccessLog := {}

def SyncWaveState.init (r : ArchRegs) : SyncWaveState :=
  { regs := r, gl0Dirty := [], log := {} }

def syncStepInst (vram : Vram) (i : Inst) (s : SyncWaveState) : SyncWaveState :=
  if s.regs.err.isSome then s
  else
    match evalInstCore vram s.gl0Dirty s.regs i with
    | .fault msg => { s with regs := { s.regs with err := some msg } }
    | .nop | .waitVmLgkm .. | .waitVs => s
    | .pureRegs next => { s with regs := next }
    | .smemLoad dst vals rds =>
      { s with
        regs := setSgprBatch s.regs dst vals
        log := { s.log with reads := s.log.reads ++ rds } }
    | .vmemLoad dst execSnap vals rds =>
      { s with
        regs := setVgprBatch s.regs dst execSnap vals
        log := { s.log with reads := s.log.reads ++ rds } }
    | .vmemStore wrs =>
      { s with
        gl0Dirty := gl0WriteBatch wrs s.gl0Dirty
        log := { s.log with writes := s.log.writes ++ wrs.map Prod.fst } }

/-- Big-step synchronous execution over structured `Code`. -/
def syncRunCode (vram : Vram) : Code → SyncWaveState → SyncWaveState
  | .stop, s => s
  | .next i rest, s => syncRunCode vram rest (syncStepInst vram i s)
  | .skip cond body rest, s =>
    syncRunCode vram rest (if evalCond s.regs cond then s else syncRunCode vram body s)

/-- Small-step synchronous execution over a continuation stack `List Code`. -/
def syncStepStack (vram : Vram) : List Code → SyncWaveState → Option (List Code × SyncWaveState)
  | [], _ => none
  | .stop :: ks, s => some (ks, s)
  | (.next i rest) :: ks, s => some (rest :: ks, syncStepInst vram i s)
  | (.skip cond body rest) :: ks, s =>
    some (if evalCond s.regs cond then rest :: ks else body :: rest :: ks, s)

/-- Total fold of `n` synchronous small steps. -/
def syncRunStackSteps (vram : Vram) : Nat → List Code → SyncWaveState → List Code × SyncWaveState
  | 0, ks, s => (ks, s)
  | n + 1, ks, s =>
    match syncStepStack vram ks s with
    | none => (ks, s)
    | some (ks', s') => syncRunStackSteps vram n ks' s'

/-- Complete evaluation of a synchronous continuation stack. -/
def syncEvalStack (vram : Vram) : List Code → SyncWaveState → SyncWaveState
  | [], s => s
  | c :: ks, s => syncEvalStack vram ks (syncRunCode vram c s)

theorem syncStepStack_preserves_eval (vram : Vram) (ks ks' : List Code) (s s' : SyncWaveState)
    (h : syncStepStack vram ks s = some (ks', s')) :
    syncEvalStack vram ks' s' = syncEvalStack vram ks s := by
  cases ks with
  | nil => simp [syncStepStack] at h
  | cons c restKs =>
    cases c with
    | stop =>
      simp only [syncStepStack, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    | next i rest =>
      simp only [syncStepStack, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    | skip cond body rest =>
      simp only [syncStepStack, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      by_cases hc : evalCond s.regs cond = true
      · simp [hc, syncEvalStack, syncRunCode]
      · simp [hc, syncEvalStack, syncRunCode]

/-! ## 4. Asynchronous Wave Hardware Queues (`vmQueue`, `lgkmQueue`, `vsQueue`) -/

/-- Asynchronous queue hazard faults raised by unwaited dependencies in hardware. -/
inductive AsyncHazard where
  | unwaitedVmemHazard  -- Reading or overwriting a VGPR still in flight in `vmQueue`
  | unwaitedLgkmHazard  -- Reading or overwriting an SGPR/VGPR still in flight in `lgkmQueue`
  | unorderedStoreHazard -- Issuing VMEM traffic while `vsQueue` still holds pending stores
  deriving DecidableEq, Repr

/-- Pending in-order VMEM load entry (`buffer_load_*`). -/
structure VmemLoadEntry where
  dst      : Nat
  execSnap : Lane → Bool
  vals     : List (Lane → UInt32)

/-- Pending in-order LDS load entry (`ds_read_*`). -/
structure LdsLoadEntry where
  dst      : Nat
  execSnap : Lane → Bool
  vals     : List (Lane → UInt32)

/-- Pending out-of-order SMEM load entry (`s_load_dwordx*`). -/
structure SmemLoadEntry where
  dst  : Nat
  vals : List UInt32
  deriving DecidableEq, Repr

/-- Pending VMEM store entry (`buffer_store_*`). -/
structure VmemStoreEntry where
  writes : List (UInt64 × UInt32)
  deriving DecidableEq, Repr

/-- Hardware `LGKM` pending counter split (AMD RDNA 2 Manual §4.4 & §7.3):
    - `ldsFifo`: in-order LDS sub-queue
    - `smemSet`: out-of-order SMEM pending buffer (retired by `s_waitcnt` ONLY when `lgkmcnt == 0`) -/
structure LgkmQueue where
  ldsFifo : List LdsLoadEntry := []
  smemSet : List SmemLoadEntry := []

def VmemLoadEntry.regIds (e : VmemLoadEntry) : List Nat :=
  (List.range e.vals.length).map (fun j => 256 + e.dst + j)

def LdsLoadEntry.regIds (e : LdsLoadEntry) : List Nat :=
  (List.range e.vals.length).map (fun j => 256 + e.dst + j)

def SmemLoadEntry.regIds (e : SmemLoadEntry) : List Nat :=
  (List.range e.vals.length).map (fun j => e.dst + j)

/-- Complete per-wave asynchronous execution state with hardware in-flight queues. -/
structure AsyncWaveState where
  regs      : ArchRegs
  gl0Dirty  : Gl0Dirty := []
  log       : AccessLog := {}
  vmQueue   : List VmemLoadEntry := []
  lgkmQueue : LgkmQueue := {}
  vsQueue   : List VmemStoreEntry := []

def AsyncWaveState.init (r : ArchRegs) : AsyncWaveState :=
  { regs := r }

def AsyncWaveState.vmCnt (a : AsyncWaveState) : Nat := a.vmQueue.length
def AsyncWaveState.lgkmCnt (a : AsyncWaveState) : Nat :=
  a.lgkmQueue.ldsFifo.length + a.lgkmQueue.smemSet.length
def AsyncWaveState.vsCnt (a : AsyncWaveState) : Nat := a.vsQueue.length

def AsyncWaveState.vmPendingRegs (a : AsyncWaveState) : List Nat :=
  a.vmQueue.flatMap VmemLoadEntry.regIds

def AsyncWaveState.lgkmPendingRegs (a : AsyncWaveState) : List Nat :=
  a.lgkmQueue.ldsFifo.flatMap LdsLoadEntry.regIds ++
  a.lgkmQueue.smemSet.flatMap SmemLoadEntry.regIds

def AsyncWaveState.queuesEmpty (a : AsyncWaveState) : Bool :=
  a.vmQueue.isEmpty && a.lgkmQueue.ldsFifo.isEmpty &&
  a.lgkmQueue.smemSet.isEmpty && a.vsQueue.isEmpty

/-- Remove element at index `idx` from a list (for out-of-order SMEM completion). -/
def removeAtIdx {α : Type} : List α → Nat → Option (α × List α)
  | [], _ => none
  | x :: xs, 0 => some (x, xs)
  | x :: xs, n + 1 => (removeAtIdx xs n).map (fun (y, ys) => (y, x :: ys))

/-- Spontaneous background hardware completion events. -/
inductive BgCompletion where
  | vm
  | lds
  | smem (idx : Nat)
  | vs
  deriving DecidableEq, Repr

/-- Apply one background queue retirement (returns `none` if index/queue is not enabled). -/
def applyBgCompletion (a : AsyncWaveState) : BgCompletion → Option AsyncWaveState
  | .vm =>
    match a.vmQueue with
    | [] => none
    | e :: rest =>
      some { a with regs := setVgprBatch a.regs e.dst e.execSnap e.vals, vmQueue := rest }
  | .lds =>
    match a.lgkmQueue.ldsFifo with
    | [] => none
    | e :: rest =>
      some { a with
        regs := setVgprBatch a.regs e.dst e.execSnap e.vals
        lgkmQueue := { a.lgkmQueue with ldsFifo := rest } }
  | .smem idx =>
    match removeAtIdx a.lgkmQueue.smemSet idx with
    | none => none
    | some (e, rest) =>
      some { a with
        regs := setSgprBatch a.regs e.dst e.vals
        lgkmQueue := { a.lgkmQueue with smemSet := rest } }
  | .vs =>
    match a.vsQueue with
    | [] => none
    | e :: rest =>
      some { a with gl0Dirty := gl0WriteBatch e.writes a.gl0Dirty, vsQueue := rest }

/-- Drain `n` oldest entries from `vmQueue` in FIFO order. -/
def drainVmFifo : Nat → AsyncWaveState → AsyncWaveState
  | 0, a => a
  | n + 1, a =>
    match a.vmQueue with
    | [] => a
    | e :: rest =>
      drainVmFifo n { a with regs := setVgprBatch a.regs e.dst e.execSnap e.vals, vmQueue := rest }

/-- Drain `n` oldest entries from `ldsFifo` in FIFO order. -/
def drainLdsFifo : Nat → AsyncWaveState → AsyncWaveState
  | 0, a => a
  | n + 1, a =>
    match a.lgkmQueue.ldsFifo with
    | [] => a
    | e :: rest =>
      drainLdsFifo n { a with
        regs := setVgprBatch a.regs e.dst e.execSnap e.vals
        lgkmQueue := { a.lgkmQueue with ldsFifo := rest } }

/-- Drain `smemSet` in an explicit out-of-order retirement sequence `order`. -/
def drainSmemOrder : List Nat → AsyncWaveState → Option AsyncWaveState
  | [], a => if a.lgkmQueue.smemSet.isEmpty then some a else none
  | idx :: rest, a => do
    let a' ← applyBgCompletion a (.smem idx)
    drainSmemOrder rest a'

/-- Drain all pending stores in `vsQueue` in FIFO order into `gl0Dirty`. -/
def drainAllVs (a : AsyncWaveState) : AsyncWaveState :=
  { a with
    gl0Dirty := a.vsQueue.foldl (fun d e => gl0WriteBatch e.writes d) a.gl0Dirty
    vsQueue := [] }

/-- Execute `s_waitcnt` with limits `(vmLimit, lgkmLimit)` and out-of-order SMEM permutation
    `smemOrder` (AMD RDNA 2 Manual §4.4 & §7.3):
    - `vmQueue` drains FIFO until `vmQueue.length ≤ vmLimit`.
    - When `lgkmLimit == 0`: `ldsFifo` drains completely and `smemSet` drains completely along
      the out-of-order permutation `smemOrder`.
    - When `lgkmLimit > 0`: if `smemSet` is empty, `ldsFifo` drains until `ldsFifo.length ≤ lgkmLimit`;
      if `smemSet` is non-empty, `s_waitcnt lgkmcnt(k > 0)` cannot guarantee SMEM retirement, so
      `ldsFifo` drains to `lgkmLimit - smemSet.length` while leaving `smemSet` pending! -/
def execAsyncWaitcnt (a : AsyncWaveState) (vmLimit lgkmLimit : Nat)
    (smemOrder : List Nat) : Option AsyncWaveState :=
  let a1 := drainVmFifo (a.vmQueue.length - vmLimit) a
  if lgkmLimit == 0 then
    let a2 := drainLdsFifo a1.lgkmQueue.ldsFifo.length a1
    drainSmemOrder smemOrder a2
  else
    if !smemOrder.isEmpty then none
    else
      let ldsTarget := lgkmLimit - a1.lgkmQueue.smemSet.length
      some (drainLdsFifo (a1.lgkmQueue.ldsFifo.length - ldsTarget) a1)

def isVmemOrGlobal : Inst → Bool
  | .buffer .. | .global .. => true
  | _ => false

/-- Issue one decoded RDNA 2 instruction on `AsyncWaveState`:
    returns `none` if `smemOrder` is malformed for `s_waitcnt`, `some (.error haz)` if a hardware
    RAW/WAW/store-order queue hazard occurs, or `some (.ok a')` on valid execution. -/
def asyncIssueInst (vram : Vram) (a : AsyncWaveState) (i : Inst)
    (smemOrder : List Nat := []) : Option (Except AsyncHazard AsyncWaveState) :=
  match i with
  | .wait imm =>
    let vmLimit := bits imm 0 4 + 16 * bits imm 14 2
    let lgLimit := bits imm 8 6
    (execAsyncWaitcnt a vmLimit lgLimit smemOrder).map Except.ok
  | .waitStore =>
    if !smemOrder.isEmpty then none else some (.ok (drainAllVs a))
  | _ =>
    if !smemOrder.isEmpty then none
    else if (a.vmPendingRegs).any i.touches.contains then
      some (.error .unwaitedVmemHazard)
    else if (a.lgkmPendingRegs).any i.touches.contains then
      some (.error .unwaitedLgkmHazard)
    else if isVmemOrGlobal i && !a.vsQueue.isEmpty then
      some (.error .unorderedStoreHazard)
    else if a.regs.err.isSome then
      some (.ok a)
    else
      match evalInstCore vram a.gl0Dirty a.regs i with
      | .fault msg =>
        some (.ok { a with regs := { a.regs with err := some msg } })
      | .nop | .waitVmLgkm .. | .waitVs =>
        some (.ok a)
      | .pureRegs next =>
        some (.ok { a with regs := next })
      | .smemLoad dst vals rds =>
        some (.ok { a with
          log := { a.log with reads := a.log.reads ++ rds }
          lgkmQueue := { a.lgkmQueue with smemSet := a.lgkmQueue.smemSet ++ [⟨dst, vals⟩] } })
      | .vmemLoad dst execSnap vals rds =>
        some (.ok { a with
          log := { a.log with reads := a.log.reads ++ rds }
          vmQueue := a.vmQueue ++ [⟨dst, execSnap, vals⟩] })
      | .vmemStore wrs =>
        some (.ok { a with
          log := { a.log with writes := a.log.writes ++ wrs.map Prod.fst }
          vsQueue := a.vsQueue ++ [⟨wrs⟩] })

/-- Per-wave schedule step: either a spontaneous background retirement or an instruction step. -/
inductive WaveAction where
  | bg (c : BgCompletion)
  | step (smemOrder : List Nat := [])
  deriving DecidableEq, Repr

/-- Small-step asynchronous wave transition over continuation stack `List Code`. -/
def asyncStepWave (vram : Vram) (ks : List Code) (a : AsyncWaveState) :
    WaveAction → Option (Except AsyncHazard (List Code × AsyncWaveState))
  | .bg c =>
    (applyBgCompletion a c).map (fun a' => .ok (ks, a'))
  | .step smemOrder =>
    match ks with
    | [] => none
    | .stop :: restKs =>
      if !smemOrder.isEmpty then none
      else if restKs.isEmpty then
        some (.ok ([], drainAllVs a))
      else
        some (.ok (restKs, a))
    | (.skip cond body rest) :: restKs =>
      if !smemOrder.isEmpty then none
      else
        let ks' := if evalCond a.regs cond then rest :: restKs else body :: rest :: restKs
        some (.ok (ks', a))
    | (.next i rest) :: restKs =>
      (asyncIssueInst vram a i smemOrder).map (fun res => res.map (fun a' => (rest :: restKs, a')))

/-- Execute a finite trace of asynchronous wave actions. -/
def runAsyncTrace (vram : Vram) :
    List Code → AsyncWaveState → List WaveAction →
      Option (Except AsyncHazard (List Code × AsyncWaveState))
  | ks, a, [] => some (.ok (ks, a))
  | ks, a, act :: rest => do
    match ← asyncStepWave vram ks a act with
    | .error haz => some (.error haz)
    | .ok (ks', a') => runAsyncTrace vram ks' a' rest

/-! ### Sharpness Demonstration: `s_waitcnt lgkmcnt(1)` Leaves Pending SMEM Unretired and Faults -/

/-- Program that loads a 4-dword `V#` descriptor via SMEM (`s_load_dwordx4 s[0:3], s[2:3], null`),
    waits with `s_waitcnt lgkmcnt(1)` (`imm = 0xc17f`, `lgkmcnt = 1 > 0`!), and then reads `s[0:3]`
    in `buffer_load_dword v2, v0, s[0:3], 0 offen`. -/
def badSmemNonzeroWaitCode : Code :=
  .next (.smem 0 2 4 0)
    (.next (.wait 0xc17f)
      (.next (.buffer false 1 2 0 0 4 0) .stop))

/-- Under a legal hardware schedule, `s_waitcnt lgkmcnt(1)` leaves `smemSet` unretired per
    AMD RDNA 2 Manual §4.4 & §7.3, and the subsequent `buffer_load_dword` reading `s[0:3]`
    faults with `.unwaitedLgkmHazard` — and `checkWaitcnt` statically rejects it! -/
theorem smem_lgkmcnt_nonzero_faults (vram : Vram) :
    checkWaitcnt badSmemNonzeroWaitCode = false ∧
    let init := AsyncWaveState.init (initArchRegs { userData := [0, 0, 0x1000], tgidX := 0 })
    runAsyncTrace vram [badSmemNonzeroWaitCode] init [.step [], .step [], .step []] =
      some (.error .unwaitedLgkmHazard) := by
  refine ⟨by decide, ?_⟩
  let init := AsyncWaveState.init (initArchRegs { userData := [0, 0, 0x1000], tgidX := 0 })
  let vals := ((List.range 4).map (fun j => ((4096 : UInt64) + (0 + 4 * j).toUInt64) >>> 2)).map vram
  let a1 : AsyncWaveState := {
    init with
    log := { reads := (List.range 4).map (fun j => ((4096 : UInt64) + (0 + 4 * j).toUInt64) >>> 2) }
    lgkmQueue := { smemSet := [⟨0, vals⟩] }
  }
  have h1 : asyncStepWave vram [badSmemNonzeroWaitCode] init (.step []) =
      some (.ok ([.next (.wait 0xc17f) (.next (.buffer false 1 2 0 0 4 0) .stop)], a1)) := by
    dsimp only [badSmemNonzeroWaitCode, asyncStepWave, asyncIssueInst, init, AsyncWaveState.init,
      initArchRegs, AsyncWaveState.vmPendingRegs, AsyncWaveState.lgkmPendingRegs, isVmemOrGlobal,
      evalInstCore, a1, vals]
    have hb : (join64 4096 0).toNat % 4 = 0 := by decide
    have hj : join64 4096 0 = (4096 : UInt64) := by decide
    simp [hb, hj, Option.map, Except.map]
  have h2 : asyncStepWave vram [.next (.wait 0xc17f) (.next (.buffer false 1 2 0 0 4 0) .stop)] a1 (.step []) =
      some (.ok ([.next (.buffer false 1 2 0 0 4 0) .stop], a1)) := by
    dsimp only [asyncStepWave, asyncIssueInst, execAsyncWaitcnt, a1, init, AsyncWaveState.init]
    have hlg : (bits 0xc17f 8 6 == 0) = false := by decide
    simp only [hlg, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Bool.not_true,
      List.length_nil, Nat.zero_sub, drainVmFifo, drainLdsFifo, Option.map_some, Except.map]
  have h3 : asyncStepWave vram [.next (.buffer false 1 2 0 0 4 0) .stop] a1 (.step []) =
      some (.error .unwaitedLgkmHazard) := by
    have hpend : a1.lgkmPendingRegs = [0, 1, 2, 3] := by
      simp [AsyncWaveState.lgkmPendingRegs, a1, SmemLoadEntry.regIds, vals]
      decide
    have hvm0 : a1.vmPendingRegs = [] := rfl
    have hhit : (([0, 1, 2, 3] : List Nat).any (Inst.buffer false 1 2 0 0 4 0).touches.contains) = true := by
      decide
    unfold asyncStepWave asyncIssueInst
    rw [hvm0, hpend]
    simp [hhit, Option.map, Except.map]
  change runAsyncTrace vram [badSmemNonzeroWaitCode] init [.step [], .step [], .step []] = _
  unfold runAsyncTrace; rw [h1]; dsimp only [bind, Option.bind]
  unfold runAsyncTrace; rw [h2]; dsimp only [bind, Option.bind]
  unfold runAsyncTrace; rw [h3]; rfl

/-! ## 5. Proof of `asyncWave_eq_syncWave_of_waitcnt` -/

/-- Flush all in-flight `vmQueue`, `ldsFifo`, and `smemSet` writes onto `ArchRegs`. -/
def flushArchRegs (a : AsyncWaveState) : ArchRegs :=
  let r1 := a.vmQueue.foldl (fun r e => setVgprBatch r e.dst e.execSnap e.vals) a.regs
  let r2 := a.lgkmQueue.ldsFifo.foldl (fun r e => setVgprBatch r e.dst e.execSnap e.vals) r1
  a.lgkmQueue.smemSet.foldl (fun r e => setSgprBatch r e.dst e.vals) r2

/-- Flush all in-flight `vsQueue` stores onto `gl0Dirty`. -/
def flushGl0Dirty (a : AsyncWaveState) : Gl0Dirty :=
  a.vsQueue.foldl (fun d e => gl0WriteBatch e.writes d) a.gl0Dirty

/-- Flush `AsyncWaveState` to its equivalent `SyncWaveState`. -/
def flushToSync (a : AsyncWaveState) : SyncWaveState :=
  { regs := flushArchRegs a, gl0Dirty := flushGl0Dirty a, log := a.log }

@[simp] theorem setSgpr_mask (r : ArchRegs) (d : Nat) (v : UInt32) :
    (setSgpr r d v).mask = r.mask := rfl
@[simp] theorem setSgpr_vgpr (r : ArchRegs) (d : Nat) (v : UInt32) :
    (setSgpr r d v).vgpr = r.vgpr := rfl
@[simp] theorem setSgpr_scc (r : ArchRegs) (d : Nat) (v : UInt32) :
    (setSgpr r d v).scc = r.scc := rfl
@[simp] theorem setSgpr_err (r : ArchRegs) (d : Nat) (v : UInt32) :
    (setSgpr r d v).err = r.err := rfl

@[simp] theorem setVgprMasked_sgpr (r : ArchRegs) (d : Nat) (ex : Lane → Bool) (v : Lane → UInt32) :
    (setVgprMasked r d ex v).sgpr = r.sgpr := rfl
@[simp] theorem setVgprMasked_mask (r : ArchRegs) (d : Nat) (ex : Lane → Bool) (v : Lane → UInt32) :
    (setVgprMasked r d ex v).mask = r.mask := rfl
@[simp] theorem setVgprMasked_scc (r : ArchRegs) (d : Nat) (ex : Lane → Bool) (v : Lane → UInt32) :
    (setVgprMasked r d ex v).scc = r.scc := rfl
@[simp] theorem setVgprMasked_err (r : ArchRegs) (d : Nat) (ex : Lane → Bool) (v : Lane → UInt32) :
    (setVgprMasked r d ex v).err = r.err := rfl

theorem setSgprBatch_props (r : ArchRegs) (dst : Nat) (vals : List UInt32) :
    (setSgprBatch r dst vals).vgpr = r.vgpr ∧
    (setSgprBatch r dst vals).mask = r.mask ∧
    (setSgprBatch r dst vals).scc = r.scc ∧
    (setSgprBatch r dst vals).err = r.err ∧
    (∀ k, (∀ j < vals.length, k ≠ dst + j) → (setSgprBatch r dst vals).sgpr k = r.sgpr k) := by
  unfold setSgprBatch
  suffices ∀ (idxs : List Nat) (acc : ArchRegs),
      (∀ j ∈ idxs, j < vals.length) →
      let out := idxs.foldl (fun a j => setSgpr a (dst + j) (vals[j]?.getD 0)) acc
      out.vgpr = acc.vgpr ∧ out.mask = acc.mask ∧ out.scc = acc.scc ∧ out.err = acc.err ∧
      (∀ k, (∀ j < vals.length, k ≠ dst + j) → out.sgpr k = acc.sgpr k) by
    exact this (List.range vals.length) r (fun j hj => List.mem_range.mp hj)
  intro idxs
  induction idxs with
  | nil => intro acc _; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons j js ih =>
    intro acc hlt
    have hj : j < vals.length := hlt j (by simp)
    have ⟨h1, h2, h3, h4, h5⟩ := ih (setSgpr acc (dst + j) (vals[j]?.getD 0))
      (fun m hm => hlt m (by simp [hm]))
    refine ⟨h1, h2, h3, h4, fun k hk => ?_⟩
    simp only [List.foldl_cons]
    rw [h5 k hk]
    simp only [setSgpr, beq_iff_eq]
    rw [ite_eq_right (hk j hj)]

theorem setVgprBatch_props (r : ArchRegs) (dst : Nat) (ex : Lane → Bool)
    (vals : List (Lane → UInt32)) :
    (setVgprBatch r dst ex vals).sgpr = r.sgpr ∧
    (setVgprBatch r dst ex vals).mask = r.mask ∧
    (setVgprBatch r dst ex vals).scc = r.scc ∧
    (setVgprBatch r dst ex vals).err = r.err ∧
    (∀ k, (∀ j < vals.length, k ≠ dst + j) → (setVgprBatch r dst ex vals).vgpr k = r.vgpr k) := by
  unfold setVgprBatch
  suffices ∀ (idxs : List Nat) (acc : ArchRegs),
      (∀ j ∈ idxs, j < vals.length) →
      let out := idxs.foldl (fun a j => setVgprMasked a (dst + j) ex (vals[j]?.getD (fun _ => 0))) acc
      out.sgpr = acc.sgpr ∧ out.mask = acc.mask ∧ out.scc = acc.scc ∧ out.err = acc.err ∧
      (∀ k, (∀ j < vals.length, k ≠ dst + j) → out.vgpr k = acc.vgpr k) by
    exact this (List.range vals.length) r (fun j hj => List.mem_range.mp hj)
  intro idxs
  induction idxs with
  | nil => intro acc _; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons j js ih =>
    intro acc hlt
    have hj : j < vals.length := hlt j (by simp)
    have ⟨h1, h2, h3, h4, h5⟩ := ih (setVgprMasked acc (dst + j) ex (vals[j]?.getD (fun _ => 0)))
      (fun m hm => hlt m (by simp [hm]))
    refine ⟨h1, h2, h3, h4, fun k hk => ?_⟩
    simp only [List.foldl_cons]
    rw [h5 k hk]
    funext i
    simp only [setVgprMasked, beq_iff_eq]
    rw [ite_eq_right (hk j hj)]

/-- Commutativity of two SGPR batch writes with disjoint destination ranges. -/
theorem setSgprBatch_comm (r : ArchRegs) (d1 : Nat) (v1 : List UInt32) (d2 : Nat) (v2 : List UInt32)
    (hdisj : ∀ x ∈ (SmemLoadEntry.mk d1 v1).regIds, x ∉ (SmemLoadEntry.mk d2 v2).regIds) :
    setSgprBatch (setSgprBatch r d1 v1) d2 v2 = setSgprBatch (setSgprBatch r d2 v2) d1 v1 := by
  have hneq : ∀ j1 < v1.length, ∀ j2 < v2.length, d1 + j1 ≠ d2 + j2 := by
    intro j1 hj1 j2 hj2 heq
    apply hdisj (d1 + j1)
    · simp only [SmemLoadEntry.regIds, List.mem_map, List.mem_range]; exact ⟨j1, hj1, rfl⟩
    · simp only [SmemLoadEntry.regIds, List.mem_map, List.mem_range]; exact ⟨j2, hj2, heq.symm⟩
  have p1 := setSgprBatch_props r d1 v1
  have p2 := setSgprBatch_props r d2 v2
  have p12 := setSgprBatch_props (setSgprBatch r d1 v1) d2 v2
  have p21 := setSgprBatch_props (setSgprBatch r d2 v2) d1 v1
  cases hL : setSgprBatch (setSgprBatch r d1 v1) d2 v2
  cases hR : setSgprBatch (setSgprBatch r d2 v2) d1 v1
  have hv : (setSgprBatch (setSgprBatch r d1 v1) d2 v2).vgpr = (setSgprBatch (setSgprBatch r d2 v2) d1 v1).vgpr := by
    rw [p12.1, p1.1, p21.1, p2.1]
  have hm : (setSgprBatch (setSgprBatch r d1 v1) d2 v2).mask = (setSgprBatch (setSgprBatch r d2 v2) d1 v1).mask := by
    rw [p12.2.1, p1.2.1, p21.2.1, p2.2.1]
  have hscc : (setSgprBatch (setSgprBatch r d1 v1) d2 v2).scc = (setSgprBatch (setSgprBatch r d2 v2) d1 v1).scc := by
    rw [p12.2.2.1, p1.2.2.1, p21.2.2.1, p2.2.2.1]
  have herr : (setSgprBatch (setSgprBatch r d1 v1) d2 v2).err = (setSgprBatch (setSgprBatch r d2 v2) d1 v1).err := by
    rw [p12.2.2.2.1, p1.2.2.2.1, p21.2.2.2.1, p2.2.2.2.1]
  have hsg : (setSgprBatch (setSgprBatch r d1 v1) d2 v2).sgpr = (setSgprBatch (setSgprBatch r d2 v2) d1 v1).sgpr := by
    funext k
    by_cases hk2 : ∃ j2 < v2.length, k = d2 + j2
    · obtain ⟨j2, hj2, rfl⟩ := hk2
      have hnot1 : ∀ j1 < v1.length, d2 + j2 ≠ d1 + j1 := fun j1 hj1 h => hneq j1 hj1 j2 hj2 h.symm
      rw [p21.2.2.2.2 (d2 + j2) hnot1]
      -- On `(d2 + j2)`, `setSgprBatch _ d2 v2` depends only on `v2`, not the base `sgpr`!
      suffices ∀ a b : ArchRegs, (setSgprBatch a d2 v2).sgpr (d2 + j2) = (setSgprBatch b d2 v2).sgpr (d2 + j2) from
        this _ _
      intro a b
      unfold setSgprBatch
      suffices ∀ (idxs : List Nat) (x y : ArchRegs),
          (j2 ∈ idxs ∨ x.sgpr (d2 + j2) = y.sgpr (d2 + j2)) →
          (idxs.foldl (fun acc j => setSgpr acc (d2 + j) (v2[j]?.getD 0)) x).sgpr (d2 + j2) =
          (idxs.foldl (fun acc j => setSgpr acc (d2 + j) (v2[j]?.getD 0)) y).sgpr (d2 + j2) by
        exact this (List.range v2.length) a b (Or.inl (List.mem_range.mpr hj2))
      intro idxs
      induction idxs with
      | nil => intro x y h; rcases h with h | h <;> simp_all
      | cons m ms ih =>
        intro x y h
        apply ih
        rcases h with h | h
        · rcases List.mem_cons.mp h with rfl | hm
          · right; simp [setSgpr]
          · left; exact hm
        · right; simp [setSgpr, h]
    · have hnot2 : ∀ j2 < v2.length, k ≠ d2 + j2 := fun j2 hj2 he => hk2 ⟨j2, hj2, he⟩
      rw [p12.2.2.2.2 k hnot2]
      by_cases hk1 : ∃ j1 < v1.length, k = d1 + j1
      · obtain ⟨j1, hj1, rfl⟩ := hk1
        suffices ∀ a b : ArchRegs, (setSgprBatch a d1 v1).sgpr (d1 + j1) = (setSgprBatch b d1 v1).sgpr (d1 + j1) from
          this _ _
        intro a b
        unfold setSgprBatch
        suffices ∀ (idxs : List Nat) (x y : ArchRegs),
            (j1 ∈ idxs ∨ x.sgpr (d1 + j1) = y.sgpr (d1 + j1)) →
            (idxs.foldl (fun acc j => setSgpr acc (d1 + j) (v1[j]?.getD 0)) x).sgpr (d1 + j1) =
            (idxs.foldl (fun acc j => setSgpr acc (d1 + j) (v1[j]?.getD 0)) y).sgpr (d1 + j1) by
          exact this (List.range v1.length) a b (Or.inl (List.mem_range.mpr hj1))
        intro idxs
        induction idxs with
        | nil => intro x y h; rcases h with h | h <;> simp_all
        | cons m ms ih =>
          intro x y h
          apply ih
          rcases h with h | h
          · rcases List.mem_cons.mp h with rfl | hm
            · right; simp [setSgpr]
            · left; exact hm
          · right; simp [setSgpr, h]
      · have hnot1 : ∀ j1 < v1.length, k ≠ d1 + j1 := fun j1 hj1 he => hk1 ⟨j1, hj1, he⟩
        rw [p1.2.2.2.2 k hnot1, p21.2.2.2.2 k hnot1, p2.2.2.2.2 k hnot2]
  rw [hL, hR] at hv hm hscc herr hsg
  simp only at hv hm hscc herr hsg
  subst hv hm hscc herr hsg
  rfl

/-- Commutativity of any SGPR batch write with any VGPR batch write (disjoint register files!). -/
theorem setSgprBatch_setVgprBatch_comm (r : ArchRegs) (ds : Nat) (vs : List UInt32)
    (dv : Nat) (ex : Lane → Bool) (vv : List (Lane → UInt32)) :
    setSgprBatch (setVgprBatch r dv ex vv) ds vs =
    setVgprBatch (setSgprBatch r ds vs) dv ex vv := by
  have ps1 := setSgprBatch_props (setVgprBatch r dv ex vv) ds vs
  have pv1 := setVgprBatch_props r dv ex vv
  have pv2 := setVgprBatch_props (setSgprBatch r ds vs) dv ex vv
  have ps2 := setSgprBatch_props r ds vs
  have hsg : (setSgprBatch (setVgprBatch r dv ex vv) ds vs).sgpr =
      (setVgprBatch (setSgprBatch r ds vs) dv ex vv).sgpr := by
    rw [pv2.1]
    suffices ∀ (a b : ArchRegs), a.sgpr = b.sgpr → (setSgprBatch a ds vs).sgpr = (setSgprBatch b ds vs).sgpr from
      this _ _ pv1.1
    intro a b hab
    unfold setSgprBatch
    suffices ∀ (idxs : List Nat) (x y : ArchRegs), x.sgpr = y.sgpr →
        (idxs.foldl (fun acc j => setSgpr acc (ds + j) (vs[j]?.getD 0)) x).sgpr =
        (idxs.foldl (fun acc j => setSgpr acc (ds + j) (vs[j]?.getD 0)) y).sgpr from
      this _ a b hab
    intro idxs
    induction idxs with
    | nil => intro x y h; exact h
    | cons j js ih => intro x y h; apply ih; funext k; simp [setSgpr, h]
  have hvg : (setSgprBatch (setVgprBatch r dv ex vv) ds vs).vgpr =
      (setVgprBatch (setSgprBatch r ds vs) dv ex vv).vgpr := by
    rw [ps1.1]
    suffices ∀ (a b : ArchRegs), a.vgpr = b.vgpr → (setVgprBatch a dv ex vv).vgpr = (setVgprBatch b dv ex vv).vgpr from
      this _ _ ps2.1.symm
    intro a b hab
    unfold setVgprBatch
    suffices ∀ (idxs : List Nat) (x y : ArchRegs), x.vgpr = y.vgpr →
        (idxs.foldl (fun acc j => setVgprMasked acc (dv + j) ex (vv[j]?.getD (fun _ => 0))) x).vgpr =
        (idxs.foldl (fun acc j => setVgprMasked acc (dv + j) ex (vv[j]?.getD (fun _ => 0))) y).vgpr from
      this _ a b hab
    intro idxs
    induction idxs with
    | nil => intro x y h; exact h
    | cons j js ih => intro x y h; apply ih; funext k i; simp [setVgprMasked, h]
  have hm : (setSgprBatch (setVgprBatch r dv ex vv) ds vs).mask =
      (setVgprBatch (setSgprBatch r ds vs) dv ex vv).mask := by
    rw [ps1.2.1, pv1.2.1, pv2.2.1, ps2.2.1]
  have hscc : (setSgprBatch (setVgprBatch r dv ex vv) ds vs).scc =
      (setVgprBatch (setSgprBatch r ds vs) dv ex vv).scc := by
    rw [ps1.2.2.1, pv1.2.2.1, pv2.2.2.1, ps2.2.2.1]
  have herr : (setSgprBatch (setVgprBatch r dv ex vv) ds vs).err =
      (setVgprBatch (setSgprBatch r ds vs) dv ex vv).err := by
    rw [ps1.2.2.2.1, pv1.2.2.2.1, pv2.2.2.2.1, ps2.2.2.2.1]
  cases hL : setSgprBatch (setVgprBatch r dv ex vv) ds vs
  cases hR : setVgprBatch (setSgprBatch r ds vs) dv ex vv
  rw [hL, hR] at hsg hvg hm hscc herr
  simp only at hsg hvg hm hscc herr
  subst hsg hvg hm hscc herr
  rfl

/-- Pairwise disjointness of SGPR ranges in `smemSet` (maintained by WAW hazard refusal!). -/
inductive SmemPairwiseDisjoint : List SmemLoadEntry → Prop where
  | nil : SmemPairwiseDisjoint []
  | cons {e : SmemLoadEntry} {es : List SmemLoadEntry}
      (hhead : ∀ e' ∈ es, ∀ x ∈ e.regIds, x ∉ e'.regIds)
      (htail : SmemPairwiseDisjoint es) :
      SmemPairwiseDisjoint (e :: es)

theorem smemPairwiseDisjoint_append (es : List SmemLoadEntry) (e : SmemLoadEntry)
    (hpd : SmemPairwiseDisjoint es)
    (hfresh : ∀ e' ∈ es, ∀ x ∈ e'.regIds, x ∉ e.regIds) :
    SmemPairwiseDisjoint (es ++ [e]) := by
  induction hpd with
  | nil =>
    exact .cons (fun _ hm => nomatch hm) .nil
  | @cons hd tl hhd htl ih =>
    refine .cons ?_ (ih (fun e' he' => hfresh e' (List.mem_cons_of_mem _ he')))
    intro e' he' x hx
    rcases List.mem_append.mp he' with h1 | h2
    · exact hhd e' h1 x hx
    · simp only [List.mem_singleton] at h2
      subst h2
      intro hxe
      exact hfresh hd List.mem_cons_self x hx hxe

/-- Out-of-order removal from a pairwise-disjoint `smemSet` commutes with folding `setSgprBatch`
    and preserves `SmemPairwiseDisjoint`! -/
theorem removeAtIdx_smem_flush (es : List SmemLoadEntry) (idx : Nat)
    (picked : SmemLoadEntry) (rest : List SmemLoadEntry)
    (hpd : SmemPairwiseDisjoint es)
    (hrem : removeAtIdx es idx = some (picked, rest)) :
    SmemPairwiseDisjoint rest ∧
    (∀ e' ∈ rest, e' ∈ es) ∧
    (∀ r : ArchRegs,
      rest.foldl (fun acc e => setSgprBatch acc e.dst e.vals) (setSgprBatch r picked.dst picked.vals) =
      es.foldl (fun acc e => setSgprBatch acc e.dst e.vals) r) := by
  induction es generalizing idx rest with
  | nil => simp [removeAtIdx] at hrem
  | cons hd tl ih =>
    cases hpd with
    | cons hhd htl =>
      cases idx with
      | zero =>
        simp only [removeAtIdx, Option.some.injEq, Prod.mk.injEq] at hrem
        rcases hrem with ⟨rfl, rfl⟩
        exact ⟨htl, fun e' h => List.mem_cons_of_mem _ h, fun _ => rfl⟩
      | succ n =>
        simp only [removeAtIdx] at hrem
        cases hr : removeAtIdx tl n with
        | none => simp [hr] at hrem
        | some pair =>
          rcases pair with ⟨p2, restTl⟩
          simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrem
          obtain ⟨hpEq, rfl⟩ := hrem
          subst p2
          have ⟨hpdRest, hsub, hfold⟩ := ih n restTl htl hr
          have hpickedMem : picked ∈ tl := by
            clear ih hfold hpdRest hsub hhd htl
            induction tl generalizing n restTl with
            | nil => simp [removeAtIdx] at hr
            | cons a as iht =>
              cases n with
              | zero =>
                simp only [removeAtIdx, Option.some.injEq, Prod.mk.injEq] at hr
                rcases hr with ⟨rfl, _⟩; exact List.mem_cons_self
              | succ m =>
                simp only [removeAtIdx] at hr
                cases hm : removeAtIdx as m with
                | none => simp [hm] at hr
                | some q =>
                  rcases q with ⟨q1, q2⟩
                  simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
                  rcases hr with ⟨rfl, _⟩
                  exact List.mem_cons_of_mem _ (iht m q2 hm)
          refine ⟨.cons (fun e' he' => hhd e' (hsub e' he')) hpdRest,
                  fun e' he' => ?_,
                  fun r => ?_⟩
          · rcases List.mem_cons.mp he' with rfl | h
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hsub e' h)
          · simp only [List.foldl_cons]
            rw [setSgprBatch_comm r picked.dst picked.vals hd.dst hd.vals
                (fun x hxp hxhd => hhd picked hpickedMem x hxhd hxp)]
            exact hfold (setSgprBatch r hd.dst hd.vals)

theorem flushArchRegs_props (a : AsyncWaveState) :
    (flushArchRegs a).mask = a.regs.mask ∧
    (flushArchRegs a).scc = a.regs.scc ∧
    (flushArchRegs a).err = a.regs.err ∧
    (∀ k, k ∉ a.lgkmQueue.smemSet.flatMap SmemLoadEntry.regIds →
      (flushArchRegs a).sgpr k = a.regs.sgpr k) ∧
    (∀ v, (256 + v) ∉ (a.vmPendingRegs ++ a.lgkmQueue.ldsFifo.flatMap LdsLoadEntry.regIds) →
      (flushArchRegs a).vgpr v = a.regs.vgpr v) := by
  unfold flushArchRegs
  have hvm : ∀ (qs : List VmemLoadEntry) (r : ArchRegs),
      let out := qs.foldl (fun acc e => setVgprBatch acc e.dst e.execSnap e.vals) r
      out.sgpr = r.sgpr ∧ out.mask = r.mask ∧ out.scc = r.scc ∧ out.err = r.err ∧
      (∀ v, (256 + v) ∉ qs.flatMap VmemLoadEntry.regIds → out.vgpr v = r.vgpr v) := by
    intro qs
    induction qs with
    | nil => intro r; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    | cons e es ih =>
      intro r
      have pe := setVgprBatch_props r e.dst e.execSnap e.vals
      have pi := ih (setVgprBatch r e.dst e.execSnap e.vals)
      refine ⟨pi.1.trans pe.1, pi.2.1.trans pe.2.1, pi.2.2.1.trans pe.2.2.1,
              pi.2.2.2.1.trans pe.2.2.2.1, fun v hv => ?_⟩
      simp only [List.flatMap_cons, List.mem_append, not_or] at hv
      simp only [List.foldl_cons]
      rw [pi.2.2.2.2 v hv.2]
      apply pe.2.2.2.2 v
      intro j hj hveq
      apply hv.1
      simp only [VmemLoadEntry.regIds, List.mem_map, List.mem_range]
      exact ⟨j, hj, by omega⟩
  have hlds : ∀ (qs : List LdsLoadEntry) (r : ArchRegs),
      let out := qs.foldl (fun acc e => setVgprBatch acc e.dst e.execSnap e.vals) r
      out.sgpr = r.sgpr ∧ out.mask = r.mask ∧ out.scc = r.scc ∧ out.err = r.err ∧
      (∀ v, (256 + v) ∉ qs.flatMap LdsLoadEntry.regIds → out.vgpr v = r.vgpr v) := by
    intro qs
    induction qs with
    | nil => intro r; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    | cons e es ih =>
      intro r
      have pe := setVgprBatch_props r e.dst e.execSnap e.vals
      have pi := ih (setVgprBatch r e.dst e.execSnap e.vals)
      refine ⟨pi.1.trans pe.1, pi.2.1.trans pe.2.1, pi.2.2.1.trans pe.2.2.1,
              pi.2.2.2.1.trans pe.2.2.2.1, fun v hv => ?_⟩
      simp only [List.flatMap_cons, List.mem_append, not_or] at hv
      simp only [List.foldl_cons]
      rw [pi.2.2.2.2 v hv.2]
      apply pe.2.2.2.2 v
      intro j hj hveq
      apply hv.1
      simp only [LdsLoadEntry.regIds, List.mem_map, List.mem_range]
      exact ⟨j, hj, by omega⟩
  have hsmem : ∀ (qs : List SmemLoadEntry) (r : ArchRegs),
      let out := qs.foldl (fun acc e => setSgprBatch acc e.dst e.vals) r
      out.vgpr = r.vgpr ∧ out.mask = r.mask ∧ out.scc = r.scc ∧ out.err = r.err ∧
      (∀ k, k ∉ qs.flatMap SmemLoadEntry.regIds → out.sgpr k = r.sgpr k) := by
    intro qs
    induction qs with
    | nil => intro r; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    | cons e es ih =>
      intro r
      have pe := setSgprBatch_props r e.dst e.vals
      have pi := ih (setSgprBatch r e.dst e.vals)
      refine ⟨pi.1.trans pe.1, pi.2.1.trans pe.2.1, pi.2.2.1.trans pe.2.2.1,
              pi.2.2.2.1.trans pe.2.2.2.1, fun k hk => ?_⟩
      simp only [List.flatMap_cons, List.mem_append, not_or] at hk
      simp only [List.foldl_cons]
      rw [pi.2.2.2.2 k hk.2]
      apply pe.2.2.2.2 k
      intro j hj hkeq
      apply hk.1
      simp only [SmemLoadEntry.regIds, List.mem_map, List.mem_range]
      exact ⟨j, hj, hkeq.symm⟩
  let r1 := a.vmQueue.foldl (fun r e => setVgprBatch r e.dst e.execSnap e.vals) a.regs
  let r2 := a.lgkmQueue.ldsFifo.foldl (fun r e => setVgprBatch r e.dst e.execSnap e.vals) r1
  have p1 := hvm a.vmQueue a.regs
  have p2 := hlds a.lgkmQueue.ldsFifo r1
  have p3 := hsmem a.lgkmQueue.smemSet r2
  refine ⟨p3.2.1.trans (p2.2.1.trans p1.2.1),
          p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1),
          p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1),
          fun k hk => (p3.2.2.2.2 k hk).trans (p2.1.trans p1.1 ▸ rfl),
          fun v hv => ?_⟩
  simp only [List.mem_append, not_or] at hv
  rw [p3.1, p2.2.2.2.2 v hv.2, p1.2.2.2.2 v hv.1]

/-- Branch conditions (`EXEC`, `VCC`, `SCC`) are completely invariant under pending loads. -/
theorem evalCond_flush (a : AsyncWaveState) (c : Cond) :
    evalCond (flushArchRegs a) c = evalCond a.regs c := by
  have ⟨hmask, hscc, _, _, _⟩ := flushArchRegs_props a
  cases c <;> simp [evalCond, hmask, hscc]

/-- Subsumption order on static `Waitcnt` scoreboards. -/
def Pending.Le (p₁ p₂ : Pending) : Prop :=
  (∀ r, r ∈ p₁.regs → r ∈ p₂.regs) ∧ (p₁.stores = true → p₂.stores = true)

theorem Pending.Le.refl (p : Pending) : p.Le p := ⟨fun _ h => h, fun h => h⟩

theorem Pending.Le.trans {p₁ p₂ p₃ : Pending} (h12 : p₁.Le p₂) (h23 : p₂.Le p₃) : p₁.Le p₃ :=
  ⟨fun r hr => h23.1 r (h12.1 r hr), fun hs => h23.2 (h12.2 hs)⟩

private theorem mem_eraseDups_iff (xs : List Nat) (x : Nat) :
    x ∈ xs.eraseDups ↔ x ∈ xs := by
  unfold List.eraseDups List.eraseDupsBy
  suffices ∀ (ys acc : List Nat),
      x ∈ List.eraseDupsBy.loop (· == ·) ys acc ↔ (x ∈ ys ∨ x ∈ acc) by
    simpa [List.mem_reverse] using this xs []
  intro ys
  induction ys with
  | nil =>
    intro acc
    simp [List.eraseDupsBy.loop, List.mem_reverse]
  | cons y ys ih =>
    intro acc
    simp only [List.eraseDupsBy.loop]
    split
    · rename_i hcontains
      rw [ih acc]
      obtain ⟨z, hzmem, hzeq⟩ := List.any_eq_true.mp hcontains
      have hyacc : y ∈ acc := (beq_iff_eq.mp hzeq) ▸ hzmem
      constructor
      · rintro (h | h)
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h
      · rintro (h | h)
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inr hyacc
          · exact Or.inl h'
        · exact Or.inr h
    · rw [ih (y :: acc)]
      simp [List.mem_cons, or_assoc, or_left_comm]

theorem Pending.le_join_left (p q : Pending) : p.Le (p.join q) := by
  refine ⟨fun r hr => ?_, fun hs => by simp [Pending.join, hs]⟩
  simp only [Pending.join, mem_eraseDups_iff, List.mem_append]
  exact Or.inl hr

theorem Pending.le_join_right (p q : Pending) : q.Le (p.join q) := by
  refine ⟨fun r hr => ?_, fun hs => by simp [Pending.join, hs]⟩
  simp only [Pending.join, mem_eraseDups_iff, List.mem_append]
  exact Or.inr hr

/-- Asynchronous-to-synchronous simulation invariant parameterized by `Waitcnt`'s `Pending` state.
    Note that `Decode` admits no LDS instructions (`ldsFifo = []` throughout decoded `Code`),
    while `smemSet` holds pending SMEM loads (`< 256`) and `vmQueue` holds pending VMEM loads (`≥ 256`). -/
structure AsyncSyncInv (p : Pending) (a : AsyncWaveState) (s : SyncWaveState) : Prop where
  flush_eq      : flushToSync a = s
  lds_empty     : a.lgkmQueue.ldsFifo = []
  vm_nonempty   : ∀ e ∈ a.vmQueue, 0 < e.vals.length
  smem_nonempty : ∀ e ∈ a.lgkmQueue.smemSet, 0 < e.vals.length
  vm_covered    : ∀ r ∈ a.vmPendingRegs, r ∈ p.regs
  smem_covered  : ∀ r ∈ a.lgkmQueue.smemSet.flatMap SmemLoadEntry.regIds, r ∈ p.regs ∧ r < 256
  smem_disj     : SmemPairwiseDisjoint a.lgkmQueue.smemSet
  vs_covered    : a.vsQueue ≠ [] → p.stores = true

theorem AsyncSyncInv.mono {p₁ p₂ : Pending} {a : AsyncWaveState} {s : SyncWaveState}
    (h : AsyncSyncInv p₁ a s) (hle : p₁.Le p₂) : AsyncSyncInv p₂ a s where
  flush_eq      := h.flush_eq
  lds_empty     := h.lds_empty
  vm_nonempty   := h.vm_nonempty
  smem_nonempty := h.smem_nonempty
  vm_covered    := fun r hr => hle.1 r (h.vm_covered r hr)
  smem_covered  := fun r hr => ⟨hle.1 r (h.smem_covered r hr).1, (h.smem_covered r hr).2⟩
  smem_disj     := h.smem_disj
  vs_covered    := fun hne => hle.2 (h.vs_covered hne)

theorem AsyncSyncInv.init (r : ArchRegs) :
    AsyncSyncInv {} (AsyncWaveState.init r) (SyncWaveState.init r) where
  flush_eq      := rfl
  lds_empty     := rfl
  vm_nonempty   := fun _ h => nomatch h
  smem_nonempty := fun _ h => nomatch h
  vm_covered    := fun _ h => nomatch h
  smem_covered  := fun _ h => nomatch h
  smem_disj     := .nil
  vs_covered    := fun h => False.elim (h rfl)

/-- When the static scoreboard `p` is empty at program exit, all hardware queues in `a` are empty
    and `a` agrees directly with `s` without needing any artificial post-flush. -/
theorem AsyncSyncInv.queues_empty_of_pending_empty {p : Pending} {a : AsyncWaveState} {s : SyncWaveState}
    (hinv : AsyncSyncInv p a s) (hregs : p.regs = []) (hstores : p.stores = false) :
    a.queuesEmpty = true ∧ a.regs = s.regs ∧ a.gl0Dirty = s.gl0Dirty ∧ a.log = s.log := by
  have hvm : a.vmQueue = [] := by
    cases hq : a.vmQueue with
    | nil => rfl
    | cons e es =>
      have hpos : 0 < e.vals.length := hinv.vm_nonempty e (by simp [hq])
      have hmem : 256 + e.dst + 0 ∈ a.vmPendingRegs := by
        simp only [AsyncWaveState.vmPendingRegs, hq, List.flatMap_cons, List.mem_append]
        left
        simp only [VmemLoadEntry.regIds, List.mem_map, List.mem_range]
        exact ⟨0, hpos, rfl⟩
      have hc := hinv.vm_covered _ hmem
      simp [hregs] at hc
  have hsmem : a.lgkmQueue.smemSet = [] := by
    cases hq : a.lgkmQueue.smemSet with
    | nil => rfl
    | cons e es =>
      have hpos : 0 < e.vals.length := hinv.smem_nonempty e (by simp [hq])
      have hmem : e.dst + 0 ∈ a.lgkmQueue.smemSet.flatMap SmemLoadEntry.regIds := by
        simp only [hq, List.flatMap_cons, List.mem_append]
        left
        simp only [SmemLoadEntry.regIds, List.mem_map, List.mem_range]
        exact ⟨0, hpos, rfl⟩
      have hc := (hinv.smem_covered _ hmem).1
      simp [hregs] at hc
  have hvs : a.vsQueue = [] := by
    cases hq : a.vsQueue with
    | nil => rfl
    | cons e es =>
      have hc := hinv.vs_covered (by simp [hq])
      rw [hstores] at hc
      contradiction
  have hlds : a.lgkmQueue.ldsFifo = [] := hinv.lds_empty
  have hqe : a.queuesEmpty = true := by
    simp [AsyncWaveState.queuesEmpty, hvm, hlds, hsmem, hvs]
  have hfl : flushToSync a = { regs := a.regs, gl0Dirty := a.gl0Dirty, log := a.log } := by
    simp [flushToSync, flushArchRegs, flushGl0Dirty, hvm, hlds, hsmem, hvs]
  rw [← hinv.flush_eq, hfl]
  exact ⟨hqe, rfl, rfl, rfl⟩

private theorem foldl_vgpr_setSgprBatch_comm (qs : List VmemLoadEntry) (r : ArchRegs)
    (ds : Nat) (vs : List UInt32) :
    qs.foldl (fun acc e => setVgprBatch acc e.dst e.execSnap e.vals) (setSgprBatch r ds vs) =
    setSgprBatch (qs.foldl (fun acc e => setVgprBatch acc e.dst e.execSnap e.vals) r) ds vs := by
  induction qs generalizing r with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [← setSgprBatch_setVgprBatch_comm, ih]

/-- Spontaneous background hardware completion preserves `AsyncSyncInv`. -/
theorem AsyncSyncInv.bg_step {p : Pending} {a a' : AsyncWaveState} {s : SyncWaveState}
    {ev : BgCompletion} (hinv : AsyncSyncInv p a s)
    (hbg : applyBgCompletion a ev = some a') : AsyncSyncInv p a' s := by
  cases ev with
  | vm =>
    unfold applyBgCompletion at hbg
    cases hq : a.vmQueue with
    | nil => simp [hq] at hbg
    | cons e rest =>
      simp only [hq, Option.some.injEq] at hbg
      subst hbg
      refine ⟨?_, hinv.lds_empty,
              fun e' he' => hinv.vm_nonempty e' (by simp [hq, he']),
              hinv.smem_nonempty,
              fun r hr => hinv.vm_covered r (by
                simp only [AsyncWaveState.vmPendingRegs, hq, List.flatMap_cons, List.mem_append] at hr ⊢
                exact Or.inr hr),
              hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩
      rw [← hinv.flush_eq]
      simp [flushToSync, flushArchRegs, flushGl0Dirty, hq]
  | lds =>
    unfold applyBgCompletion at hbg
    simp [hinv.lds_empty] at hbg
  | smem idx =>
    unfold applyBgCompletion at hbg
    cases hrem : removeAtIdx a.lgkmQueue.smemSet idx with
    | none => simp [hrem] at hbg
    | some pair =>
      rcases pair with ⟨e, rest⟩
      simp only [hrem, Option.some.injEq] at hbg
      subst hbg
      obtain ⟨hdisjRest, hsubRest, hfoldRest⟩ := removeAtIdx_smem_flush _ idx e rest hinv.smem_disj hrem
      refine ⟨?_, hinv.lds_empty, hinv.vm_nonempty,
              fun e' he' => hinv.smem_nonempty e' (hsubRest e' he'),
              hinv.vm_covered,
              fun r hr => ?_,
              hdisjRest, hinv.vs_covered⟩
      · rw [← hinv.flush_eq]
        simp only [flushToSync, flushArchRegs, flushGl0Dirty, hinv.lds_empty, List.foldl_nil]
        rw [foldl_vgpr_setSgprBatch_comm, hfoldRest]
      · obtain ⟨e', he'mem, hre'⟩ := List.mem_flatMap.mp hr
        exact hinv.smem_covered r (List.mem_flatMap.mpr ⟨e', hsubRest e' he'mem, hre'⟩)
  | vs =>
    unfold applyBgCompletion at hbg
    cases hq : a.vsQueue with
    | nil => simp [hq] at hbg
    | cons e rest =>
      simp only [hq, Option.some.injEq] at hbg
      subst hbg
      refine ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj,
              fun hne => hinv.vs_covered (by simp [hq])⟩
      rw [← hinv.flush_eq]
      simp [flushToSync, flushArchRegs, flushGl0Dirty, hq]

theorem drainVmFifo_inv (n : Nat) {p : Pending} {a : AsyncWaveState} {s : SyncWaveState}
    (hinv : AsyncSyncInv p a s) : AsyncSyncInv p (drainVmFifo n a) s := by
  induction n generalizing a with
  | zero => exact hinv
  | succ k ih =>
    unfold drainVmFifo
    cases hq : a.vmQueue with
    | nil => exact hinv
    | cons e rest =>
      apply ih
      exact hinv.bg_step (ev := .vm) (by simp [applyBgCompletion, hq])

theorem drainVmFifo_all_empty (a : AsyncWaveState) :
    (drainVmFifo a.vmQueue.length a).vmQueue = [] := by
  generalize hn : a.vmQueue.length = n
  induction n generalizing a with
  | zero =>
    cases hq : a.vmQueue with
    | nil => simp [drainVmFifo, hq]
    | cons _ _ => simp [hq] at hn
  | succ k ih =>
    cases hq : a.vmQueue with
    | nil => simp [hq] at hn
    | cons e rest =>
      simp only [hq, List.length_cons, Nat.add_right_cancel_iff] at hn
      unfold drainVmFifo
      simp only [hq]
      exact ih _ hn

theorem drainLdsFifo_of_empty (n : Nat) (a : AsyncWaveState) (h : a.lgkmQueue.ldsFifo = []) :
    drainLdsFifo n a = a := by
  cases n <;> simp [drainLdsFifo, h]

theorem drainSmemOrder_inv (order : List Nat) {p : Pending} {a a' : AsyncWaveState} {s : SyncWaveState}
    (hinv : AsyncSyncInv p a s) (hd : drainSmemOrder order a = some a') :
    AsyncSyncInv p a' s ∧ a'.lgkmQueue.smemSet = [] := by
  induction order generalizing a with
  | nil =>
    unfold drainSmemOrder at hd
    split at hd
    · rename_i hemp
      simp only [Option.some.injEq] at hd
      subst hd
      exact ⟨hinv, List.isEmpty_iff.mp hemp⟩
    · simp at hd
  | cons idx rest ih =>
    unfold drainSmemOrder at hd
    cases hbg : applyBgCompletion a (.smem idx) with
    | none => simp [hbg, bind, Option.bind] at hd
    | some a1 =>
      simp only [hbg, bind, Option.bind] at hd
      exact ih (hinv.bg_step hbg) hd

theorem execAsyncWaitcnt_inv {p : Pending} {a a' : AsyncWaveState} {s : SyncWaveState}
    (imm : Nat) (smemOrder : List Nat)
    (hinv : AsyncSyncInv p a s)
    (hw : execAsyncWaitcnt a (bits imm 0 4 + 16 * bits imm 14 2) (bits imm 8 6) smemOrder = some a') :
    AsyncSyncInv (p.drain imm) a' s := by
  let vmLim := bits imm 0 4 + 16 * bits imm 14 2
  let lgLim := bits imm 8 6
  unfold execAsyncWaitcnt at hw
  change (let a1 := drainVmFifo (a.vmQueue.length - vmLim) a
          if lgLim == 0 then
            let a2 := drainLdsFifo a1.lgkmQueue.ldsFifo.length a1
            drainSmemOrder smemOrder a2
          else if !smemOrder.isEmpty then none
          else some (drainLdsFifo (a1.lgkmQueue.ldsFifo.length - (lgLim - a1.lgkmQueue.smemSet.length)) a1)) =
    some a' at hw
  let a1 := drainVmFifo (a.vmQueue.length - vmLim) a
  have hinv1 : AsyncSyncInv p a1 s := drainVmFifo_inv _ hinv
  have ha2eq : drainLdsFifo (drainVmFifo (a.vmQueue.length - vmLim) a).lgkmQueue.ldsFifo.length
      (drainVmFifo (a.vmQueue.length - vmLim) a) = a1 :=
    drainLdsFifo_of_empty _ _ hinv1.lds_empty
  by_cases hlg : lgLim == 0
  · simp only [hlg, ↓reduceIte] at hw
    rw [ha2eq] at hw
    obtain ⟨hinv', hsmemEmpty⟩ := drainSmemOrder_inv smemOrder hinv1 hw
    have hvm0 : vmLim = 0 → a'.vmQueue = [] := by
      intro hv0
      have ha1vm : a1.vmQueue = [] := by
        dsimp only [a1]
        rw [hv0, Nat.sub_zero]
        exact drainVmFifo_all_empty a
      -- `drainSmemOrder` does not modify `vmQueue`!
      suffices ∀ (ord : List Nat) (x y : AsyncWaveState),
          drainSmemOrder ord x = some y → y.vmQueue = x.vmQueue by
        rw [this smemOrder a1 a' hw, ha1vm]
      intro ord
      induction ord with
      | nil =>
        intro x y h; unfold drainSmemOrder at h; split at h <;> simp_all
      | cons idx rs iho =>
        intro x y h
        unfold drainSmemOrder at h
        cases hb : applyBgCompletion x (.smem idx) with
        | none => simp [hb, bind, Option.bind] at h
        | some x1 =>
          simp only [hb, bind, Option.bind] at h
          have hx1 : x1.vmQueue = x.vmQueue := by
            unfold applyBgCompletion at hb
            cases hr : removeAtIdx x.lgkmQueue.smemSet idx with
            | none => simp [hr] at hb
            | some pr =>
              rcases pr with ⟨e, rest⟩
              simp only [hr, Option.some.injEq] at hb
              subst hb; rfl
          exact (iho x1 y h).trans hx1
    refine ⟨hinv'.flush_eq, hinv'.lds_empty, hinv'.vm_nonempty, hinv'.smem_nonempty, ?_, ?_,
            hinv'.smem_disj, hinv'.vs_covered⟩
    · intro r hr
      have hrp : r ∈ p.regs := hinv'.vm_covered r hr
      have hr256 : r ≥ 256 := by
        obtain ⟨e, _, hre⟩ := List.mem_flatMap.mp hr
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hre
        omega
      have hvnz : (vmLim != 0) = true := by
        cases hvz : vmLim == 0
        · simp [bne_iff_ne]; intro h0; rw [h0] at hvz; simp at hvz
        · have := hvm0 (beq_iff_eq.mp hvz)
          simp [AsyncWaveState.vmPendingRegs, this] at hr
      simp [Pending.drain, List.mem_filter, hrp, hr256, vmLim, hvnz]
    · intro r hr
      simp [hsmemEmpty] at hr
  · simp only [hlg, Bool.false_eq_true, ↓reduceIte] at hw
    split at hw
    · simp at hw
    · rw [drainLdsFifo_of_empty _ _ hinv1.lds_empty] at hw
      simp only [Option.some.injEq] at hw
      subst hw
      have hvm0 : vmLim = 0 → a1.vmQueue = [] := by
        intro hv0; dsimp only [a1]; rw [hv0, Nat.sub_zero]; exact drainVmFifo_all_empty a
      refine ⟨hinv1.flush_eq, hinv1.lds_empty, hinv1.vm_nonempty, hinv1.smem_nonempty, ?_, ?_,
              hinv1.smem_disj, hinv1.vs_covered⟩
      · intro r hr
        have hrp : r ∈ p.regs := hinv1.vm_covered r hr
        have hr256 : r ≥ 256 := by
          obtain ⟨e, _, hre⟩ := List.mem_flatMap.mp hr
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hre
          omega
        have hvnz : (vmLim != 0) = true := by
          cases hvz : vmLim == 0
          · simp [bne_iff_ne]; intro h0; rw [h0] at hvz; simp at hvz
          · have := hvm0 (beq_iff_eq.mp hvz)
            simp [AsyncWaveState.vmPendingRegs, this] at hr
        simp [Pending.drain, List.mem_filter, hrp, hr256, vmLim, hvnz]
      · intro r hr
        obtain ⟨hrp, hrlt⟩ := hinv1.smem_covered r hr
        have hlgnz : (lgLim != 0) = true := by
          simp [bne_iff_ne]; intro h0; exact hlg (beq_iff_eq.mpr h0)
        have hnot256 : ¬(r ≥ 256) := by omega
        exact ⟨by simp [Pending.drain, List.mem_filter, hrp, hnot256, lgLim, hlgnz], hrlt⟩

theorem drainAllVs_inv {p : Pending} {a : AsyncWaveState} {s : SyncWaveState}
    (hinv : AsyncSyncInv p a s) :
    AsyncSyncInv { p with stores := false } (drainAllVs a) s where
  flush_eq := by
    rw [← hinv.flush_eq]
    simp [flushToSync, flushArchRegs, flushGl0Dirty, drainAllVs]
  lds_empty     := hinv.lds_empty
  vm_nonempty   := hinv.vm_nonempty
  smem_nonempty := hinv.smem_nonempty
  vm_covered    := hinv.vm_covered
  smem_covered  := hinv.smem_covered
  smem_disj     := hinv.smem_disj
  vs_covered    := fun h => False.elim (h rfl)

/-! ### Register-Update Commutation with `flushArchRegs` -/

private theorem setSgpr_comm_ne (r : ArchRegs) (d1 : Nat) (v1 : UInt32) (d2 : Nat) (v2 : UInt32)
    (hne : d1 ≠ d2) : setSgpr (setSgpr r d1 v1) d2 v2 = setSgpr (setSgpr r d2 v2) d1 v1 := by
  unfold setSgpr
  congr 1
  funext k
  by_cases h1 : k == d1 <;> by_cases h2 : k == d2
  · have e1 := beq_iff_eq.mp h1; have e2 := beq_iff_eq.mp h2; exact False.elim (hne (e1 ▸ e2))
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private theorem setVgprMasked_comm_ne (r : ArchRegs) (d1 : Nat) (ex1 : Lane → Bool) (v1 : Lane → UInt32)
    (d2 : Nat) (ex2 : Lane → Bool) (v2 : Lane → UInt32) (hne : d1 ≠ d2) :
    setVgprMasked (setVgprMasked r d1 ex1 v1) d2 ex2 v2 =
    setVgprMasked (setVgprMasked r d2 ex2 v2) d1 ex1 v1 := by
  unfold setVgprMasked
  congr 1
  funext k i
  by_cases h1 : k == d1 <;> by_cases h2 : k == d2
  · have e1 := beq_iff_eq.mp h1; have e2 := beq_iff_eq.mp h2; exact False.elim (hne (e1 ▸ e2))
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private theorem flushArchRegs_setSgpr (a : AsyncWaveState) (d : Nat) (v : UInt32)
    (hlds : a.lgkmQueue.ldsFifo = [])
    (hnot : d ∉ a.lgkmQueue.smemSet.flatMap SmemLoadEntry.regIds) :
    flushArchRegs { a with regs := setSgpr a.regs d v } = setSgpr (flushArchRegs a) d v := by
  have h1 : setSgpr a.regs d v = setSgprBatch a.regs d [v] := by
    simp [setSgprBatch, Nat.add_zero]
  have h2 : setSgpr (flushArchRegs a) d v = setSgprBatch (flushArchRegs a) d [v] := by
    simp [setSgprBatch, Nat.add_zero]
  rw [h1, h2]
  unfold flushArchRegs
  simp only [hlds, List.foldl_nil]
  rw [foldl_vgpr_setSgprBatch_comm]
  suffices ∀ (es : List SmemLoadEntry) (r : ArchRegs),
      d ∉ es.flatMap SmemLoadEntry.regIds →
      es.foldl (fun acc e => setSgprBatch acc e.dst e.vals) (setSgprBatch r d [v]) =
      setSgprBatch (es.foldl (fun acc e => setSgprBatch acc e.dst e.vals) r) d [v] by
    exact this a.lgkmQueue.smemSet _ hnot
  intro es
  induction es with
  | nil => intro r _; rfl
  | cons e rest ih =>
    intro r hne
    simp only [List.flatMap_cons, List.mem_append, not_or] at hne
    simp only [List.foldl_cons]
    rw [setSgprBatch_comm r d [v] e.dst e.vals (by
      intro x hx
      simp only [SmemLoadEntry.regIds, List.length_singleton, List.range_one, List.map_cons,
        List.map_nil, Nat.add_zero, List.mem_singleton] at hx
      subst hx; exact hne.1)]
    exact ih _ hne.2

private theorem flushArchRegs_setVgprMasked (a : AsyncWaveState) (d : Nat)
    (ex : Lane → Bool) (v : Lane → UInt32)
    (hlds : a.lgkmQueue.ldsFifo = [])
    (hnot : (256 + d) ∉ a.vmPendingRegs) :
    flushArchRegs { a with regs := setVgprMasked a.regs d ex v } =
    setVgprMasked (flushArchRegs a) d ex v := by
  have hbatch_comm : ∀ (dst : Nat) (ex0 : Lane → Bool) (vals : List (Lane → UInt32)) (r : ArchRegs),
      (256 + d) ∉ (VmemLoadEntry.mk dst ex0 vals).regIds →
      setVgprBatch (setVgprMasked r d ex v) dst ex0 vals =
      setVgprMasked (setVgprBatch r dst ex0 vals) d ex v := by
    intro dst ex0 vals r hdis
    unfold setVgprBatch
    suffices ∀ (idxs : List Nat) (acc : ArchRegs),
        (∀ j ∈ idxs, j < vals.length) →
        idxs.foldl (fun x j => setVgprMasked x (dst + j) ex0 (vals[j]?.getD (fun _ => 0)))
          (setVgprMasked acc d ex v) =
        setVgprMasked
          (idxs.foldl (fun x j => setVgprMasked x (dst + j) ex0 (vals[j]?.getD (fun _ => 0))) acc)
          d ex v by
      exact this (List.range vals.length) r (fun j hj => List.mem_range.mp hj)
    intro idxs
    induction idxs with
    | nil => intro acc _; rfl
    | cons j js ih =>
      intro acc hlt
      have hj : j < vals.length := hlt j (by simp)
      have hne : d ≠ dst + j := by
        intro heq
        apply hdis
        simp only [VmemLoadEntry.regIds, List.mem_map, List.mem_range]
        exact ⟨j, hj, by omega⟩
      simp only [List.foldl_cons]
      rw [setVgprMasked_comm_ne acc d ex v (dst + j) _ _ hne]
      exact ih _ (fun m hm => hlt m (by simp [hm]))
  unfold flushArchRegs
  simp only [hlds, List.foldl_nil]
  have hvm : ∀ (qs : List VmemLoadEntry) (r : ArchRegs),
      (256 + d) ∉ qs.flatMap VmemLoadEntry.regIds →
      qs.foldl (fun acc e => setVgprBatch acc e.dst e.execSnap e.vals) (setVgprMasked r d ex v) =
      setVgprMasked (qs.foldl (fun acc e => setVgprBatch acc e.dst e.execSnap e.vals) r) d ex v := by
    intro qs
    induction qs with
    | nil => intro r _; rfl
    | cons e rest ih =>
      intro r hne
      simp only [List.flatMap_cons, List.mem_append, not_or] at hne
      simp only [List.foldl_cons]
      rw [hbatch_comm e.dst e.execSnap e.vals r hne.1, ih _ hne.2]
  rw [hvm a.vmQueue a.regs hnot]
  have hsm : ∀ (es : List SmemLoadEntry) (r : ArchRegs),
      es.foldl (fun acc e => setSgprBatch acc e.dst e.vals) (setVgprMasked r d ex v) =
      setVgprMasked (es.foldl (fun acc e => setSgprBatch acc e.dst e.vals) r) d ex v := by
    intro es
    induction es with
    | nil => intro r; rfl
    | cons e rest ih =>
      intro r
      simp only [List.foldl_cons]
      have h1 : setVgprMasked r d ex v = setVgprBatch r d ex [v] := by simp [setVgprBatch, Nat.add_zero]
      have h2 : setVgprMasked (setSgprBatch r e.dst e.vals) d ex v =
          setVgprBatch (setSgprBatch r e.dst e.vals) d ex [v] := by simp [setVgprBatch, Nat.add_zero]
      rw [h1, setSgprBatch_setVgprBatch_comm, ← h2, ih]
  exact hsm a.lgkmQueue.smemSet _

private theorem flushArchRegs_setMask (a : AsyncWaveState) (d : Nat) (m : Lane → Bool) :
    flushArchRegs { a with regs := setMask a.regs d m } = setMask (flushArchRegs a) d m := by
  have hm_sgpr : ∀ (r : ArchRegs) (ds : Nat) (vs : List UInt32),
      setSgprBatch (setMask r d m) ds vs = setMask (setSgprBatch r ds vs) d m := by
    intro r ds vs; unfold setSgprBatch
    suffices ∀ (idxs : List Nat) (acc : ArchRegs),
        idxs.foldl (fun x j => setSgpr x (ds + j) (vs[j]?.getD 0)) (setMask acc d m) =
        setMask (idxs.foldl (fun x j => setSgpr x (ds + j) (vs[j]?.getD 0)) acc) d m from
      this _ r
    intro idxs; induction idxs with | nil => intro _; rfl | cons j _ ih => intro acc; simp only [List.foldl_cons]; exact ih (setSgpr acc (ds + j) (vs[j]?.getD 0))
  have hm_vgpr : ∀ (r : ArchRegs) (dv : Nat) (ex : Lane → Bool) (vv : List (Lane → UInt32)),
      setVgprBatch (setMask r d m) dv ex vv = setMask (setVgprBatch r dv ex vv) d m := by
    intro r dv ex vv; unfold setVgprBatch
    suffices ∀ (idxs : List Nat) (acc : ArchRegs),
        idxs.foldl (fun x j => setVgprMasked x (dv + j) ex (vv[j]?.getD (fun _ => 0))) (setMask acc d m) =
        setMask (idxs.foldl (fun x j => setVgprMasked x (dv + j) ex (vv[j]?.getD (fun _ => 0))) acc) d m from
      this _ r
    intro idxs; induction idxs with | nil => intro _; rfl | cons j _ ih => intro acc; simp only [List.foldl_cons]; exact ih (setVgprMasked acc (dv + j) ex (vv[j]?.getD (fun _ => 0)))
  unfold flushArchRegs
  dsimp only
  have f1 : ∀ (qs : List VmemLoadEntry) (r : ArchRegs),
      qs.foldl (fun acc e => setVgprBatch acc e.dst e.execSnap e.vals) (setMask r d m) =
      setMask (qs.foldl (fun acc e => setVgprBatch acc e.dst e.execSnap e.vals) r) d m := by
    intro qs; induction qs with | nil => intro _; rfl | cons e _ ih => intro r; simp only [List.foldl_cons, hm_vgpr, ih]
  have f2 : ∀ (qs : List LdsLoadEntry) (r : ArchRegs),
      qs.foldl (fun acc e => setVgprBatch acc e.dst e.execSnap e.vals) (setMask r d m) =
      setMask (qs.foldl (fun acc e => setVgprBatch acc e.dst e.execSnap e.vals) r) d m := by
    intro qs; induction qs with | nil => intro _; rfl | cons e _ ih => intro r; simp only [List.foldl_cons, hm_vgpr, ih]
  have f3 : ∀ (qs : List SmemLoadEntry) (r : ArchRegs),
      qs.foldl (fun acc e => setSgprBatch acc e.dst e.vals) (setMask r d m) =
      setMask (qs.foldl (fun acc e => setSgprBatch acc e.dst e.vals) r) d m := by
    intro qs; induction qs with | nil => intro _; rfl | cons e _ ih => intro r; simp only [List.foldl_cons, hm_sgpr, ih]
  rw [f1, f2, f3]

private theorem flushArchRegs_setScc (a : AsyncWaveState) (b : Bool) :
    flushArchRegs { a with regs := { a.regs with scc := b } } = { flushArchRegs a with scc := b } := by
  have hs_sgpr : ∀ (r : ArchRegs) (ds : Nat) (vs : List UInt32),
      setSgprBatch { r with scc := b } ds vs = { setSgprBatch r ds vs with scc := b } := by
    intro r ds vs; unfold setSgprBatch
    suffices ∀ (idxs : List Nat) (acc : ArchRegs),
        idxs.foldl (fun x j => setSgpr x (ds + j) (vs[j]?.getD 0)) { acc with scc := b } =
        { idxs.foldl (fun x j => setSgpr x (ds + j) (vs[j]?.getD 0)) acc with scc := b } from this _ r
    intro idxs; induction idxs with | nil => intro _; rfl | cons j _ ih => intro acc; simp only [List.foldl_cons]; exact ih (setSgpr acc (ds + j) (vs[j]?.getD 0))
  have hs_vgpr : ∀ (r : ArchRegs) (dv : Nat) (ex : Lane → Bool) (vv : List (Lane → UInt32)),
      setVgprBatch { r with scc := b } dv ex vv = { setVgprBatch r dv ex vv with scc := b } := by
    intro r dv ex vv; unfold setVgprBatch
    suffices ∀ (idxs : List Nat) (acc : ArchRegs),
        idxs.foldl (fun x j => setVgprMasked x (dv + j) ex (vv[j]?.getD (fun _ => 0))) { acc with scc := b } =
        { idxs.foldl (fun x j => setVgprMasked x (dv + j) ex (vv[j]?.getD (fun _ => 0))) acc with scc := b } from this _ r
    intro idxs; induction idxs with | nil => intro _; rfl | cons j _ ih => intro acc; simp only [List.foldl_cons]; exact ih (setVgprMasked acc (dv + j) ex (vv[j]?.getD (fun _ => 0)))
  unfold flushArchRegs
  dsimp only
  have f1 : ∀ (qs : List VmemLoadEntry) (r : ArchRegs),
      qs.foldl (fun acc e => setVgprBatch acc e.dst e.execSnap e.vals) { r with scc := b } =
      { qs.foldl (fun acc e => setVgprBatch acc e.dst e.execSnap e.vals) r with scc := b } := by
    intro qs; induction qs with | nil => intro _; rfl | cons _ _ ih => intro r; simp only [List.foldl_cons, hs_vgpr, ih]
  have f2 : ∀ (qs : List LdsLoadEntry) (r : ArchRegs),
      qs.foldl (fun acc e => setVgprBatch acc e.dst e.execSnap e.vals) { r with scc := b } =
      { qs.foldl (fun acc e => setVgprBatch acc e.dst e.execSnap e.vals) r with scc := b } := by
    intro qs; induction qs with | nil => intro _; rfl | cons _ _ ih => intro r; simp only [List.foldl_cons, hs_vgpr, ih]
  have f3 : ∀ (qs : List SmemLoadEntry) (r : ArchRegs),
      qs.foldl (fun acc e => setSgprBatch acc e.dst e.vals) { r with scc := b } =
      { qs.foldl (fun acc e => setSgprBatch acc e.dst e.vals) r with scc := b } := by
    intro qs; induction qs with | nil => intro _; rfl | cons _ _ ih => intro r; simp only [List.foldl_cons, hs_sgpr, ih]
  rw [f1, f2, f3]

private theorem flushArchRegs_setErr (a : AsyncWaveState) (e : Option String) :
    flushArchRegs { a with regs := { a.regs with err := e } } = { flushArchRegs a with err := e } := by
  have he_sgpr : ∀ (r : ArchRegs) (ds : Nat) (vs : List UInt32),
      setSgprBatch { r with err := e } ds vs = { setSgprBatch r ds vs with err := e } := by
    intro r ds vs; unfold setSgprBatch
    suffices ∀ (idxs : List Nat) (acc : ArchRegs),
        idxs.foldl (fun x j => setSgpr x (ds + j) (vs[j]?.getD 0)) { acc with err := e } =
        { idxs.foldl (fun x j => setSgpr x (ds + j) (vs[j]?.getD 0)) acc with err := e } from this _ r
    intro idxs; induction idxs with | nil => intro _; rfl | cons j _ ih => intro acc; simp only [List.foldl_cons]; exact ih (setSgpr acc (ds + j) (vs[j]?.getD 0))
  have he_vgpr : ∀ (r : ArchRegs) (dv : Nat) (ex : Lane → Bool) (vv : List (Lane → UInt32)),
      setVgprBatch { r with err := e } dv ex vv = { setVgprBatch r dv ex vv with err := e } := by
    intro r dv ex vv; unfold setVgprBatch
    suffices ∀ (idxs : List Nat) (acc : ArchRegs),
        idxs.foldl (fun x j => setVgprMasked x (dv + j) ex (vv[j]?.getD (fun _ => 0))) { acc with err := e } =
        { idxs.foldl (fun x j => setVgprMasked x (dv + j) ex (vv[j]?.getD (fun _ => 0))) acc with err := e } from this _ r
    intro idxs; induction idxs with | nil => intro _; rfl | cons j _ ih => intro acc; simp only [List.foldl_cons]; exact ih (setVgprMasked acc (dv + j) ex (vv[j]?.getD (fun _ => 0)))
  unfold flushArchRegs
  dsimp only
  have f1 : ∀ (qs : List VmemLoadEntry) (r : ArchRegs),
      qs.foldl (fun acc x => setVgprBatch acc x.dst x.execSnap x.vals) { r with err := e } =
      { qs.foldl (fun acc x => setVgprBatch acc x.dst x.execSnap x.vals) r with err := e } := by
    intro qs; induction qs with | nil => intro _; rfl | cons _ _ ih => intro r; simp only [List.foldl_cons, he_vgpr, ih]
  have f2 : ∀ (qs : List LdsLoadEntry) (r : ArchRegs),
      qs.foldl (fun acc x => setVgprBatch acc x.dst x.execSnap x.vals) { r with err := e } =
      { qs.foldl (fun acc x => setVgprBatch acc x.dst x.execSnap x.vals) r with err := e } := by
    intro qs; induction qs with | nil => intro _; rfl | cons _ _ ih => intro r; simp only [List.foldl_cons, he_vgpr, ih]
  have f3 : ∀ (qs : List SmemLoadEntry) (r : ArchRegs),
      qs.foldl (fun acc x => setSgprBatch acc x.dst x.vals) { r with err := e } =
      { qs.foldl (fun acc x => setSgprBatch acc x.dst x.vals) r with err := e } := by
    intro qs; induction qs with | nil => intro _; rfl | cons _ _ ih => intro r; simp only [List.foldl_cons, he_sgpr, ih]
  rw [f1, f2, f3]

private theorem mem_span_self (base count : Nat) (h : 0 < count) : base ∈ span base count := by
  simp only [span, List.mem_map, List.mem_range]
  exact ⟨0, h, by omega⟩

private theorem mem_span_offset (base count j : Nat) (hj : j < count) : base + j ∈ span base count := by
  simp only [span, List.mem_map, List.mem_range]
  exact ⟨j, hj, rfl⟩

private theorem readSrc32_flush_eq (a : AsyncWaveState) (src : Nat)
    (hlds : a.lgkmQueue.ldsFifo = [])
    (hvm : src ∉ a.vmPendingRegs)
    (hsm : src ∉ a.lgkmQueue.smemSet.flatMap SmemLoadEntry.regIds) :
    readSrc32 (flushArchRegs a) src = readSrc32 a.regs src := by
  have ⟨_, _, _, hsg, hvg⟩ := flushArchRegs_props a
  funext i
  unfold readSrc32
  by_cases h1 : src ≥ 256
  · simp only [h1, ↓reduceIte]
    rw [hvg (src - 256)]
    simp only [hlds, List.flatMap_nil, List.append_nil, show 256 + (src - 256) = src by omega]
    exact hvm
  · simp only [h1, ↓reduceIte]
    by_cases h2 : src ≥ 193
    · simp [h2]
    · by_cases h3 : src ≥ 128
      · simp [h2, h3]
      · simp only [h2, h3, ↓reduceIte]
        rw [hsg src hsm]

private theorem readUpper32_flush_eq (a : AsyncWaveState) (src : Nat)
    (hlds : a.lgkmQueue.ldsFifo = [])
    (hvm : (src + 1) ∉ a.vmPendingRegs)
    (hsm : (src + 1) ∉ a.lgkmQueue.smemSet.flatMap SmemLoadEntry.regIds) :
    readUpper32 (flushArchRegs a) src = readUpper32 a.regs src := by
  funext i
  unfold readUpper32
  split
  · rw [readSrc32_flush_eq a (src + 1) hlds hvm hsm]
  · rfl

private theorem evalBufferLoad_length (vram : Vram) (dirty : Gl0Dirty) (r : ArchRegs)
    (desc : VSharpRawDesc) (n d a : Nat) (soffVal : UInt32) (off : Nat)
    (vals : List (Lane → UInt32)) (rds : List UInt64)
    (h : evalBufferLoad vram dirty r desc n d a soffVal off = .ok (vals, rds)) :
    vals.length = n := by
  unfold evalBufferLoad at h
  suffices ∀ (k idx : Nat) (vs : List (Lane → UInt32)) (rs : List UInt64),
      evalBufferLoad.loop vram dirty r desc a soffVal off k idx = .ok (vs, rs) → vs.length = k from
    this n 0 vals rds h
  intro k
  induction k with
  | zero =>
    intro idx vs rs h0
    simp only [evalBufferLoad.loop, Except.ok.injEq, Prod.mk.injEq] at h0
    rcases h0 with ⟨rfl, _⟩; rfl
  | succ k' ih =>
    intro idx vs rs hk
    unfold evalBufferLoad.loop at hk
    cases h1 : evalBufferLoadLanes vram dirty desc (r.mask 126) (r.vgpr a) soffVal (off + 4 * idx) (List.finRange 64) with
    | error e => simp [h1, bind, Except.bind] at hk
    | ok p1 =>
      rcases p1 with ⟨fn, r1⟩
      simp only [h1, bind, Except.bind] at hk
      cases h2 : evalBufferLoad.loop vram dirty r desc a soffVal off k' (idx + 1) with
      | error e => simp [h2] at hk
      | ok p2 =>
        rcases p2 with ⟨restFns, restRds⟩
        simp only [h2, Except.ok.injEq, Prod.mk.injEq] at hk
        rcases hk with ⟨rfl, _⟩
        simp [ih (idx + 1) restFns restRds h2]

private theorem no_pending_hazards_of_issue {p p' : Pending} {a : AsyncWaveState} {s : SyncWaveState}
    {i : Inst} (hinv : AsyncSyncInv p a s) (hiss : p.issue i = some p') :
    (!p.regs.any i.touches.contains) = true ∧
    (a.vmPendingRegs).any i.touches.contains = false ∧
    (a.lgkmPendingRegs).any i.touches.contains = false ∧
    (∀ x ∈ i.touches, x ∉ a.vmPendingRegs ∧ x ∉ a.lgkmQueue.smemSet.flatMap SmemLoadEntry.regIds) := by
  unfold Pending.issue at hiss
  cases hguard : (!p.regs.any i.touches.contains) with
  | false => simp [hguard, guard, bind, Option.bind] at hiss
  | true =>
    have hdisjP : ∀ x, x ∈ i.touches → x ∉ p.regs := by
      intro x hx hxp
      have hany : p.regs.any i.touches.contains = true :=
        List.any_eq_true.mpr ⟨x, hxp, List.contains_iff_mem.mpr hx⟩
      simp [hany] at hguard
    have hnoVm : (a.vmPendingRegs).any i.touches.contains = false := by
      apply Bool.eq_false_iff.mpr
      intro hany
      obtain ⟨r, hrvm, hrt⟩ := List.any_eq_true.mp hany
      exact hdisjP r (List.contains_iff_mem.mp hrt) (hinv.vm_covered r hrvm)
    have hnoLg : (a.lgkmPendingRegs).any i.touches.contains = false := by
      apply Bool.eq_false_iff.mpr
      intro hany
      obtain ⟨r, hrlg, hrt⟩ := List.any_eq_true.mp hany
      simp only [AsyncWaveState.lgkmPendingRegs, hinv.lds_empty, List.flatMap_nil, List.nil_append] at hrlg
      exact hdisjP r (List.contains_iff_mem.mp hrt) (hinv.smem_covered r hrlg).1
    refine ⟨rfl, hnoVm, hnoLg, fun x hx => ?_⟩
    exact ⟨fun h => hdisjP x hx (hinv.vm_covered x h),
           fun h => hdisjP x hx (hinv.smem_covered x h).1⟩

set_option maxHeartbeats 1200000 in
/-- Single-instruction simulation lemma: whenever `Waitcnt` admits `p.issue i = some p'`,
    issuing `i` on `AsyncWaveState` never triggers an async hazard and preserves `AsyncSyncInv`
    against `syncStepInst`. -/
theorem asyncIssueInst_inv (vram : Vram) {p p' : Pending} {a : AsyncWaveState} {s : SyncWaveState}
    {res : Except AsyncHazard AsyncWaveState}
    (i : Inst) (smemOrder : List Nat)
    (hinv : AsyncSyncInv p a s)
    (hiss : p.issue i = some p')
    (hasync : asyncIssueInst vram a i smemOrder = some res) :
    ∃ a', res = .ok a' ∧ AsyncSyncInv p' a' (syncStepInst vram i s) := by
  have ⟨hmask, hscc, herr, hsg, hvg⟩ := flushArchRegs_props a
  have hsEq : s = flushToSync a := hinv.flush_eq.symm
  obtain ⟨hguard, hnoVm, hnoLg, hnoTouch⟩ := no_pending_hazards_of_issue hinv hiss
  cases i with
  | wait imm =>
    simp only [Pending.issue, hguard, guard, pure, ↓reduceIte, bind, Option.bind, Option.some.injEq] at hiss
    subst hiss
    dsimp only [asyncIssueInst] at hasync
    cases hw : execAsyncWaitcnt a (bits imm 0 4 + 16 * bits imm 14 2) (bits imm 8 6) smemOrder with
    | none => simp [hw] at hasync
    | some a' =>
      simp only [hw, Option.map_some, Option.some.injEq] at hasync
      subst hasync
      have hsync : syncStepInst vram (.wait imm) s = s := by
        unfold syncStepInst
        split
        · rfl
        · simp [evalInstCore]
      rw [hsync]
      exact ⟨a', rfl, execAsyncWaitcnt_inv imm smemOrder hinv hw⟩
  | waitStore =>
    simp only [Pending.issue, hguard, guard, pure, ↓reduceIte, bind, Option.bind, Option.some.injEq] at hiss
    subst hiss
    dsimp only [asyncIssueInst] at hasync
    by_cases hne : (!smemOrder.isEmpty) = true
    · simp [hne] at hasync
    · simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hasync
      subst hasync
      have hsync : syncStepInst vram .waitStore s = s := by
        unfold syncStepInst; split <;> simp [evalInstCore]
      rw [hsync]
      exact ⟨drainAllVs a, rfl, drainAllVs_inv hinv⟩
  | nop =>
      simp only [Pending.issue, hguard, guard, pure, ↓reduceIte, bind, Option.bind, Option.some.injEq] at hiss
      subst hiss
      dsimp only [asyncIssueInst] at hasync
      by_cases hso : (!smemOrder.isEmpty) = true; · simp [hso] at hasync
      simp only [hso, hnoVm, hnoLg, isVmemOrGlobal, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hasync
      have hsync : syncStepInst vram .nop s = s := by unfold syncStepInst; split <;> simp [evalInstCore]
      rw [hsync]
      split at hasync
      · simp only [Option.some.injEq] at hasync; subst hasync; exact ⟨a, rfl, hinv⟩
      · simp only [evalInstCore, Option.some.injEq] at hasync; subst hasync; exact ⟨a, rfl, hinv⟩
  | movk dst imm =>
      simp only [Pending.issue, hguard, guard, pure, ↓reduceIte, bind, Option.bind, Option.some.injEq] at hiss
      subst hiss
      dsimp only [asyncIssueInst] at hasync
      by_cases hso : (!smemOrder.isEmpty) = true; · simp [hso] at hasync
      simp only [hso, hnoVm, hnoLg, isVmemOrGlobal, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hasync
      rw [hsEq]
      unfold syncStepInst
      simp only [show (flushToSync a).regs.err = a.regs.err from herr]
      cases herrCase : a.regs.err.isSome
      · simp only [herrCase, Bool.false_eq_true, ↓reduceIte, evalInstCore] at hasync ⊢
        by_cases hok : dst ≤ 105
        · simp only [hok, ↓reduceIte, Option.some.injEq] at hasync ⊢
          subst hasync
          refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
            hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
          simp [flushToSync, flushGl0Dirty,
            flushArchRegs_setSgpr a dst _ hinv.lds_empty (hnoTouch dst (by simp [Inst.touches])).2]
        · simp only [hok, ↓reduceIte, Option.some.injEq] at hasync ⊢
          subst hasync
          refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
            hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
          simp [flushToSync, flushGl0Dirty, flushArchRegs_setErr, hmask]
      · simp only [herrCase, ↓reduceIte, Option.some.injEq] at hasync ⊢
        subst hasync; exact ⟨a, rfl, hsEq ▸ hinv⟩
  | vmovimm dst imm =>
      simp only [Pending.issue, hguard, guard, pure, ↓reduceIte, bind, Option.bind, Option.some.injEq] at hiss
      subst hiss
      dsimp only [asyncIssueInst] at hasync
      by_cases hso : (!smemOrder.isEmpty) = true; · simp [hso] at hasync
      simp only [hso, hnoVm, hnoLg, isVmemOrGlobal, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hasync
      rw [hsEq]
      unfold syncStepInst
      simp only [show (flushToSync a).regs.err = a.regs.err from herr]
      cases herrCase : a.regs.err.isSome
      · simp only [herrCase, Bool.false_eq_true, ↓reduceIte, evalInstCore,
          show (flushToSync a).regs.mask = a.regs.mask from hmask] at hasync ⊢
        by_cases hok : dst < 256
        · simp only [hok, ↓reduceIte, Option.some.injEq] at hasync ⊢
          subst hasync
          refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
            hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
          simp [flushToSync, flushGl0Dirty,
            flushArchRegs_setVgprMasked a dst _ _ hinv.lds_empty (hnoTouch (256 + dst) (by simp [Inst.touches])).1]
        · simp only [hok, ↓reduceIte, Option.some.injEq] at hasync ⊢
          subst hasync
          refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
            hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
          simp [flushToSync, flushGl0Dirty, flushArchRegs_setErr, hmask]
      · simp only [herrCase, ↓reduceIte, Option.some.injEq] at hasync ⊢
        subst hasync; exact ⟨a, rfl, hsEq ▸ hinv⟩
  | smov dst src wide =>
      simp only [Pending.issue, hguard, guard, pure, ↓reduceIte, bind, Option.bind, Option.some.injEq] at hiss
      subst hiss
      dsimp only [asyncIssueInst] at hasync
      by_cases hso : (!smemOrder.isEmpty) = true; · simp [hso] at hasync
      simp only [hso, hnoVm, hnoLg, isVmemOrGlobal, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hasync
      rw [hsEq]
      unfold syncStepInst
      simp only [show (flushToSync a).regs.err = a.regs.err from herr]
      cases herrCase : a.regs.err.isSome
      · simp only [herrCase, Bool.false_eq_true, ↓reduceIte] at hasync ⊢
        cases wide
        · have hsrc : readSrc32 (flushToSync a).regs src = readSrc32 a.regs src := by
            have hm : src ∈ (Inst.smov dst src false).touches := by
              simp [Inst.touches]; right; exact mem_span_self src 1 (by omega)
            exact readSrc32_flush_eq a src hinv.lds_empty (hnoTouch src hm).1 (hnoTouch src hm).2
          have hdst : dst ∈ (Inst.smov dst src false).touches := by
            simp [Inst.touches]; left; exact mem_span_self dst 1 (by omega)
          simp only [evalInstCore, hsrc] at hasync ⊢
          by_cases hok : (dst ≤ 105 && validScalarOp src) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at hasync ⊢
            subst hasync
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp [flushToSync, flushGl0Dirty,
              flushArchRegs_setSgpr a dst _ hinv.lds_empty (hnoTouch dst hdst).2]
          · simp only [hok, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hasync ⊢
            subst hasync
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp [flushToSync, flushGl0Dirty, flushArchRegs_setErr]
        · have hmsrc : readMaskOp (flushToSync a).regs src = readMaskOp a.regs src := by
            funext l; simp [flushToSync, readMaskOp, hmask]
          simp only [evalInstCore, hmsrc] at hasync ⊢
          by_cases hok : (pair dst && validMaskOp src) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at hasync ⊢
            subst hasync
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp [flushToSync, flushGl0Dirty, flushArchRegs_setMask]
          · simp only [hok, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hasync ⊢
            subst hasync
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp [flushToSync, flushGl0Dirty, flushArchRegs_setErr]
      · simp only [herrCase, ↓reduceIte, Option.some.injEq] at hasync ⊢
        subst hasync; exact ⟨a, rfl, hsEq ▸ hinv⟩
  | save dst src =>
      simp only [Pending.issue, hguard, guard, pure, ↓reduceIte, bind, Option.bind, Option.some.injEq] at hiss
      subst hiss
      dsimp only [asyncIssueInst] at hasync
      by_cases hso : (!smemOrder.isEmpty) = true; · simp [hso] at hasync
      simp only [hso, hnoVm, hnoLg, isVmemOrGlobal, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hasync
      rw [hsEq]
      unfold syncStepInst
      simp only [show (flushToSync a).regs.err = a.regs.err from herr]
      cases herrCase : a.regs.err.isSome
      · have hmsrc : readMaskOp (flushToSync a).regs src = readMaskOp a.regs src := by
          funext l; simp [flushToSync, readMaskOp, hmask]
        simp only [herrCase, Bool.false_eq_true, ↓reduceIte, evalInstCore,
          show (flushToSync a).regs.mask = a.regs.mask from hmask, hmsrc] at hasync ⊢
        by_cases hok : (pair dst && dst < 126 && validMaskOp src) = true
        · simp only [hok, ↓reduceIte, Option.some.injEq] at hasync ⊢
          subst hasync
          refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
            hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
          simp only [flushToSync, flushGl0Dirty]
          rw [flushArchRegs_setScc (a := { a with regs := setMask (setMask a.regs dst _) 126 _ }),
              flushArchRegs_setMask (a := { a with regs := setMask a.regs dst _ }),
              flushArchRegs_setMask]
        · simp only [hok, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hasync ⊢
          subst hasync
          refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
            hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
          simp [flushToSync, flushGl0Dirty, flushArchRegs_setErr, hmask]
      · simp only [herrCase, ↓reduceIte, Option.some.injEq] at hasync ⊢
        subst hasync; exact ⟨a, rfl, hsEq ▸ hinv⟩
  | slogic op dst x y wide =>
      simp only [Pending.issue, hguard, guard, pure, ↓reduceIte, bind, Option.bind, Option.some.injEq] at hiss
      subst hiss
      dsimp only [asyncIssueInst] at hasync
      by_cases hso : (!smemOrder.isEmpty) = true; · simp [hso] at hasync
      simp only [hso, hnoVm, hnoLg, isVmemOrGlobal, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hasync
      rw [hsEq]
      unfold syncStepInst
      simp only [show (flushToSync a).regs.err = a.regs.err from herr]
      cases herrCase : a.regs.err.isSome
      · simp only [herrCase, Bool.false_eq_true, ↓reduceIte] at hasync ⊢
        cases wide
        · have hx : readSrc32 (flushToSync a).regs x = readSrc32 a.regs x := by
            have hm : x ∈ (Inst.slogic op dst x y false).touches := by
              simp [Inst.touches]; right; left; exact mem_span_self x 1 (by omega)
            exact readSrc32_flush_eq a x hinv.lds_empty (hnoTouch x hm).1 (hnoTouch x hm).2
          have hy : readSrc32 (flushToSync a).regs y = readSrc32 a.regs y := by
            have hm : y ∈ (Inst.slogic op dst x y false).touches := by
              simp [Inst.touches]; right; right; exact mem_span_self y 1 (by omega)
            exact readSrc32_flush_eq a y hinv.lds_empty (hnoTouch y hm).1 (hnoTouch y hm).2
          have hdst : dst ∈ (Inst.slogic op dst x y false).touches := by
            simp [Inst.touches]; left; exact mem_span_self dst 1 (by omega)
          simp only [evalInstCore, hx, hy] at hasync ⊢
          by_cases hok : (dst ≤ 105 && validScalarOp x && validScalarOp y) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at hasync ⊢
            subst hasync
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp only [flushToSync, flushGl0Dirty]
            rw [flushArchRegs_setScc (a := { a with regs := setSgpr a.regs dst _ }),
                flushArchRegs_setSgpr a dst _ hinv.lds_empty (hnoTouch dst hdst).2]
          · simp only [hok, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hasync ⊢
            subst hasync
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp [flushToSync, flushGl0Dirty, flushArchRegs_setErr]
        · have hmx : readMaskOp (flushToSync a).regs x = readMaskOp a.regs x := by funext l; simp [flushToSync, readMaskOp, hmask]
          have hmy : readMaskOp (flushToSync a).regs y = readMaskOp a.regs y := by funext l; simp [flushToSync, readMaskOp, hmask]
          simp only [evalInstCore, hmx, hmy] at hasync ⊢
          by_cases hok : (pair dst && validMaskOp x && validMaskOp y) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at hasync ⊢
            subst hasync
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp only [flushToSync, flushGl0Dirty]
            rw [flushArchRegs_setScc (a := { a with regs := setMask a.regs dst _ }), flushArchRegs_setMask]
          · simp only [hok, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hasync ⊢
            subst hasync
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp [flushToSync, flushGl0Dirty, flushArchRegs_setErr]
      · simp only [herrCase, ↓reduceIte, Option.some.injEq] at hasync ⊢
        subst hasync; exact ⟨a, rfl, hsEq ▸ hinv⟩
  | scmp c x y =>
      simp only [Pending.issue, hguard, guard, pure, ↓reduceIte, bind, Option.bind, Option.some.injEq] at hiss
      subst hiss
      dsimp only [asyncIssueInst] at hasync
      by_cases hso : (!smemOrder.isEmpty) = true; · simp [hso] at hasync
      simp only [hso, hnoVm, hnoLg, isVmemOrGlobal, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hasync
      rw [hsEq]
      unfold syncStepInst
      simp only [show (flushToSync a).regs.err = a.regs.err from herr]
      cases herrCase : a.regs.err.isSome
      · have hx : readSrc32 (flushToSync a).regs x = readSrc32 a.regs x :=
          readSrc32_flush_eq a x hinv.lds_empty (hnoTouch x (by simp [Inst.touches])).1 (hnoTouch x (by simp [Inst.touches])).2
        have hy : readSrc32 (flushToSync a).regs y = readSrc32 a.regs y :=
          readSrc32_flush_eq a y hinv.lds_empty (hnoTouch y (by simp [Inst.touches])).1 (hnoTouch y (by simp [Inst.touches])).2
        simp only [herrCase, Bool.false_eq_true, ↓reduceIte, evalInstCore, hx, hy] at hasync ⊢
        by_cases hok : (validScalarOp x && validScalarOp y) = true
        · simp only [hok, ↓reduceIte, Option.some.injEq] at hasync ⊢
          subst hasync
          refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
            hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
          simp [flushToSync, flushGl0Dirty, flushArchRegs_setScc]
        · simp only [hok, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hasync ⊢
          subst hasync
          refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
            hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
          simp [flushToSync, flushGl0Dirty, flushArchRegs_setErr, hmask]
      · simp only [herrCase, ↓reduceIte, Option.some.injEq] at hasync ⊢
        subst hasync; exact ⟨a, rfl, hsEq ▸ hinv⟩
  | smem dst base n off =>
      simp only [Pending.issue, hguard, guard, pure, ↓reduceIte, bind, Option.bind, Option.some.injEq] at hiss
      subst hiss
      have hpLe : p.Le { p with regs := span dst n ++ p.regs } :=
        ⟨fun r hr => List.mem_append_right _ hr, fun h => h⟩
      dsimp only [asyncIssueInst] at hasync
      by_cases hso : (!smemOrder.isEmpty) = true; · simp [hso] at hasync
      simp only [hso, hnoVm, hnoLg, isVmemOrGlobal, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hasync
      rw [hsEq]
      unfold syncStepInst
      simp only [show (flushToSync a).regs.err = a.regs.err from herr]
      cases herrCase : a.regs.err.isSome
      · have hb0 : (flushToSync a).regs.sgpr base = a.regs.sgpr base := by
          have hm : base ∈ (Inst.smem dst base n off).touches := by
            simp [Inst.touches]; left; exact mem_span_self base 2 (by omega)
          exact hsg base (hnoTouch base hm).2
        have hb1 : (flushToSync a).regs.sgpr (base + 1) = a.regs.sgpr (base + 1) := by
          have hm : base + 1 ∈ (Inst.smem dst base n off).touches := by
            simp [Inst.touches]; left; exact mem_span_offset base 2 1 (by omega)
          exact hsg (base + 1) (hnoTouch (base + 1) hm).2
        simp only [herrCase, Bool.false_eq_true, ↓reduceIte, evalInstCore, hb0, hb1] at hasync ⊢
        by_cases hcond : (0 < n && base ≤ 104 && base % 2 == 0 && dst + n ≤ 106 && off % 4 == 0) = true
        · simp only [hcond, ↓reduceIte] at hasync ⊢
          by_cases halign : ((join64 (a.regs.sgpr base) (a.regs.sgpr (base + 1))).toNat % 4 != 0) = true
          · simp only [halign, ↓reduceIte, Option.some.injEq] at hasync ⊢
            subst hasync
            refine ⟨_, rfl, (AsyncSyncInv.mk (a := { a with regs := { a.regs with err := some "unaligned SMEM base address" } })
              ?_ hinv.lds_empty hinv.vm_nonempty hinv.smem_nonempty
              hinv.vm_covered hinv.smem_covered hinv.smem_disj hinv.vs_covered).mono hpLe⟩
            simp [flushToSync, flushGl0Dirty, flushArchRegs_setErr]
          · simp only [halign, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hasync ⊢
            subst hasync
            have hcondParts : 0 < n ∧ dst + n ≤ 106 := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              exact ⟨hcond.1.1.1.1, hcond.1.2⟩
            refine ⟨_, rfl, ?_⟩
            refine ⟨?_, hinv.lds_empty, hinv.vm_nonempty, ?_, ?_, ?_, ?_, hinv.vs_covered⟩
            · simp only [flushToSync, flushArchRegs, flushGl0Dirty, hinv.lds_empty, List.foldl_nil,
                List.foldl_append, List.foldl_cons]
            · intro e he
              rcases List.mem_append.mp he with h1 | h2
              · exact hinv.smem_nonempty e h1
              · simp only [List.mem_singleton] at h2; subst h2
                simp [hcondParts.1]
            · intro r hr
              exact List.mem_append_right _ (hinv.vm_covered r hr)
            · intro r hr
              rw [List.flatMap_append] at hr
              rcases List.mem_append.mp hr with h1 | h2
              · obtain ⟨hrp, hrlt⟩ := hinv.smem_covered r h1
                exact ⟨List.mem_append_right _ hrp, hrlt⟩
              · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  SmemLoadEntry.regIds, List.length_map, List.length_range] at h2
                have hspan : r ∈ span dst n := by simpa [span] using h2
                obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hspan
                have hjlt : j < n := List.mem_range.mp hj
                exact ⟨List.mem_append_left _ hspan, by omega⟩
            · apply smemPairwiseDisjoint_append _ _ hinv.smem_disj
              intro e' he' x hxe' hxnew
              simp only [SmemLoadEntry.regIds, List.length_map, List.length_range] at hxnew
              have hxt : x ∈ (Inst.smem dst base n off).touches := by
                simp only [Inst.touches, List.mem_append]; right; simpa [span] using hxnew
              exact (hnoTouch x hxt).2 (List.mem_flatMap.mpr ⟨e', he', hxe'⟩)
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hasync ⊢
          subst hasync
          refine ⟨_, rfl, (AsyncSyncInv.mk (a := { a with regs := { a.regs with err := some "invalid SMEM load encoding" } })
            ?_ hinv.lds_empty hinv.vm_nonempty hinv.smem_nonempty
            hinv.vm_covered hinv.smem_covered hinv.smem_disj hinv.vs_covered).mono hpLe⟩
          simp [flushToSync, flushGl0Dirty, flushArchRegs_setErr]
      · simp only [herrCase, ↓reduceIte, Option.some.injEq] at hasync ⊢
        subst hasync
        exact ⟨a, rfl, (hsEq ▸ hinv : AsyncSyncInv p a (flushToSync a)).mono hpLe⟩
  | vec op dst x y md mi =>
      simp only [Pending.issue, hguard, guard, pure, ↓reduceIte, bind, Option.bind, Option.some.injEq] at hiss
      subst hiss
      dsimp only [asyncIssueInst] at hasync
      by_cases hso : (!smemOrder.isEmpty) = true; · simp [hso] at hasync
      simp only [hso, hnoVm, hnoLg, isVmemOrGlobal, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hasync
      rw [hsEq]
      unfold syncStepInst flushToSync
      simp only [herr]
      cases herrCase : a.regs.err.isSome
      · simp only [herrCase, Bool.false_eq_true, ↓reduceIte] at hasync ⊢
        have hx : readSrc32 (flushArchRegs a) x = readSrc32 a.regs x := by
          have hm : x ∈ (Inst.vec op dst x y md mi).touches := by
            simp only [Inst.touches, List.mem_append]
            left; left; left; left
            exact mem_span_self x (1 + op.wideA.toNat) (by omega)
          exact readSrc32_flush_eq a x hinv.lds_empty (hnoTouch x hm).1 (hnoTouch x hm).2
        have hy : op ≠ .mov → readSrc32 (flushArchRegs a) y = readSrc32 a.regs y := by
          intro hne
          have hm : y ∈ (Inst.vec op dst x y md mi).touches := by
            have hneb : (op == .mov) = false := beq_false_of_ne hne
            simp only [Inst.touches, hneb, Bool.false_eq_true, ↓reduceIte, List.mem_append]
            left; left; left; right
            exact mem_span_self y (1 + op.wideB.toNat) (by omega)
          exact readSrc32_flush_eq a y hinv.lds_empty (hnoTouch y hm).1 (hnoTouch y hm).2
        have hxHi : op.wideA = true → readUpper32 (flushArchRegs a) x = readUpper32 a.regs x := by
          intro hwa
          have hm : x + 1 ∈ (Inst.vec op dst x y md mi).touches := by
            simp only [Inst.touches, hwa, Bool.toNat_true, List.mem_append]
            left; left; left; left
            exact mem_span_offset x 2 1 (by omega)
          exact readUpper32_flush_eq a x hinv.lds_empty (hnoTouch (x + 1) hm).1 (hnoTouch (x + 1) hm).2
        have hyHi : op ≠ .mov → op.wideB = true → readUpper32 (flushArchRegs a) y = readUpper32 a.regs y := by
          intro hne hwb
          have hm : y + 1 ∈ (Inst.vec op dst x y md mi).touches := by
            have hneb : (op == .mov) = false := beq_false_of_ne hne
            simp only [Inst.touches, hneb, Bool.false_eq_true, ↓reduceIte, hwb, Bool.toNat_true, List.mem_append]
            left; left; left; right
            exact mem_span_offset y 2 1 (by omega)
          exact readUpper32_flush_eq a y hinv.lds_empty (hnoTouch (y + 1) hm).1 (hnoTouch (y + 1) hm).2
        have hcin : readMaskOp (flushArchRegs a) mi = readMaskOp a.regs mi := by
          funext l; simp [readMaskOp, hmask]
        have hd0 : op.isCmp = false → (256 + dst) ∉ a.vmPendingRegs := by
          intro hnc
          have hm : 256 + dst ∈ (Inst.vec op dst x y md mi).touches := by
            simp only [Inst.touches, hnc, Bool.false_eq_true, ↓reduceIte, List.mem_append]
            right; exact mem_span_self (256 + dst) (1 + op.wideD.toNat) (by omega)
          exact (hnoTouch (256 + dst) hm).1
        have hd1 : op.isCmp = false → op.wideD = true → (256 + (dst + 1)) ∉ a.vmPendingRegs := by
          intro hnc hwd
          have hm : 256 + (dst + 1) ∈ (Inst.vec op dst x y md mi).touches := by
            simp only [Inst.touches, hnc, Bool.false_eq_true, ↓reduceIte, hwd, Bool.toNat_true, List.mem_append]
            right; simpa [Nat.add_assoc] using mem_span_offset (256 + dst) 2 1 (by omega)
          exact (hnoTouch (256 + (dst + 1)) hm).1
        unfold evalInstCore evalVecAlu at hasync ⊢
        by_cases hbad : (!validVecOp x op.wideA || (op != .mov && !validVecOp y op.wideB) ||
            (!op.isCmp && decide (dst + 1 + op.wideD.toNat > 256)) ||
            (op.writeMask && !pair md) || (op.readMask && !validMaskOp mi)) = true
        · simp only [hbad, ↓reduceIte, Option.some.injEq] at hasync ⊢
          subst hasync
          refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
            hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
          simp [flushToSync, flushGl0Dirty, flushArchRegs_setErr]
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hasync ⊢
          cases op <;> simp only [Option.some.injEq] at hasync <;> subst hasync
          · -- mov
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp [flushToSync, flushGl0Dirty, hmask, hx,
              flushArchRegs_setVgprMasked a dst _ _ hinv.lds_empty (hd0 rfl)]
          · -- select
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp [flushToSync, flushGl0Dirty, hmask, hx, hy (by decide), hcin,
              flushArchRegs_setVgprMasked a dst _ _ hinv.lds_empty (hd0 rfl)]
          · -- shl
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp [flushToSync, flushGl0Dirty, hmask, hx, hy (by decide),
              flushArchRegs_setVgprMasked a dst _ _ hinv.lds_empty (hd0 rfl)]
          · -- shr
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp [flushToSync, flushGl0Dirty, hmask, hx, hy (by decide),
              flushArchRegs_setVgprMasked a dst _ _ hinv.lds_empty (hd0 rfl)]
          · -- ashr
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp [flushToSync, flushGl0Dirty, hmask, hx, hy (by decide),
              flushArchRegs_setVgprMasked a dst _ _ hinv.lds_empty (hd0 rfl)]
          · -- shl64
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp only [flushToSync, flushGl0Dirty]
            rw [flushArchRegs_setVgprMasked (a := { a with regs := setVgprMasked a.regs dst _ _ })
                  (dst + 1) _ _ hinv.lds_empty (hd1 rfl rfl),
                flushArchRegs_setVgprMasked a dst _ _ hinv.lds_empty (hd0 rfl)]
            simp [hmask, hx, hy (by decide), hyHi (by decide) rfl]
          · -- shr64
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp only [flushToSync, flushGl0Dirty]
            rw [flushArchRegs_setVgprMasked (a := { a with regs := setVgprMasked a.regs dst _ _ })
                  (dst + 1) _ _ hinv.lds_empty (hd1 rfl rfl),
                flushArchRegs_setVgprMasked a dst _ _ hinv.lds_empty (hd0 rfl)]
            simp [hmask, hx, hy (by decide), hyHi (by decide) rfl]
          · -- ashr64
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp only [flushToSync, flushGl0Dirty]
            rw [flushArchRegs_setVgprMasked (a := { a with regs := setVgprMasked a.regs dst _ _ })
                  (dst + 1) _ _ hinv.lds_empty (hd1 rfl rfl),
                flushArchRegs_setVgprMasked a dst _ _ hinv.lds_empty (hd0 rfl)]
            simp [hmask, hx, hy (by decide), hyHi (by decide) rfl]
          · -- mulLo
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp [flushToSync, flushGl0Dirty, hmask, hx, hy (by decide),
              flushArchRegs_setVgprMasked a dst _ _ hinv.lds_empty (hd0 rfl)]
          · -- mulHi
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp [flushToSync, flushGl0Dirty, hmask, hx, hy (by decide),
              flushArchRegs_setVgprMasked a dst _ _ hinv.lds_empty (hd0 rfl)]
          · -- logic
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp [flushToSync, flushGl0Dirty, hmask, hx, hy (by intro h; cases h),
              flushArchRegs_setVgprMasked a dst _ _ hinv.lds_empty (hd0 rfl)]
          · -- add
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp [flushToSync, flushGl0Dirty, hmask, hx, hy (by decide),
              flushArchRegs_setVgprMasked a dst _ _ hinv.lds_empty (hd0 rfl)]
          · -- sub
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp [flushToSync, flushGl0Dirty, hmask, hx, hy (by decide),
              flushArchRegs_setVgprMasked a dst _ _ hinv.lds_empty (hd0 rfl)]
          · -- subrev
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp [flushToSync, flushGl0Dirty, hmask, hx, hy (by decide),
              flushArchRegs_setVgprMasked a dst _ _ hinv.lds_empty (hd0 rfl)]
          · -- carry
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            simp only [flushToSync, flushGl0Dirty, ↓reduceIte]
            rw [flushArchRegs_setMask (a := { a with regs := setVgprMasked a.regs dst _ _ }),
                flushArchRegs_setVgprMasked a dst _ _ hinv.lds_empty (hd0 rfl)]
            simp [hmask, hx, hy (by intro h; cases h), hcin]
          · -- cmp
            rename_i pred isWide setEx isSig
            refine ⟨_, rfl, ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
              hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, hinv.vs_covered⟩⟩
            cases isWide
            · simp [flushToSync, flushGl0Dirty, flushArchRegs_setMask, hmask, hx, hy (by intro h; cases h)]
            · simp [flushToSync, flushGl0Dirty, flushArchRegs_setMask, hmask, hx, hy (by intro h; cases h),
                hxHi rfl, hyHi (by intro h; cases h) rfl]
      · simp only [herrCase, ↓reduceIte, Option.some.injEq] at hasync ⊢
        subst hasync
        refine ⟨a, rfl, ?_⟩
        change AsyncSyncInv p a (flushToSync a)
        rw [← hsEq]; exact hinv
  | buffer st n dst addr base soff off =>
      simp only [Pending.issue, hguard, guard, pure, ↓reduceIte, bind, Option.bind] at hiss
      cases hpst : p.stores with
      | true => simp [hpst, guard] at hiss
      | false =>
        simp only [hpst, Bool.not_false, guard, pure, ↓reduceIte, bind, Option.bind] at hiss
        have hvsEmpty : a.vsQueue = [] := by
          cases hq : a.vsQueue with
          | nil => rfl
          | cons _ _ => have := hinv.vs_covered (by simp [hq]); simp [hpst] at this
        have hdirtyEq : flushGl0Dirty a = a.gl0Dirty := by simp [flushGl0Dirty, hvsEmpty]
        dsimp only [asyncIssueInst] at hasync
        by_cases hso : (!smemOrder.isEmpty) = true; · simp [hso] at hasync
        simp only [hso, hnoVm, hnoLg, isVmemOrGlobal, hvsEmpty, List.isEmpty_nil, Bool.not_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hasync
        rw [hsEq]
        unfold syncStepInst flushToSync
        simp only [herr, hdirtyEq]
        have hpLe : p.Le p' := by
          cases st
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hiss
            subst hiss
            exact ⟨fun r hr => List.mem_append_right _ hr, fun h => by simp [hpst] at h⟩
          · simp only [↓reduceIte] at hiss
            by_cases hnovg : (!p.regs.any (fun x => decide (x ≥ 256))) = true
            · simp only [hnovg, guard, pure, ↓reduceIte, bind, Option.bind, Option.some.injEq] at hiss
              subst hiss
              exact ⟨fun _ hr => hr, fun _ => rfl⟩
            · simp [hnovg, guard, bind, Option.bind] at hiss
        cases herrCase : a.regs.err.isSome
        · simp only [herrCase, Bool.false_eq_true, ↓reduceIte] at hasync ⊢
          have hbSgpr : ∀ j < 4, (flushArchRegs a).sgpr (base + j) = a.regs.sgpr (base + j) := by
            intro j hj
            have hmo : base + j ∈ span base 4 := mem_span_offset base 4 j hj
            have hm : base + j ∈ (Inst.buffer st n dst addr base soff off).touches := by
              unfold Inst.touches
              exact List.mem_append_right _ hmo
            exact hsg (base + j) (hnoTouch (base + j) hm).2
          have hdescEq : decodeVSharp ((flushArchRegs a).sgpr base) ((flushArchRegs a).sgpr (base + 1))
              ((flushArchRegs a).sgpr (base + 2)) ((flushArchRegs a).sgpr (base + 3)) =
              decodeVSharp (a.regs.sgpr base) (a.regs.sgpr (base + 1))
              (a.regs.sgpr (base + 2)) (a.regs.sgpr (base + 3)) := by
            rw [show base = base + 0 by omega, hbSgpr 0 (by omega)]
            simp only [Nat.add_zero]
            rw [hbSgpr 1 (by omega), hbSgpr 2 (by omega), hbSgpr 3 (by omega)]
          have hsoffEq : readSrc32 (flushArchRegs a) soff = readSrc32 a.regs soff := by
            have hm : soff ∈ (Inst.buffer st n dst addr base soff off).touches := by
              simp [Inst.touches]
            exact readSrc32_flush_eq a soff hinv.lds_empty (hnoTouch soff hm).1 (hnoTouch soff hm).2
          have hvaddrEq : (flushArchRegs a).vgpr addr = a.regs.vgpr addr := by
            have hm : 256 + addr ∈ (Inst.buffer st n dst addr base soff off).touches := by
              simp [Inst.touches]
            rw [hvg addr]; simp only [hinv.lds_empty, List.flatMap_nil, List.append_nil]; exact (hnoTouch _ hm).1
          unfold evalInstCore at hasync ⊢
          by_cases hvalidEnc : (0 < n && base ≤ 100 && base % 4 == 0 && validScalarOp soff &&
              dst + n ≤ 256 && addr < 256) = true
          · simp only [hvalidEnc, ↓reduceIte, hdescEq, hsoffEq] at hasync ⊢
            have hnPos : 0 < n := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalidEnc
              exact hvalidEnc.1.1.1.1.1
            cases st
            · -- Load (`st = false`)
              simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hiss
              subst hiss
              simp only [Bool.false_eq_true, ↓reduceIte] at hasync ⊢
              have hloadEq : evalBufferLoad vram a.gl0Dirty (flushArchRegs a)
                  (decodeVSharp (a.regs.sgpr base) (a.regs.sgpr (base + 1)) (a.regs.sgpr (base + 2)) (a.regs.sgpr (base + 3)))
                  n dst addr (readSrc32 a.regs soff ⟨0, by decide⟩) off =
                  evalBufferLoad vram a.gl0Dirty a.regs
                  (decodeVSharp (a.regs.sgpr base) (a.regs.sgpr (base + 1)) (a.regs.sgpr (base + 2)) (a.regs.sgpr (base + 3)))
                  n dst addr (readSrc32 a.regs soff ⟨0, by decide⟩) off := by
                unfold evalBufferLoad
                suffices ∀ k idx,
                    evalBufferLoad.loop vram a.gl0Dirty (flushArchRegs a)
                      (decodeVSharp (a.regs.sgpr base) (a.regs.sgpr (base + 1)) (a.regs.sgpr (base + 2)) (a.regs.sgpr (base + 3)))
                      addr (readSrc32 a.regs soff ⟨0, by decide⟩) off k idx =
                    evalBufferLoad.loop vram a.gl0Dirty a.regs
                      (decodeVSharp (a.regs.sgpr base) (a.regs.sgpr (base + 1)) (a.regs.sgpr (base + 2)) (a.regs.sgpr (base + 3)))
                      addr (readSrc32 a.regs soff ⟨0, by decide⟩) off k idx from this n 0
                intro k
                induction k with
                | zero => intro _; rfl
                | succ k' ih =>
                  intro idx
                  unfold evalBufferLoad.loop
                  rw [hmask, hvaddrEq, ih (idx + 1)]
              rw [hloadEq]
              cases hld : evalBufferLoad vram a.gl0Dirty a.regs
                  (decodeVSharp (a.regs.sgpr base) (a.regs.sgpr (base + 1)) (a.regs.sgpr (base + 2)) (a.regs.sgpr (base + 3)))
                  n dst addr (readSrc32 a.regs soff ⟨0, by decide⟩) off with
              | error msg =>
                simp only [hld, Option.some.injEq] at hasync
                have hinvErr : AsyncSyncInv { regs := span (256 + dst) n ++ p.regs }
                    { a with regs := { a.regs with err := some msg } }
                    { regs := { (flushArchRegs a) with err := some msg }, gl0Dirty := a.gl0Dirty, log := a.log } :=
                  (AsyncSyncInv.mk (a := { a with regs := { a.regs with err := some msg } })
                    (by rw [flushToSync, flushArchRegs_setErr, flushGl0Dirty, hvsEmpty]; rfl)
                    hinv.lds_empty hinv.vm_nonempty hinv.smem_nonempty
                    hinv.vm_covered hinv.smem_covered hinv.smem_disj hinv.vs_covered).mono hpLe
                rw [← hasync]
                refine ⟨_, rfl, ?_⟩
                simpa [hvsEmpty] using hinvErr
              | ok pair =>
                rcases pair with ⟨vals, rds⟩
                simp only [hld, Option.some.injEq] at hasync
                subst hasync
                have hvlen : vals.length = n := evalBufferLoad_length _ _ _ _ _ _ _ _ _ _ _ hld
                refine ⟨_, rfl, ?_⟩
                refine ⟨?_, hinv.lds_empty, ?_, hinv.smem_nonempty, ?_, ?_, hinv.smem_disj,
                  fun hne => False.elim (hne (by simp [hvsEmpty]))⟩
                · simp only [flushToSync, flushGl0Dirty, hdirtyEq, hmask]
                  congr 1
                  unfold flushArchRegs
                  simp only [hinv.lds_empty, List.foldl_nil, List.foldl_append, List.foldl_cons]
                  suffices ∀ (es : List SmemLoadEntry) (r0 : ArchRegs),
                      es.foldl (fun acc e => setSgprBatch acc e.dst e.vals) (setVgprBatch r0 dst (a.regs.mask 126) vals) =
                      setVgprBatch (es.foldl (fun acc e => setSgprBatch acc e.dst e.vals) r0) dst (a.regs.mask 126) vals from
                    this a.lgkmQueue.smemSet _
                  intro es
                  induction es with
                  | nil => intro _; rfl
                  | cons e rest ihe =>
                    intro r0
                    simp only [List.foldl_cons]
                    rw [setSgprBatch_setVgprBatch_comm, ihe]
                · intro e he
                  rcases List.mem_append.mp he with h1 | h2
                  · exact hinv.vm_nonempty e h1
                  · simp only [List.mem_singleton] at h2; subst h2; rw [hvlen]; exact hnPos
                · intro r hr
                  simp only [AsyncWaveState.vmPendingRegs, List.flatMap_append] at hr
                  rcases List.mem_append.mp hr with h1 | h2
                  · exact List.mem_append_right _ (hinv.vm_covered r h1)
                  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                      VmemLoadEntry.regIds, hvlen] at h2
                    apply List.mem_append_left
                    simpa [span, Nat.add_assoc] using h2
                · intro r hr
                  obtain ⟨hrp, hrlt⟩ := hinv.smem_covered r hr
                  exact ⟨List.mem_append_right _ hrp, hrlt⟩
            · -- Store (`st = true`)
              simp only [↓reduceIte] at hiss hasync ⊢
              by_cases hnovg : (!p.regs.any (fun x => decide (x ≥ 256))) = true
              rotate_left
              · simp [hnovg, guard, bind, Option.bind] at hiss
              simp only [hnovg, guard, pure, ↓reduceIte, bind, Option.bind, Option.some.injEq] at hiss
              subst hiss
              have hstoreEq : evalBufferStore (flushArchRegs a)
                  (decodeVSharp (a.regs.sgpr base) (a.regs.sgpr (base + 1)) (a.regs.sgpr (base + 2)) (a.regs.sgpr (base + 3)))
                  n dst addr (readSrc32 a.regs soff ⟨0, by decide⟩) off =
                  evalBufferStore a.regs
                  (decodeVSharp (a.regs.sgpr base) (a.regs.sgpr (base + 1)) (a.regs.sgpr (base + 2)) (a.regs.sgpr (base + 3)))
                  n dst addr (readSrc32 a.regs soff ⟨0, by decide⟩) off := by
                unfold evalBufferStore
                suffices ∀ k idx, idx + k ≤ n →
                    evalBufferStore.loop (flushArchRegs a)
                      (decodeVSharp (a.regs.sgpr base) (a.regs.sgpr (base + 1)) (a.regs.sgpr (base + 2)) (a.regs.sgpr (base + 3)))
                      dst addr (readSrc32 a.regs soff ⟨0, by decide⟩) off k idx =
                    evalBufferStore.loop a.regs
                      (decodeVSharp (a.regs.sgpr base) (a.regs.sgpr (base + 1)) (a.regs.sgpr (base + 2)) (a.regs.sgpr (base + 3)))
                      dst addr (readSrc32 a.regs soff ⟨0, by decide⟩) off k idx from this n 0 (by omega)
                intro k
                induction k with
                | zero => intro _ _; rfl
                | succ k' ih =>
                  intro idx hbound
                  have hvsrcEq : (flushArchRegs a).vgpr (dst + idx) = a.regs.vgpr (dst + idx) := by
                    have hm : 256 + (dst + idx) ∈ (Inst.buffer true n dst addr base soff off).touches := by
                      simp only [Inst.touches, List.mem_append]; left; left
                      simpa [Nat.add_assoc] using mem_span_offset (256 + dst) n idx (by omega)
                    rw [hvg (dst + idx)]
                    simp only [hinv.lds_empty, List.flatMap_nil, List.append_nil]
                    exact (hnoTouch _ hm).1
                  unfold evalBufferStore.loop
                  rw [hmask, hvaddrEq, hvsrcEq, ih (idx + 1) (by omega)]
              rw [hstoreEq]
              cases hst : evalBufferStore a.regs
                  (decodeVSharp (a.regs.sgpr base) (a.regs.sgpr (base + 1)) (a.regs.sgpr (base + 2)) (a.regs.sgpr (base + 3)))
                  n dst addr (readSrc32 a.regs soff ⟨0, by decide⟩) off with
              | error msg =>
                simp only [hst, Option.some.injEq] at hasync
                have hinvErr : AsyncSyncInv { regs := p.regs, stores := true }
                    { a with regs := { a.regs with err := some msg } }
                    { regs := { (flushArchRegs a) with err := some msg }, gl0Dirty := a.gl0Dirty, log := a.log } :=
                  (AsyncSyncInv.mk (a := { a with regs := { a.regs with err := some msg } })
                    (by rw [flushToSync, flushArchRegs_setErr, flushGl0Dirty, hvsEmpty]; rfl)
                    hinv.lds_empty hinv.vm_nonempty hinv.smem_nonempty
                    hinv.vm_covered hinv.smem_covered hinv.smem_disj hinv.vs_covered).mono hpLe
                rw [← hasync]
                refine ⟨_, rfl, ?_⟩
                simpa [hvsEmpty] using hinvErr
              | ok wrs =>
                simp only [hst, Option.some.injEq] at hasync
                subst hasync
                refine ⟨_, rfl, ?_⟩
                refine ⟨?_, hinv.lds_empty, hinv.vm_nonempty, hinv.smem_nonempty,
                  hinv.vm_covered, hinv.smem_covered, hinv.smem_disj, fun _ => rfl⟩
                simp [flushToSync, flushArchRegs, flushGl0Dirty, hvsEmpty]
          · simp only [hvalidEnc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hasync ⊢
            have hinvErr : AsyncSyncInv p'
                { a with regs := { a.regs with err := some "invalid MUBUF operand encoding" } }
                { regs := { (flushArchRegs a) with err := some "invalid MUBUF operand encoding" }, gl0Dirty := a.gl0Dirty, log := a.log } :=
              (AsyncSyncInv.mk (a := { a with regs := { a.regs with err := some "invalid MUBUF operand encoding" } })
                (by rw [flushToSync, flushArchRegs_setErr, flushGl0Dirty, hvsEmpty]; rfl)
                hinv.lds_empty hinv.vm_nonempty hinv.smem_nonempty
                hinv.vm_covered hinv.smem_covered hinv.smem_disj hinv.vs_covered).mono hpLe
            rw [← hasync]
            refine ⟨_, rfl, ?_⟩
            simpa [hvsEmpty] using hinvErr
        · simp only [herrCase, ↓reduceIte, Option.some.injEq] at hasync ⊢
          subst hasync
          have hbaseInv : AsyncSyncInv p a { regs := flushArchRegs a, gl0Dirty := a.gl0Dirty, log := a.log } := by
            rw [← hdirtyEq]; change AsyncSyncInv p a (flushToSync a); rw [← hsEq]; exact hinv
          exact ⟨a, rfl, hbaseInv.mono hpLe⟩
  | global st n dst addr base off =>
      simp only [Pending.issue, hguard, guard, pure, ↓reduceIte, bind, Option.bind] at hiss
      cases hpst : p.stores with
      | true => simp [hpst, guard] at hiss
      | false =>
        simp only [hpst, Bool.not_false, guard, pure, ↓reduceIte, bind, Option.bind] at hiss
        have hvsEmpty : a.vsQueue = [] := by
          cases hq : a.vsQueue with
          | nil => rfl
          | cons _ _ => have := hinv.vs_covered (by simp [hq]); simp [hpst] at this
        have hdirtyEq : flushGl0Dirty a = a.gl0Dirty := by simp [flushGl0Dirty, hvsEmpty]
        have hpLe : p.Le p' := by
          cases st
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hiss
            subst hiss
            exact ⟨fun r hr => List.mem_append_right _ hr, fun h => by simp [hpst] at h⟩
          · simp only [↓reduceIte] at hiss
            by_cases hnovg : (!p.regs.any (fun x => decide (x ≥ 256))) = true
            · simp only [hnovg, guard, pure, ↓reduceIte, bind, Option.bind, Option.some.injEq] at hiss
              subst hiss
              exact ⟨fun _ hr => hr, fun _ => rfl⟩
            · simp [hnovg, guard, bind, Option.bind] at hiss
        dsimp only [asyncIssueInst] at hasync
        by_cases hso : (!smemOrder.isEmpty) = true; · simp [hso] at hasync
        simp only [hso, hnoVm, hnoLg, isVmemOrGlobal, hvsEmpty, List.isEmpty_nil, Bool.not_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hasync
        rw [hsEq]
        unfold syncStepInst flushToSync
        simp only [herr, hdirtyEq]
        cases herrCase : a.regs.err.isSome
        · simp only [herrCase, Bool.false_eq_true, ↓reduceIte, evalInstCore, Option.some.injEq] at hasync ⊢
          have hinvErr : AsyncSyncInv p'
              { a with regs := { a.regs with err := some "FLAT_GLBL disabled in V# raw-buffer compute profile" } }
              { regs := { (flushArchRegs a) with err := some "FLAT_GLBL disabled in V# raw-buffer compute profile" }, gl0Dirty := a.gl0Dirty, log := a.log } :=
            (AsyncSyncInv.mk (a := { a with regs := { a.regs with err := some "FLAT_GLBL disabled in V# raw-buffer compute profile" } })
              (by rw [flushToSync, flushArchRegs_setErr, flushGl0Dirty, hvsEmpty]; rfl)
              hinv.lds_empty hinv.vm_nonempty hinv.smem_nonempty
              hinv.vm_covered hinv.smem_covered hinv.smem_disj hinv.vs_covered).mono hpLe
          rw [← hasync]
          refine ⟨_, rfl, ?_⟩
          simpa [hvsEmpty] using hinvErr
        · simp only [herrCase, ↓reduceIte, Option.some.injEq] at hasync ⊢
          subst hasync
          have hbaseInv : AsyncSyncInv p a { regs := flushArchRegs a, gl0Dirty := a.gl0Dirty, log := a.log } := by
            rw [← hdirtyEq]; change AsyncSyncInv p a (flushToSync a); rw [← hsEq]; exact hinv
          exact ⟨a, rfl, hbaseInv.mono hpLe⟩

/-! ### Continuation-Stack Typing (`StackSafe`) & Full `asyncWave_eq_syncWave_of_waitcnt` -/

inductive StackSafe : Pending → List Code → Prop where
  | done {p : Pending} (hempty : p.regs = [] ∧ p.stores = false) :
      StackSafe p []
  | cons {p q q' : Pending} {c : Code} {ks : List Code}
      (hc : hazards c p = some q)
      (hle : q.Le q')
      (hks : StackSafe q' ks) :
      StackSafe p (c :: ks)

theorem stackSafe_of_checkWaitcnt {c : Code} (hw : checkWaitcnt c = true) :
    StackSafe {} [c] := by
  unfold checkWaitcnt at hw
  cases hh : hazards c {} with
  | none => simp [hh] at hw
  | some q =>
    simp only [hh, Bool.and_eq_true, Bool.not_eq_true'] at hw
    exact .cons hh (Pending.Le.refl q) (.done ⟨List.isEmpty_iff.mp hw.1, hw.2⟩)

/-- Small-step simulation of one `WaveAction` (background queue completion OR instruction step). -/
theorem asyncStepWave_sim (vram : Vram) {p : Pending} {ks : List Code}
    {a : AsyncWaveState} {s : SyncWaveState} {act : WaveAction}
    {res : Except AsyncHazard (List Code × AsyncWaveState)}
    (hsafe : StackSafe p ks)
    (hinv : AsyncSyncInv p a s)
    (hstep : asyncStepWave vram ks a act = some res) :
    ∃ p' ks' a' s',
      res = .ok (ks', a') ∧
      StackSafe p' ks' ∧
      AsyncSyncInv p' a' s' ∧
      syncEvalStack vram ks' s' = syncEvalStack vram ks s := by
  cases act with
  | bg ev =>
    unfold asyncStepWave at hstep
    cases hbg : applyBgCompletion a ev with
    | none => simp [hbg] at hstep
    | some a' =>
      simp only [hbg, Option.map_some, Option.some.injEq] at hstep
      subst hstep
      exact ⟨p, ks, a', s, rfl, hsafe, hinv.bg_step hbg, rfl⟩
  | step smemOrder =>
    cases hsafe with
    | done _ =>
      dsimp only [asyncStepWave] at hstep; simp at hstep
    | @cons _ q q' c restKs hc hle hks =>
      cases c with
      | stop =>
        simp only [hazards, Option.some.injEq] at hc
        subst hc
        dsimp only [asyncStepWave] at hstep
        by_cases hso : (!smemOrder.isEmpty) = true; · simp [hso] at hstep
        simp only [hso, Bool.false_eq_true, ↓reduceIte] at hstep
        cases restKs with
        | nil =>
          cases hks with
          | done hemp =>
            have hpEmptyRegs : p.regs = [] := by
              cases hr : p.regs with
              | nil => rfl
              | cons x xs =>
                have := hle.1 x (by simp [hr])
                simp [hemp.1] at this
            have hpEmptyStores : p.stores = false := by
              cases hs : p.stores with
              | false => rfl
              | true =>
                have := hle.2 hs
                simp [hemp.2] at this
            simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            have hinv' := (drainAllVs_inv hinv).mono
              (p₂ := {}) ⟨fun r hr => by simp [hpEmptyRegs] at hr, fun h => by simp at h⟩
            exact ⟨{}, [], drainAllVs a, s, rfl, .done ⟨rfl, rfl⟩, hinv', rfl⟩
        | cons k ks' =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          exact ⟨q', k :: ks', a, s, rfl, hks, hinv.mono hle, rfl⟩
      | skip cond body rest =>
        simp only [hazards, bind, Option.bind] at hc
        cases hbody : hazards body p with
        | none => simp [hbody] at hc
        | some qb =>
          simp only [hbody] at hc
          dsimp only [asyncStepWave] at hstep
          by_cases hso : (!smemOrder.isEmpty) = true; · simp [hso] at hstep
          simp only [hso, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          have hcondEq : evalCond a.regs cond = evalCond s.regs cond := by
            rw [← hinv.flush_eq]; simp [flushToSync, evalCond_flush]
          have hsafeRest : StackSafe (p.join qb) (rest :: restKs) := .cons hc hle hks
          by_cases htaken : evalCond a.regs cond = true
          · have hstaken : evalCond s.regs cond = true := hcondEq ▸ htaken
            simp only [htaken, ↓reduceIte]
            refine ⟨p.join qb, rest :: restKs, a, s, rfl, hsafeRest,
                    hinv.mono (Pending.le_join_left p qb), ?_⟩
            simp [syncEvalStack, syncRunCode, hstaken]
          · have hstaken : evalCond s.regs cond = false := by
              cases hb : evalCond s.regs cond <;> simp_all
            have hbtaken : evalCond a.regs cond = false := by
              cases hb : evalCond a.regs cond <;> simp_all
            simp only [hbtaken, Bool.false_eq_true, ↓reduceIte]
            refine ⟨p, body :: rest :: restKs, a, s, rfl,
                    .cons hbody (Pending.le_join_right p qb) hsafeRest, hinv, ?_⟩
            simp [syncEvalStack, syncRunCode, hstaken]
      | next inst rest =>
        simp only [hazards, bind, Option.bind] at hc
        cases hiss : p.issue inst with
        | none => simp [hiss] at hc
        | some p1 =>
          simp only [hiss] at hc
          dsimp only [asyncStepWave] at hstep
          cases hasync : asyncIssueInst vram a inst smemOrder with
          | none => simp [hasync] at hstep
          | some resInst =>
            simp only [hasync, Option.map_some, Option.some.injEq] at hstep
            obtain ⟨a', hresOk, hinv'⟩ := asyncIssueInst_inv vram inst smemOrder hinv hiss hasync
            subst hresOk
            simp only [Except.map] at hstep
            subst hstep
            exact ⟨p1, rest :: restKs, a', syncStepInst vram inst s, rfl,
                    .cons hc hle hks, hinv', rfl⟩

/-- Induction over any finite trace of asynchronous wave actions. -/
theorem runAsyncTrace_sim (vram : Vram) (trace : List WaveAction)
    {p : Pending} {ks : List Code} {a : AsyncWaveState} {s : SyncWaveState}
    {res : Except AsyncHazard (List Code × AsyncWaveState)}
    (hsafe : StackSafe p ks)
    (hinv : AsyncSyncInv p a s)
    (hrun : runAsyncTrace vram ks a trace = some res) :
    ∃ p' ks' a' s',
      res = .ok (ks', a') ∧
      StackSafe p' ks' ∧
      AsyncSyncInv p' a' s' ∧
      syncEvalStack vram ks' s' = syncEvalStack vram ks s := by
  induction trace generalizing p ks a s with
  | nil =>
    simp only [runAsyncTrace, Option.some.injEq] at hrun
    subst hrun
    exact ⟨p, ks, a, s, rfl, hsafe, hinv, rfl⟩
  | cons act rest ih =>
    unfold runAsyncTrace at hrun
    cases hstep : asyncStepWave vram ks a act with
    | none => simp [hstep, bind, Option.bind] at hrun
    | some stepRes =>
      obtain ⟨p1, ks1, a1, s1, hok, hsafe1, hinv1, heval1⟩ :=
        asyncStepWave_sim vram hsafe hinv hstep
      subst hok
      simp only [hstep, bind, Option.bind] at hrun
      obtain ⟨p2, ks2, a2, s2, hok2, hsafe2, hinv2, heval2⟩ := ih hsafe1 hinv1 hrun
      exact ⟨p2, ks2, a2, s2, hok2, hsafe2, hinv2, heval2.trans heval1⟩

/-- **Theorem 1 (`asyncWave_eq_syncWave_of_waitcnt`)**:
    Under *every* legal hardware completion schedule (`trace : List WaveAction`), a `Waitcnt`-valid
    RDNA 2 program (`checkWaitcnt c = true`) never triggers an asynchronous queue hazard fault
    and, upon wave completion (`ks = []`), drains all hardware queues (`vmQueue`, `lgkmQueue`,
    `vsQueue`) and computes the exact same architectural register state, `gl0Dirty` write buffer,
    and memory access footprint as synchronous wave semantics! -/
theorem asyncWave_eq_syncWave_of_waitcnt (vram : Vram) (c : Code)
    (initRegs : ArchRegs) (trace : List WaveAction)
    {res : Except AsyncHazard (List Code × AsyncWaveState)}
    (hwait : checkWaitcnt c = true)
    (hrun : runAsyncTrace vram [c] (AsyncWaveState.init initRegs) trace = some res) :
    (∀ haz, res ≠ .error haz) ∧
    (∀ finalAsync, res = .ok ([], finalAsync) →
      let syncOut := syncRunCode vram c (SyncWaveState.init initRegs)
      finalAsync.queuesEmpty = true ∧
      finalAsync.regs = syncOut.regs ∧
      finalAsync.gl0Dirty = syncOut.gl0Dirty ∧
      finalAsync.log = syncOut.log) := by
  obtain ⟨p', ks', a', s', hok, hsafe', hinv', heval'⟩ :=
    runAsyncTrace_sim vram trace (stackSafe_of_checkWaitcnt hwait) (AsyncSyncInv.init initRegs) hrun
  refine ⟨(by intro haz h; rw [hok] at h; cases h), ?_⟩
  intro finalAsync hfin
  rw [hok] at hfin
  simp only [Except.ok.injEq, Prod.mk.injEq] at hfin
  rcases hfin with ⟨hksEmpty, rfl⟩
  subst hksEmpty
  have hemp : p'.regs = [] ∧ p'.stores = false := by
    have haux : ∀ (q : Pending) (ks : List Code), StackSafe q ks → ks = [] → q.regs = [] ∧ q.stores = false := by
      intro q ks h
      induction h with
      | done he => intro _; exact he
      | cons _ _ _ _ => intro hnil; cases hnil
    exact haux p' [] hsafe' rfl
  simp only [syncEvalStack] at heval'
  subst heval'
  exact hinv'.queues_empty_of_pending_empty hemp.1 hemp.2

/-- Construct a canonical legal asynchronous execution trace for any `Code` (proving non-vacuity
    of universal quantification over all legal completion schedules). -/
def canonicalSmemOrder (n : Nat) : List Nat := List.replicate n 0

theorem drainSmemOrder_canonical (a : AsyncWaveState) :
    ∃ a', drainSmemOrder (canonicalSmemOrder a.lgkmQueue.smemSet.length) a = some a' := by
  unfold canonicalSmemOrder
  generalize hn : a.lgkmQueue.smemSet.length = n
  induction n generalizing a with
  | zero =>
    cases hq : a.lgkmQueue.smemSet with
    | nil => exact ⟨a, by simp [drainSmemOrder, hq]⟩
    | cons _ _ => simp [hq] at hn
  | succ k ih =>
    cases hq : a.lgkmQueue.smemSet with
    | nil => simp [hq] at hn
    | cons e rest =>
      simp only [hq, List.length_cons, Nat.add_right_cancel_iff] at hn
      let a1 : AsyncWaveState :=
        { a with
          regs := setSgprBatch a.regs e.dst e.vals
          lgkmQueue := { a.lgkmQueue with smemSet := rest } }
      obtain ⟨a', ha'⟩ := ih a1 hn
      refine ⟨a', ?_⟩
      simp [List.replicate_succ, drainSmemOrder, applyBgCompletion, hq, removeAtIdx, bind, Option.bind]
      exact ha'

theorem runAsyncTrace_append (vram : Vram) (ks : List Code) (a : AsyncWaveState)
    (t1 t2 : List WaveAction) {ks1 : List Code} {a1 : AsyncWaveState}
    (h1 : runAsyncTrace vram ks a t1 = some (.ok (ks1, a1))) :
    runAsyncTrace vram ks a (t1 ++ t2) = runAsyncTrace vram ks1 a1 t2 := by
  induction t1 generalizing ks a with
  | nil =>
    simp only [runAsyncTrace, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; rfl
  | cons act rest ih =>
    simp only [runAsyncTrace] at h1
    cases hs : asyncStepWave vram ks a act with
    | none => simp [hs, bind, Option.bind] at h1
    | some stepRes =>
      cases stepRes with
      | error haz => simp [hs, bind, Option.bind] at h1
      | ok pair =>
        rcases pair with ⟨ks', a'⟩
        simp only [hs, bind, Option.bind] at h1
        rw [List.cons_append, runAsyncTrace, hs]
        simpa [bind, Option.bind] using ih ks' a' h1

private theorem drainVmFifo_smemSet_eq (m : Nat) (x : AsyncWaveState) :
    (drainVmFifo m x).lgkmQueue.smemSet = x.lgkmQueue.smemSet := by
  induction m generalizing x with
  | zero => rfl
  | succ m' ih =>
    unfold drainVmFifo
    cases x.vmQueue with
    | nil => rfl
    | cons _ _ => exact ih _

/-- Every `Waitcnt`-valid `Code` admits a complete, terminating legal asynchronous trace. -/
theorem exists_legal_async_trace (vram : Vram) (c : Code) (initRegs : ArchRegs)
    (hwait : checkWaitcnt c = true) :
    ∃ (trace : List WaveAction) (finalAsync : AsyncWaveState),
      runAsyncTrace vram [c] (AsyncWaveState.init initRegs) trace = some (.ok ([], finalAsync)) := by
  suffices ∀ (reg : Code) (ks : List Code) (p : Pending) (a : AsyncWaveState) (s : SyncWaveState),
      StackSafe p (reg :: ks) →
      AsyncSyncInv p a s →
      ∃ (tr : List WaveAction) (p' : Pending) (a' : AsyncWaveState),
        runAsyncTrace vram (reg :: ks) a tr = some (.ok (ks, a')) ∧
        StackSafe p' ks ∧
        AsyncSyncInv p' a' (syncRunCode vram reg s) by
    obtain ⟨tr, _, finalAsync, hrun, _, _⟩ :=
      this c [] {} (AsyncWaveState.init initRegs) (SyncWaveState.init initRegs)
        (stackSafe_of_checkWaitcnt hwait) (AsyncSyncInv.init initRegs)
    exact ⟨tr, finalAsync, hrun⟩
  intro reg
  induction reg with
  | stop =>
    intro ks p a s hsafe hinv
    cases hsafe with
    | @cons _ q q' _ _ hc hle hks =>
      simp only [hazards, Option.some.injEq] at hc; subst hc
      cases ks with
      | nil =>
        refine ⟨[.step []], {}, drainAllVs a, ?_, .done ⟨rfl, rfl⟩, ?_⟩
        · simp [runAsyncTrace, asyncStepWave, bind, Option.bind]
        · cases hks with
          | done hemp =>
            have hpRegs : p.regs = [] := by
              cases hr : p.regs with
              | nil => rfl
              | cons x _ => have := hle.1 x (by simp [hr]); simp [hemp.1] at this
            exact (drainAllVs_inv hinv).mono
              ⟨fun r hr => by simp [hpRegs] at hr, fun h => by simp at h⟩
      | cons k ks' =>
        refine ⟨[.step []], q', a, ?_, hks, hinv.mono hle⟩
        simp [runAsyncTrace, asyncStepWave, bind, Option.bind]
  | next inst rest ih =>
    intro ks p a s hsafe hinv
    cases hsafe with
    | @cons _ q q' _ _ hc hle hks =>
      simp only [hazards, bind, Option.bind] at hc
      cases hiss : p.issue inst with
      | none => simp [hiss] at hc
      | some p1 =>
        simp only [hiss] at hc
        let ord : List Nat :=
          match inst with
          | .wait imm =>
            if bits imm 8 6 == 0 then canonicalSmemOrder a.lgkmQueue.smemSet.length else []
          | _ => []
        have hexInst : ∃ resInst, asyncIssueInst vram a inst ord = some resInst := by
          cases inst with
          | wait imm =>
            dsimp only [ord, asyncIssueInst]
            unfold execAsyncWaitcnt
            by_cases hlg : bits imm 8 6 == 0
            · simp only [hlg, ↓reduceIte]
              rw [drainLdsFifo_of_empty _ _ (drainVmFifo_inv _ hinv).lds_empty]
              have hlenEq : (drainVmFifo (a.vmQueue.length - (bits imm 0 4 + 16 * bits imm 14 2)) a).lgkmQueue.smemSet.length =
                  a.lgkmQueue.smemSet.length := by
                rw [drainVmFifo_smemSet_eq]
              rw [← hlenEq]
              obtain ⟨a', ha'⟩ := drainSmemOrder_canonical
                (drainVmFifo (a.vmQueue.length - (bits imm 0 4 + 16 * bits imm 14 2)) a)
              exact ⟨.ok a', by simp [ha']⟩
            · simp [hlg]
          | waitStore =>
            dsimp only [ord, asyncIssueInst]; exact ⟨.ok (drainAllVs a), rfl⟩
          | _ =>
            all_goals (
              dsimp only [ord, asyncIssueInst]
              simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              split; · exact ⟨_, rfl⟩
              split; · exact ⟨_, rfl⟩
              split; · exact ⟨_, rfl⟩
              split; · exact ⟨_, rfl⟩
              split <;> exact ⟨_, rfl⟩
            )
        obtain ⟨resInst, hi⟩ := hexInst
        obtain ⟨a1, hrOk, hinv1⟩ := asyncIssueInst_inv vram inst ord hinv hiss hi
        subst hrOk
        have hstep : asyncStepWave vram ((.next inst rest) :: ks) a (.step ord) = some (.ok (rest :: ks, a1)) := by
          simp [asyncStepWave, hi, Except.map]
        have hsafe1 : StackSafe p1 (rest :: ks) := .cons hc hle hks
        obtain ⟨tr2, p2, a2, hrun2, hsafe2, hinv2⟩ := ih ks p1 a1 (syncStepInst vram inst s) hsafe1 hinv1
        refine ⟨(.step ord) :: tr2, p2, a2, ?_, hsafe2, hinv2⟩
        unfold runAsyncTrace
        rw [hstep]
        simpa [bind, Option.bind] using hrun2
  | skip cond body rest ihb ihr =>
    intro ks p a s hsafe hinv
    cases hsafe with
    | @cons _ q q' _ _ hc hle hks =>
      simp only [hazards, bind, Option.bind] at hc
      cases hbody : hazards body p with
      | none => simp [hbody] at hc
      | some qb =>
        simp only [hbody] at hc
        have hcondEq : evalCond a.regs cond = evalCond s.regs cond := by
          rw [← hinv.flush_eq]; simp [flushToSync, evalCond_flush]
        have hsafeRest : StackSafe (p.join qb) (rest :: ks) := .cons hc hle hks
        by_cases htaken : evalCond a.regs cond = true
        · have hstaken : evalCond s.regs cond = true := hcondEq ▸ htaken
          obtain ⟨trR, pR, aR, hrunR, hsafeR, hinvR⟩ :=
            ihr ks (p.join qb) a s hsafeRest (hinv.mono (Pending.le_join_left p qb))
          refine ⟨(.step []) :: trR, pR, aR, ?_, hsafeR, by simpa [syncRunCode, hstaken] using hinvR⟩
          unfold runAsyncTrace asyncStepWave
          simpa [htaken, bind, Option.bind] using hrunR
        · have hbtaken : evalCond a.regs cond = false := by cases hb : evalCond a.regs cond <;> simp_all
          have hstaken : evalCond s.regs cond = false := hcondEq ▸ hbtaken
          have hsafeBody : StackSafe p (body :: rest :: ks) :=
            .cons hbody (Pending.le_join_right p qb) hsafeRest
          obtain ⟨trB, pB, aB, hrunB, hsafeB, hinvB⟩ := ihb (rest :: ks) p a s hsafeBody hinv
          obtain ⟨trR, pR, aR, hrunR, hsafeR, hinvR⟩ :=
            ihr ks pB aB (syncRunCode vram body s) hsafeB hinvB
          refine ⟨(.step []) :: (trB ++ trR), pR, aR, ?_, hsafeR,
                  by simpa [syncRunCode, hstaken] using hinvR⟩
          have h1 : runAsyncTrace vram ((.skip cond body rest) :: ks) a ((.step []) :: trB) =
              some (.ok (rest :: ks, aB)) := by
            unfold runAsyncTrace asyncStepWave
            simpa [hbtaken, bind, Option.bind] using hrunB
          rw [show (.step []) :: (trB ++ trR) = ((.step []) :: trB) ++ trR from rfl,
              runAsyncTrace_append vram _ a _ trR h1]
          exact hrunR

/-! ## 6. Concurrent Out-of-Order Multi-Wave Weak-Memory Dispatch (`MultiWaveState`) -/

/-- Lookup the latest write to `addr` in a wave's private `gl0Dirty` buffer (`none` if clean). -/
def lookupDirty : Gl0Dirty → UInt64 → Option UInt32
  | [], _ => none
  | (k, v) :: rest, a => if k == a then some v else lookupDirty rest a

theorem gl0Read_eq_lookupDirty (vram : Vram) (dirty : Gl0Dirty) (addr : UInt64) :
    gl0Read vram dirty addr = (lookupDirty dirty addr).getD (vram addr) := by
  induction dirty with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [gl0Read, lookupDirty]
    split <;> simp [ih]

/-- Per-wave execution slot inside a concurrent multi-wave dispatch. -/
structure WaveSlot where
  ks    : List Code
  state : AsyncWaveState

/-- Multi-wave GPU dispatch state with incoherent per-wave `gl0Dirty` write buffers and dynamic
    cross-wave read-write / write-write `raceFault` detection. -/
structure MultiWaveState (numWaves : Nat) where
  initVram  : Vram
  waves     : Fin numWaves → WaveSlot
  raceFault : Bool := false

/-- Initialize a multi-wave dispatch of `numWaves` Wave64 workgroups running `c : Code`. -/
def MultiWaveState.init (numWaves : Nat) (vram : Vram) (c : Code)
    (waveInit : Fin numWaves → ArchRegs) : MultiWaveState numWaves where
  initVram  := vram
  waves     := fun w => { ks := [c], state := AsyncWaveState.init (waveInit w) }
  raceFault := false

/-- Interleaved concurrent schedule event: `(waveId, action)`. -/
abbrev ConcurrentEvent (numWaves : Nat) := Fin numWaves × WaveAction

/-- Check whether `logA` has a write-write or write-read conflict with `logB`. -/
def logsConflict (logA logB : AccessLog) : Bool :=
  logA.writes.any (fun addr => logB.writes.contains addr || logB.reads.contains addr) ||
  logA.reads.any (fun addr => logB.writes.contains addr)

/-- Step one wave in a concurrent multi-wave dispatch.
    Notice wave `w` reads ONLY `ms.initVram` overlaid with its own incoherent `slot.state.gl0Dirty`
    (other waves' `gl0Dirty` writes are invisible during the dispatch!), and any address conflict
    against another wave `w' ≠ w` sets `raceFault := true`. -/
def stepMultiWave {numWaves : Nat} (ms : MultiWaveState numWaves)
    (ev : ConcurrentEvent numWaves) :
    Option (Except (Fin numWaves × AsyncHazard) (MultiWaveState numWaves)) := do
  let (w, act) := ev
  let slot := ms.waves w
  match ← asyncStepWave ms.initVram slot.ks slot.state act with
  | .error haz => some (.error (w, haz))
  | .ok (ks', a') =>
    let conflict := (List.finRange numWaves).any (fun w' =>
      (w' != w) && logsConflict a'.log (ms.waves w').state.log)
    some (.ok {
      ms with
      waves := fun u => if u == w then { ks := ks', state := a' } else ms.waves u
      raceFault := ms.raceFault || conflict
    })

/-- Execute an arbitrary interleaved concurrent multi-wave schedule. -/
def runMultiWaveSchedule {numWaves : Nat} :
    MultiWaveState numWaves → List (ConcurrentEvent numWaves) →
      Option (Except (Fin numWaves × AsyncHazard) (MultiWaveState numWaves))
  | ms, [] => some (.ok ms)
  | ms, ev :: rest => do
    match ← stepMultiWave ms ev with
    | .error err => some (.error err)
    | .ok ms' => runMultiWaveSchedule ms' rest

/-- True when every wave in `ms` has halted (`ks = []`) without architectural fault. -/
def MultiWaveState.allHaltedOk {numWaves : Nat} (ms : MultiWaveState numWaves) : Bool :=
  (List.finRange numWaves).all (fun w =>
    (ms.waves w).ks.isEmpty && (ms.waves w).state.regs.err.isNone)

/-- Commit a finished, race-free multi-wave dispatch back to global VRAM. -/
def commitMultiWave {numWaves : Nat} (ms : MultiWaveState numWaves) : Option Vram :=
  if ms.raceFault || !ms.allHaltedOk then none
  else
    some (fun addr =>
      ((List.finRange numWaves).findSome? (fun w =>
        lookupDirty (ms.waves w).state.gl0Dirty addr)).getD (ms.initVram addr))

/-- Canonical synchronous final VRAM for a race-free multi-wave dispatch. -/
def syncCommittedVram (numWaves : Nat) (vram : Vram) (c : Code)
    (waveInit : Fin numWaves → ArchRegs) : Vram :=
  fun addr =>
    ((List.finRange numWaves).findSome? (fun w =>
      lookupDirty (syncRunCode vram c (SyncWaveState.init (waveInit w))).gl0Dirty addr)).getD
      (vram addr)

/-- Project a concurrent multi-wave schedule onto the local `WaveAction` sub-trace of wave `w`. -/
def waveSubtrace {numWaves : Nat} (w : Fin numWaves) :
    List (ConcurrentEvent numWaves) → List WaveAction
  | [] => []
  | (u, act) :: rest =>
    if u == w then act :: waveSubtrace w rest else waveSubtrace w rest

/-- Wave isolation lemma: because `gl0Dirty` buffers are incoherent across waves during a dispatch,
    each wave `w`'s execution state along any concurrent schedule equals its isolated single-wave
    execution along `waveSubtrace w sched`! -/
theorem multiWave_wave_isolation {numWaves : Nat} (ms ms' : MultiWaveState numWaves)
    (sched : List (ConcurrentEvent numWaves))
    (hrun : runMultiWaveSchedule ms sched = some (.ok ms')) :
    ms'.initVram = ms.initVram ∧
    ∀ w : Fin numWaves,
      runAsyncTrace ms.initVram (ms.waves w).ks (ms.waves w).state (waveSubtrace w sched) =
        some (.ok ((ms'.waves w).ks, (ms'.waves w).state)) := by
  induction sched generalizing ms with
  | nil =>
    simp only [runMultiWaveSchedule, Option.some.injEq, Except.ok.injEq] at hrun
    subst hrun
    exact ⟨rfl, fun _ => rfl⟩
  | cons ev rest ih =>
    rcases ev with ⟨u, act⟩
    unfold runMultiWaveSchedule stepMultiWave at hrun
    cases hstep : asyncStepWave ms.initVram (ms.waves u).ks (ms.waves u).state act with
    | none => simp [hstep, bind, Option.bind] at hrun
    | some stepRes =>
      cases stepRes with
      | error haz => simp [hstep, bind, Option.bind] at hrun
      | ok pair =>
        rcases pair with ⟨ks', a'⟩
        simp only [hstep, bind, Option.bind] at hrun
        obtain ⟨hvram, hsub⟩ := ih _ hrun
        refine ⟨hvram, fun w => ?_⟩
        by_cases huw : u == w
        · have heq : u = w := beq_iff_eq.mp huw
          subst heq
          simp only [waveSubtrace, beq_self_eq_true, ↓reduceIte, runAsyncTrace, hstep, bind, Option.bind]
          simpa using hsub u
        · simp only [waveSubtrace, huw, Bool.false_eq_true, ↓reduceIte]
          have hneq : w ≠ u := fun h => huw (beq_iff_eq.mpr h.symm)
          have hwne : (w == u) = false := beq_false_of_ne hneq
          simpa [hwne] using hsub w

/-- No concurrent schedule step ever triggers an `AsyncHazard` on a `Waitcnt`-valid program. -/
theorem multiWave_no_async_hazard {numWaves : Nat} (vram : Vram) (c : Code)
    (waveInit : Fin numWaves → ArchRegs) (sched : List (ConcurrentEvent numWaves))
    {res : Except (Fin numWaves × AsyncHazard) (MultiWaveState numWaves)}
    (hwait : checkWaitcnt c = true)
    (hrun : runMultiWaveSchedule (MultiWaveState.init numWaves vram c waveInit) sched = some res) :
    ∀ w haz, res ≠ .error (w, haz) := by
  -- Generalize over intermediate `ms` where every wave `w` satisfies `StackSafe` & `AsyncSyncInv`!
  suffices ∀ (ms : MultiWaveState numWaves),
      (∀ w : Fin numWaves, ∃ p s, StackSafe p (ms.waves w).ks ∧ AsyncSyncInv p (ms.waves w).state s) →
      runMultiWaveSchedule ms sched = some res →
      ∀ w haz, res ≠ .error (w, haz) by
    refine this (MultiWaveState.init numWaves vram c waveInit) (fun w => ?_) hrun
    exact ⟨{}, SyncWaveState.init (waveInit w), stackSafe_of_checkWaitcnt hwait, AsyncSyncInv.init (waveInit w)⟩
  clear hrun
  induction sched with
  | nil =>
    intro ms _ hr w haz herr
    simp only [runMultiWaveSchedule, Option.some.injEq] at hr
    rw [← hr] at herr; cases herr
  | cons ev rest ih =>
    rcases ev with ⟨u, act⟩
    intro ms hinv hr
    unfold runMultiWaveSchedule stepMultiWave at hr
    obtain ⟨pu, su, hsafeU, hinvU⟩ := hinv u
    cases hstep : asyncStepWave ms.initVram (ms.waves u).ks (ms.waves u).state act with
    | none => simp [hstep, bind, Option.bind] at hr
    | some stepRes =>
      rcases asyncStepWave_sim ms.initVram hsafeU hinvU hstep with ⟨pu', ks', a', su', hok, hsafeU', hinvU', _⟩
      subst hok
      simp only [hstep, bind, Option.bind] at hr
      let ms1 : MultiWaveState numWaves := {
        ms with
        waves := fun u_1 => if u_1 == u then { ks := ks', state := a' } else ms.waves u_1
        raceFault := ms.raceFault || (List.finRange numWaves).any (fun w' => (w' != u) && logsConflict a'.log (ms.waves w').state.log)
      }
      refine ih ms1 (fun w => ?_) hr
      dsimp only [ms1]
      by_cases hwu : w == u
      · have heq := beq_iff_eq.mp hwu; subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        exact ⟨pu', su', hsafeU', hinvU'⟩
      · simp only [hwu, Bool.false_eq_true, ↓reduceIte]
        exact hinv w

/-- Access logs grow monotonically into the final synchronous access log along any `StackSafe` execution. -/
private theorem syncEvalStack_log_sub (vram : Vram) (ks : List Code) (s : SyncWaveState) :
    (∀ x ∈ s.log.reads, x ∈ (syncEvalStack vram ks s).log.reads) ∧
    (∀ x ∈ s.log.writes, x ∈ (syncEvalStack vram ks s).log.writes) := by
  have hcode : ∀ (c : Code) (st : SyncWaveState),
      (∀ x ∈ st.log.reads, x ∈ (syncRunCode vram c st).log.reads) ∧
      (∀ x ∈ st.log.writes, x ∈ (syncRunCode vram c st).log.writes) := by
    intro c
    induction c with
    | stop => intro _; exact ⟨fun _ h => h, fun _ h => h⟩
    | next i rest ih =>
      intro st
      have hinst : (∀ x ∈ st.log.reads, x ∈ (syncStepInst vram i st).log.reads) ∧
          (∀ x ∈ st.log.writes, x ∈ (syncStepInst vram i st).log.writes) := by
        unfold syncStepInst
        split
        · exact ⟨fun _ h => h, fun _ h => h⟩
        · split <;> refine ⟨fun _ h => ?_, fun _ h => ?_⟩ <;> simp [h]
      have ⟨hr, hw⟩ := ih (syncStepInst vram i st)
      exact ⟨fun x hx => hr x (hinst.1 x hx), fun x hx => hw x (hinst.2 x hx)⟩
    | skip cond body rest ihb ihr =>
      intro st
      simp only [syncRunCode]
      split
      · exact ihr st
      · have ⟨br, bw⟩ := ihb st
        have ⟨rr, rw_⟩ := ihr (syncRunCode vram body st)
        exact ⟨fun x hx => rr x (br x hx), fun x hx => rw_ x (bw x hx)⟩
  induction ks generalizing s with
  | nil => exact ⟨fun _ h => h, fun _ h => h⟩
  | cons c rest ih =>
    simp only [syncEvalStack]
    have ⟨cr, cw⟩ := hcode c s
    have ⟨rr, rw_⟩ := ih (syncRunCode vram c s)
    exact ⟨fun x hx => rr x (cr x hx), fun x hx => rw_ x (cw x hx)⟩

/-- Per-`(waveId, laneId)` disjoint memory footprint specification for concurrent GPU dispatches. -/
structure DisjointLaneFootprints (numWaves : Nat) (vram : Vram) (c : Code)
    (waveInit : Fin numWaves → ArchRegs)
    (laneWriteFootprint : Fin numWaves → Lane → UInt64 → Prop)
    (sharedReadOnly : UInt64 → Prop) : Prop where
  /-- Distinct `(waveId, laneId)` pairs have pairwise disjoint writable dword footprints. -/
  lanes_disjoint :
    ∀ w₁ i₁ w₂ i₂ a, (w₁, i₁) ≠ (w₂, i₂) →
      laneWriteFootprint w₁ i₁ a → laneWriteFootprint w₂ i₂ a → False
  /-- Writable per-lane footprints never overlap read-only shared regions (e.g. descriptor tables). -/
  ro_disjoint :
    ∀ w i a, laneWriteFootprint w i a → sharedReadOnly a → False
  /-- Each wave's synchronous execution halts cleanly (`err = none`), writing only inside its own
      lanes' footprints and reading only inside its own lanes' footprints or `sharedReadOnly`. -/
  wave_footprint_ok :
    ∀ w : Fin numWaves,
      let out := syncRunCode vram c (SyncWaveState.init (waveInit w))
      out.regs.err = none ∧
      (∀ a ∈ out.log.writes, ∃ i : Lane, laneWriteFootprint w i a) ∧
      (∀ a ∈ out.log.reads, (∃ i : Lane, laneWriteFootprint w i a) ∨ sharedReadOnly a)

/-- **Theorem 2 (`concurrentDispatch_confluent_of_disjoint_lanes`)**:
    When `checkWaitcnt c = true` and per-lane `V#` / address bounds assign disjoint writable dword
    footprints to distinct `(waveId, laneId)` pairs disjoint from `sharedReadOnly`, *every*
    interleaved concurrent multi-wave schedule `sched` is hazard-free and race-free
    (`raceFault = false`), and every complete schedule where all waves reach `s_endpgm` commits
    the **exact same deterministic final VRAM** (`syncCommittedVram`)! -/
theorem concurrentDispatch_confluent_of_disjoint_lanes
    {numWaves : Nat} (vram : Vram) (c : Code)
    (waveInit : Fin numWaves → ArchRegs)
    (laneWriteFootprint : Fin numWaves → Lane → UInt64 → Prop)
    (sharedReadOnly : UInt64 → Prop)
    (sched : List (ConcurrentEvent numWaves))
    {res : Except (Fin numWaves × AsyncHazard) (MultiWaveState numWaves)}
    (hwait : checkWaitcnt c = true)
    (hdisj : DisjointLaneFootprints numWaves vram c waveInit laneWriteFootprint sharedReadOnly)
    (hrun : runMultiWaveSchedule (MultiWaveState.init numWaves vram c waveInit) sched = some res) :
    ∃ ms',
      res = .ok ms' ∧
      ms'.raceFault = false ∧
      ((∀ w : Fin numWaves, (ms'.waves w).ks = []) →
        commitMultiWave ms' = some (syncCommittedVram numWaves vram c waveInit)) := by
  cases res with
  | error err =>
    rcases err with ⟨w, haz⟩
    exact False.elim (multiWave_no_async_hazard vram c waveInit sched hwait hrun w haz rfl)
  | ok ms' =>
    -- Prove `raceFault = false` and per-wave `StackSafe` + `AsyncSyncInv` inductively along `sched`!
    have hnoRace : ms'.raceFault = false := by
      suffices ∀ (ms : MultiWaveState numWaves),
          ms.initVram = vram →
          ms.raceFault = false →
          (∀ w : Fin numWaves, ∃ p s,
            StackSafe p (ms.waves w).ks ∧
            AsyncSyncInv p (ms.waves w).state s ∧
            syncEvalStack vram (ms.waves w).ks s =
              syncRunCode vram c (SyncWaveState.init (waveInit w))) →
          runMultiWaveSchedule ms sched = some (.ok ms') →
          ms'.raceFault = false by
        refine this (MultiWaveState.init numWaves vram c waveInit) rfl rfl (fun w => ?_) hrun
        exact ⟨{}, SyncWaveState.init (waveInit w), stackSafe_of_checkWaitcnt hwait,
               AsyncSyncInv.init (waveInit w), rfl⟩
      clear hrun
      induction sched with
      | nil =>
        intro ms _ hrf _ hr
        simp only [runMultiWaveSchedule, Option.some.injEq, Except.ok.injEq] at hr
        subst hr; exact hrf
      | cons ev rest ih =>
        rcases ev with ⟨u, act⟩
        intro ms hvram hrf hinv hr
        unfold runMultiWaveSchedule stepMultiWave at hr
        obtain ⟨pu, su, hsafeU, hinvU, hevalU⟩ := hinv u
        rw [hvram] at hr
        cases hstep : asyncStepWave vram (ms.waves u).ks (ms.waves u).state act with
        | none => simp [hstep, bind, Option.bind] at hr
        | some stepRes =>
          rcases asyncStepWave_sim vram hsafeU hinvU hstep with ⟨pu', ks', a', su', hok, hsafeU', hinvU', hevalU'⟩
          subst hok
          simp only [hstep, bind, Option.bind, hrf, Bool.false_or] at hr
          have hconfFalse : ((List.finRange numWaves).any (fun w' =>
              (w' != u) && logsConflict a'.log (ms.waves w').state.log)) = false := by
            apply Bool.eq_false_iff.mpr
            intro hany
            obtain ⟨w', _, hboth⟩ := List.any_eq_true.mp hany
            simp only [Bool.and_eq_true, bne_iff_ne] at hboth
            obtain ⟨hwne, hconf⟩ := hboth
            obtain ⟨pw', sw', _, hinvW', hevalW'⟩ := hinv w'
            have hlogU : a'.log = su'.log := by rw [← hinvU'.flush_eq]; rfl
            have hlogW : (ms.waves w').state.log = sw'.log := by rw [← hinvW'.flush_eq]; rfl
            have subU := syncEvalStack_log_sub vram ks' su'
            have subW := syncEvalStack_log_sub vram (ms.waves w').ks sw'
            rw [hevalU'.trans hevalU] at subU
            rw [hevalW'] at subW
            have fpU := hdisj.wave_footprint_ok u
            have fpW := hdisj.wave_footprint_ok w'
            unfold logsConflict at hconf
            rcases Bool.or_eq_true_iff.mp hconf with hw1 | hr1
            · obtain ⟨addr, hawU, hhitW⟩ := List.any_eq_true.mp hw1
              rw [hlogU] at hawU
              obtain ⟨iU, hfpU⟩ := fpU.2.1 addr (subU.2 addr hawU)
              rcases Bool.or_eq_true_iff.mp hhitW with hww | hwr
              · have hawW : addr ∈ sw'.log.writes := hlogW ▸ List.contains_iff_mem.mp hww
                obtain ⟨iW, hfpW⟩ := fpW.2.1 addr (subW.2 addr hawW)
                exact hdisj.lanes_disjoint u iU w' iW addr (fun h => hwne (Prod.mk.inj h).1.symm) hfpU hfpW
              · have harW : addr ∈ sw'.log.reads := hlogW ▸ List.contains_iff_mem.mp hwr
                rcases fpW.2.2 addr (subW.1 addr harW) with ⟨iW, hfpW⟩ | hro
                · exact hdisj.lanes_disjoint u iU w' iW addr (fun h => hwne (Prod.mk.inj h).1.symm) hfpU hfpW
                · exact hdisj.ro_disjoint u iU addr hfpU hro
            · obtain ⟨addr, harU, hww⟩ := List.any_eq_true.mp hr1
              rw [hlogU] at harU
              have hawW : addr ∈ sw'.log.writes := hlogW ▸ List.contains_iff_mem.mp hww
              obtain ⟨iW, hfpW⟩ := fpW.2.1 addr (subW.2 addr hawW)
              rcases fpU.2.2 addr (subU.1 addr harU) with ⟨iU, hfpU⟩ | hro
              · exact hdisj.lanes_disjoint u iU w' iW addr (fun h => hwne (Prod.mk.inj h).1.symm) hfpU hfpW
              · exact hdisj.ro_disjoint w' iW addr hfpW hro
          let ms1 : MultiWaveState numWaves := {
            initVram := vram
            waves := fun u_1 => if u_1 == u then { ks := ks', state := a' } else ms.waves u_1
            raceFault := (List.finRange numWaves).any (fun w' => (w' != u) && logsConflict a'.log (ms.waves w').state.log)
          }
          refine ih ms1 rfl hconfFalse (fun w => ?_) hr
          dsimp only [ms1]
          by_cases hwu : w == u
          · have heq := beq_iff_eq.mp hwu; subst heq
            simp only [beq_self_eq_true, ↓reduceIte]
            exact ⟨pu', su', hsafeU', hinvU', hevalU'.trans hevalU⟩
          · simp only [hwu, Bool.false_eq_true, ↓reduceIte]
            exact hinv w
    refine ⟨ms', rfl, hnoRace, ?_⟩
    intro hallDone
    obtain ⟨hvramEq, hiso⟩ := multiWave_wave_isolation _ ms' sched hrun
    have hwaveEq : ∀ w : Fin numWaves,
        let syncOut := syncRunCode vram c (SyncWaveState.init (waveInit w))
        (ms'.waves w).state.regs = syncOut.regs ∧
        (ms'.waves w).state.gl0Dirty = syncOut.gl0Dirty ∧
        (ms'.waves w).state.regs.err = none := by
      intro w
      have hsub := hiso w
      rw [hallDone w] at hsub
      have ⟨_, hfin⟩ := asyncWave_eq_syncWave_of_waitcnt vram c (waveInit w) (waveSubtrace w sched) hwait hsub
      obtain ⟨_, hregs, hdirty, _⟩ := hfin (ms'.waves w).state rfl
      exact ⟨hregs, hdirty, (congrArg ArchRegs.err hregs).trans (hdisj.wave_footprint_ok w).1⟩
    unfold commitMultiWave
    have hallOk : ms'.allHaltedOk = true := by
      unfold MultiWaveState.allHaltedOk
      apply List.all_eq_true.mpr
      intro w _
      simp [hallDone w, (hwaveEq w).2.2]
    simp only [hnoRace, hallOk, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    funext addr
    unfold syncCommittedVram
    rw [hvramEq]
    have hfindEq :
        (List.finRange numWaves).findSome? (fun w => lookupDirty (ms'.waves w).state.gl0Dirty addr) =
        (List.finRange numWaves).findSome? (fun w =>
          lookupDirty (syncRunCode vram c (SyncWaveState.init (waveInit w))).gl0Dirty addr) := by
      congr 1
      funext w
      rw [(hwaveEq w).2.1]
    rw [hfindEq]
    rfl

/-- Two waves concurrently writing to the same VRAM dword address trigger `raceFault = true`
    and refuse `commitMultiWave = none` (confirming dynamic data-race detection is active). -/
def collidingStoreCode : Code :=
  .next (.buffer true 1 2 0 0 4 0) (.next .waitStore .stop)

theorem concurrentDispatch_races_on_overlap (vram : Vram) :
    let desc := encodeVSharpRaw 0x10000 64
    let mkRegs (_ : Fin 2) : ArchRegs := {
      sgpr := fun n => if h : n < 4 then desc ⟨n, h⟩ else 0
      vgpr := fun _ _ => 0
      mask := fun n _ => n == 126
      scc  := false
      err  := none
    }
    let init := MultiWaveState.init 2 vram collidingStoreCode mkRegs
    let sched : List (ConcurrentEvent 2) :=
      [(⟨0, by omega⟩, .step []), (⟨1, by omega⟩, .step [])]
    ∃ ms',
      runMultiWaveSchedule init sched = some (.ok ms') ∧
      ms'.raceFault = true ∧
      commitMultiWave ms' = none := by
  let desc := encodeVSharpRaw 0x10000 64
  let mkRegs (_ : Fin 2) : ArchRegs := {
    sgpr := fun n => if h : n < 4 then desc ⟨n, h⟩ else 0
    vgpr := fun _ _ => 0
    mask := fun n _ => n == 126
    scc  := false
    err  := none
  }
  let init := MultiWaveState.init 2 vram collidingStoreCode mkRegs
  let sched : List (ConcurrentEvent 2) :=
    [(⟨0, by omega⟩, .step []), (⟨1, by omega⟩, .step [])]
  let wrs : List (UInt64 × UInt32) := List.replicate 64 ((0x10000 : UInt64) >>> 2, (0 : UInt32))
  let aAfter : AsyncWaveState := {
    regs := mkRegs ⟨0, by omega⟩
    log := { writes := wrs.map Prod.fst }
    vsQueue := [⟨wrs⟩]
  }
  have hstore : evalInstCore vram [] (mkRegs ⟨0, by omega⟩) (.buffer true 1 2 0 0 4 0) = .vmemStore wrs := by
    let desc0 : VSharpRawDesc := { baseAddr := 0x10000, stride := 0, numRecords := 64, oobSelect := OOB_SELECT_RAW }
    have hdesc : decodeVSharp ((mkRegs ⟨0, by omega⟩).sgpr 0) ((mkRegs ⟨0, by omega⟩).sgpr 1)
        ((mkRegs ⟨0, by omega⟩).sgpr 2) ((mkRegs ⟨0, by omega⟩).sgpr 3) = desc0 := by
      dsimp only [mkRegs, desc, desc0]; decide
    have hsoff0 : readSrc32 (mkRegs ⟨0, by omega⟩) 4 ⟨0, by decide⟩ = 0 := rfl
    have hres0 : desc0.resolveRawDword 0 = .ok (some ((0x10000 : UInt64) >>> 2)) := by
      unfold VSharpRawDesc.resolveRawDword
      have hc1 : (!desc0.isValidRaw || ((0 : UInt64).toNat % 4 != 0)) = false := by dsimp [desc0]; decide
      have hc2 : (0 : UInt64).toNat + 4 ≤ desc0.numRecords.toNat := by dsimp [desc0]; decide
      simp [hc1, hc2, desc0]; decide
    have hlanes : ∀ (ls : List Lane),
        evalBufferStoreLanes desc0 ((mkRegs ⟨0, by omega⟩).mask 126)
          ((mkRegs ⟨0, by omega⟩).vgpr 0) ((mkRegs ⟨0, by omega⟩).vgpr 2) 0 0 ls =
          .ok (List.replicate ls.length ((0x10000 : UInt64) >>> 2, (0 : UInt32))) := by
      intro ls
      induction ls with
      | nil => rfl
      | cons l rest ih =>
        unfold evalBufferStoreLanes
        rw [ih]
        have hex : ((mkRegs ⟨0, by omega⟩).mask 126 l) = true := rfl
        have hv0 : ((mkRegs ⟨0, by omega⟩).vgpr 0 l) = 0 := rfl
        have hv2 : ((mkRegs ⟨0, by omega⟩).vgpr 2 l) = 0 := rfl
        simp only [bind, Except.bind, hex, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv0, hv2]
        change (match desc0.resolveRawDword 0 with
          | Except.error msg => Except.error msg
          | Except.ok none => Except.ok (List.replicate rest.length ((0x10000 : UInt64) >>> 2, (0 : UInt32)))
          | Except.ok (some dwAddr) => Except.ok ((dwAddr, 0) :: List.replicate rest.length ((0x10000 : UInt64) >>> 2, (0 : UInt32)))) = _
        rw [hres0]; rfl
    have hev : evalBufferStore (mkRegs ⟨0, by omega⟩) desc0 1 2 0 0 0 = .ok wrs := by
      unfold evalBufferStore evalBufferStore.loop
      rw [hlanes (List.finRange 64)]
      have hlen : (List.finRange 64).length = 64 := List.length_finRange
      rw [hlen]
      simp only [bind, Except.bind, evalBufferStore.loop, List.append_nil, wrs]
    dsimp only [evalInstCore]
    have hcond : (decide (0 < 1) && decide (0 ≤ 100) && 0 % 4 == 0 && validScalarOp 4 &&
        decide (2 + 1 ≤ 256) && decide (0 < 256)) = true := by decide
    rw [hcond, hdesc, hsoff0, hev]
    simp only [↓reduceIte]
  have hstep0 : asyncStepWave vram [collidingStoreCode] (AsyncWaveState.init (mkRegs ⟨0, by omega⟩)) (.step []) =
      some (.ok ([.next .waitStore .stop], aAfter)) := by
    dsimp only [collidingStoreCode, asyncStepWave, asyncIssueInst, AsyncWaveState.init,
      AsyncWaveState.vmPendingRegs, AsyncWaveState.lgkmPendingRegs, isVmemOrGlobal, aAfter]
    rw [hstore]; rfl
  let ms1 : MultiWaveState 2 := {
    initVram := vram
    waves := fun u =>
      if u == ⟨0, by omega⟩ then { ks := [.next .waitStore .stop], state := aAfter }
      else init.waves u
    raceFault := init.raceFault ||
      (List.finRange 2).any (fun w' => (w' != ⟨0, by omega⟩) && logsConflict aAfter.log (init.waves w').state.log)
  }
  have hmw1 : stepMultiWave init (⟨0, by omega⟩, .step []) = some (.ok ms1) := by
    dsimp only [stepMultiWave, init, MultiWaveState.init]
    rw [hstep0]
    rfl
  let ms2 : MultiWaveState 2 := {
    initVram := vram
    waves := fun u =>
      if u == ⟨1, by omega⟩ then { ks := [.next .waitStore .stop], state := aAfter }
      else ms1.waves u
    raceFault := ms1.raceFault ||
      (List.finRange 2).any (fun w' => (w' != ⟨1, by omega⟩) && logsConflict aAfter.log (ms1.waves w').state.log)
  }
  have hmw2 : stepMultiWave ms1 (⟨1, by omega⟩, .step []) = some (.ok ms2) := by
    dsimp only [stepMultiWave]
    have hw1 : ((⟨1, by omega⟩ : Fin 2) == ⟨0, by omega⟩) = false := by decide
    have hks1 : (ms1.waves ⟨1, by omega⟩).ks = [collidingStoreCode] := by simp [ms1, hw1, init, MultiWaveState.init]
    have hst1 : (ms1.waves ⟨1, by omega⟩).state = AsyncWaveState.init (mkRegs ⟨0, by omega⟩) := by
      simp [ms1, hw1, init, MultiWaveState.init, mkRegs]
    have hiv1 : ms1.initVram = vram := rfl
    rw [hks1, hst1, hiv1, hstep0]
    rfl
  have hrf2 : ms2.raceFault = true := by
    have hconf : ((List.finRange 2).any (fun w' =>
        (w' != (⟨1, by omega⟩ : Fin 2)) && logsConflict aAfter.log (ms1.waves w').state.log)) = true := by
      dsimp only [ms1, init, MultiWaveState.init, AsyncWaveState.init, aAfter]
      decide
    dsimp only [ms2]
    rw [hconf, Bool.or_true]
  refine ⟨ms2, ?_, hrf2, by simp [commitMultiWave, hrf2]⟩
  change runMultiWaveSchedule init sched = some (.ok ms2)
  dsimp only [sched]
  unfold runMultiWaveSchedule
  rw [hmw1]
  dsimp only [bind, Option.bind]
  unfold runMultiWaveSchedule
  rw [hmw2]
  rfl

#trjitt_verify_axioms decodeVSharp_encodeVSharpRaw
#trjitt_verify_axioms vsharp_oob_buffer_load_zero
#trjitt_verify_axioms vsharp_oob_buffer_store_dropped
#trjitt_verify_axioms smem_lgkmcnt_nonzero_faults
#trjitt_verify_axioms asyncWave_eq_syncWave_of_waitcnt
#trjitt_verify_axioms exists_legal_async_trace
#trjitt_verify_axioms concurrentDispatch_confluent_of_disjoint_lanes
#trjitt_verify_axioms concurrentDispatch_races_on_overlap

end Trjitt.Gpu.Rdna2
