import Trjitt.Backend.X64LazyExports
import Trjitt.ExportsProved
import Trjitt.Backend.X64LazyRegionSim
import Trjitt.Backend.X64LazyRuntimePlacement

/-!
# Whole runs of the hosted lazy x86-64 machine

The machine has three sources of steps. Zellic executes the instructions, the usual
`HostCallContract` serves syscalls and memory faults, and the resolver can fill a reserved
piece of the code arena and return. A guest step is never a machine step.

The composition results below are **conditional**. `BlockSimulation` is a proof obligation
about the linked machine code at each related block entry, including its exceptional exits.
`LazyText.blocks` supplies the decode and block-formation part of that obligation.
The scanner and the resolver proofs alone do not supply the instruction simulation.
-/

set_option autoImplicit false

namespace Trjitt.Backend.X64Lazy
namespace WholeRun

open ZellicX86 Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.ExportsProved
open Trjitt.Tactics.FrameSpec
open X64Adequacy X64OpSimCall X64HostOracle

/-- The callback's owner, entry address and two-level dispatch table.
    The host reserves a zero-filled second-level page for each group it needs. -/
structure Placement where
  site : X64AdequacyBundle.Site
  owner : UInt64
  callback : UInt64
  table : UInt64
  page : Nat → Addr

/-- The executable image and the helper offsets passed to `trjitt_lazy_function`.
    Compact places its index at helper 17. -/
structure Image where
  bytes : ByteArray
  helpers : Array UInt32
  indexed : Bool

def lazyImage (p : Placement) (ir : PackedIrProg) : Image :=
  let r := runtime ir p.owner p.callback p.table
  ⟨r.1, r.2, false⟩

def compactImage (p : Placement) (ir : PackedIrProg) (workers : UInt32) : Image :=
  let r := compactRuntimeWorkers workers ir p.owner p.callback p.table
  ⟨r.1, r.2, true⟩

/-- Decode the delta stream up to the requested rank within one group. -/
def skipDeltas (b : ByteArray) : Nat → Nat → UInt32 → UInt32
  | 0, _, off => off
  | n + 1, i, off =>
    if b.get! i == 255 then skipDeltas b n (i + 5) (readU32LE b (i + 1))
    else skipDeltas b n (i + 1) (off + (b.get! i).toUInt32)

/-- The compact lookup in `lazy_resolve`. A non-leader can still need compilation. -/
def indexOffset (img : Image) (pc : Nat) : Option UInt32 := do
  guard img.indexed
  let start := img.helpers[17]!.toNat
  let group := start + 12 * (pc / 64)
  let mask := readU64LE img.bytes group
  guard (mask.toNat.testBit (pc % 64))
  let rank := ((List.range (pc % 64)).filter fun i => mask.toNat.testBit i).length
  let i := start + (readU32LE img.bytes (group + 8)).toNat
  return skipDeltas img.bytes rank (i + 4) (readU32LE img.bytes i)

/-- The host's private bitmap, separate slow slots and immutable fragment extents.
    The fast slots themselves live in Zellic memory. -/
structure Cache where
  published : BitSet
  slow : Nat → Addr
  used : List (Nat × Nat)

def emptyCache (ir : PackedIrProg) (img : Image) : Cache :=
  let bits := BitSet.empty ir.numSlots
  let bits : BitSet := if img.indexed then
    ⟨bits.numBits, ⟨(Array.range bits.bytes.size).map fun i =>
        img.bytes.get! (img.helpers[17]!.toNat + 12 * (i / 8) + i % 8)⟩⟩
    else bits
  ⟨bits, fun _ => 0, []⟩

abbrev Native := X64Arch.HostedState × Cache

def firstSlot (p : Placement) (pc : Nat) : Addr := Addr.add p.table.toBitVec (8 * (pc / 256))

def lookup (p : Placement) (m : ZellicX86.Memory) (pc : Nat) : Addr :=
  let page := load64 m (firstSlot p pc)
  if page == 0 then 0 else load64 m (Addr.add page (8 * (pc % 256)))

def storePtr (m : ZellicX86.Memory) (a v : Addr) : ZellicX86.Memory := writeBytes m a (ZellicX86.toBytesLE v 8)

def ensurePage (p : Placement) (m : ZellicX86.Memory) (pc : Nat) : ZellicX86.Memory :=
  let slot := firstSlot p pc
  if load64 m slot == 0 then storePtr m slot (p.page (pc / 256)) else m

def publish (p : Placement) (m : ZellicX86.Memory) (pc : Nat) (entry : Addr) : ZellicX86.Memory :=
  let m := ensurePage p m pc
  storePtr m (Addr.add (load64 m (firstSlot p pc)) (8 * (pc % 256))) entry

/-- Shorten a rel32 edge only if the already published target is in range.
    The local dispatch veneer remains in place otherwise. -/
def bindLinks (p : Placement) (m : ZellicX86.Memory) (slots : Nat) (dst : UInt64) (f : Fragment) : ByteArray :=
  (List.range (f.links.size / 8)).foldl (fun b i =>
    let pc := (readU32LE f.links (8 * i)).toNat
    let pos := (readU32LE f.links (8 * i + 4)).toNat
    if pc < slots ∧ pos + 4 ≤ b.size then
      let target := lookup p m pc
      let d := (target.toNat : Int) - (dst.toNat + pos + 4 : Nat)
      if target ≠ 0 ∧ -(2^31) ≤ d ∧ d < 2^31 then
        Trjitt.FastByteSlab.baWriteU32LE b pos (Int32.ofInt d).toUInt32
      else b
    else b) f.code

/-- All complete (pc, offset) records in the emitter's entry table. -/
def publishEntries (p : Placement) (slots : Nat) (dst : UInt64) (f : Fragment)
    (m : ZellicX86.Memory) (done : BitSet) : ZellicX86.Memory × BitSet :=
  (List.range (f.entries.size / 8)).foldl (fun r i =>
    let pc := (readU32LE f.entries (8 * i)).toNat
    let off := (readU32LE f.entries (8 * i + 4)).toNat
    if pc < slots ∧ off < f.code.size then
      (publish p r.1 pc (Addr.add dst.toBitVec off), r.2.set pc)
    else r) (m, done)

/-- A fresh, nonempty reservation in the low canonical part of the executable arena.
    The runtime (including any index) and all earlier fragments are excluded. -/
def fresh (a : X64Abi) (img : Image) (c : Cache) (dst : UInt64) (size : Nat) : Bool :=
  decide (0 < dst.toNat ∧ 0 < size ∧ a.codeBase.toNat + img.bytes.size ≤ dst.toNat ∧
    dst.toNat + size ≤ a.codeBase.toNat + a.codeLen ∧ dst.toNat + size ≤ 2^47) &&
    c.used.all fun r => decide (dst.toNat + size ≤ r.1 ∨ r.1 + r.2 ≤ dst.toNat)

theorem fresh_disjoint {a : X64Abi} {img : Image} {c : Cache} {dst : UInt64} {size : Nat}
    (h : fresh a img c dst size = true) :
    a.codeBase.toNat + img.bytes.size ≤ dst.toNat ∧ dst.toNat + size ≤ 2^47 ∧
    ∀ r ∈ c.used, dst.toNat + size ≤ r.1 ∨ r.1 + r.2 ≤ dst.toNat := by
  simp only [fresh, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.2.2.1, h.1.2.2.2.2, h.2⟩

/-- A resolver return value and the effects of publication under the resolver lock. -/
structure Answer where
  entry : Addr
  mem : ZellicX86.Memory
  cache : Cache

/-- Successful allocation. The host writes through its private alias of a reserved RX range.
    Check that the *resulting* bytes are executable, including after the table writes. -/
def install (p : Placement) (ir : PackedIrProg) (img : Image) (m : ZellicX86.Memory) (c : Cache)
    (pc : UInt32) (slow : Bool) (dst : UInt64) : Option Answer := do
  let f := compileFunction ir pc (if slow then 1 else 0)
    (UInt64.ofBitVec p.site.abi.codeBase) dst img.helpers c.published.bytes
  let bytes := bindLinks p m ir.numSlots dst f
  guard (fresh p.site.abi img c dst bytes.size)
  let loaded := writeBytes m dst.toBitVec (bytes.data.toList.map UInt8.toBitVec)
  let c := { c with used := (dst.toNat, bytes.size) :: c.used }
  let (m', c') := if slow then
      (loaded, { c with slow := fun i => if i = pc.toNat then dst.toBitVec else c.slow i })
    else
      let (mem, bits) := publishEntries p ir.numSlots dst f loaded c.published
      (mem, { c with published := bits })
  guard ((List.range bytes.size).all fun i =>
    let a := Addr.add dst.toBitVec i
    (m'.check p.site.arch.profile.feat 0 .fetch a).isNone && m'.readByte a == (bytes.get! i).toBitVec)
  return ⟨dst.toBitVec, m', c'⟩

/-- The host may find an existing entry on recheck, consult the compact index, or
    compile with the current publication bitmap. Slow slots never replace fast ones. -/
def resolve (p : Placement) (ir : PackedIrProg) (img : Image) (m : ZellicX86.Memory) (c : Cache)
    (pc : UInt32) (slow : Bool) (dst : UInt64) : Option Answer := do
  guard (pc.toNat < ir.numSlots)
  let m := ensurePage p m pc.toNat
  let e := if slow then c.slow pc.toNat else lookup p m pc.toNat
  if e != 0 then return ⟨e, m, c⟩
  if !slow then
    if let some off := indexOffset img pc.toNat then
      guard (off < img.helpers[17]!)
      let entry := Addr.add p.site.abi.codeBase off.toNat
      return ⟨entry, publish p m pc.toNat entry, c⟩
  install p ir img m c pc slow dst

/-- Model the resolver's RET. The stub itself executes the eight saves and restores.
    The answer cannot supply a new CPU, a guest result or a return address. -/
def resume (s : State) (r : Answer) : State :=
  (s.withMem r.mem).modCpu fun cpu =>
    { cpu with rip := load64 s.proc.mm.mem cpu.gpr.rsp, gpr := { cpu.gpr with rax := r.entry, rsp := cpu.gpr.rsp + 8 } }

/-- The SysV arguments are those passed to the actual C resolver. -/
def callback (p : Placement) (ir : PackedIrProg) (img : Image) (dst : UInt64)
    (z : Native) : Option Native := do
  let s := z.1.1.1
  guard (s.cpu.rip == p.callback.toBitVec && s.cpu.gpr.rdi == p.owner.toBitVec)
  guard (s.cpu.gpr.rdx == 0 || s.cpu.gpr.rdx == 1)
  let r ← resolve p ir img s.proc.mm.mem z.2 s.cpu.gpr.rsi.toNat.toUInt32 (s.cpu.gpr.rdx == 1) dst
  guard (r.entry != 0 && Addr.canonical p.site.arch.profile.feat.la57 r.entry)
  return (((resume s r, z.1.1.2), z.1.2), r.cache)

abbrev Host (p : Placement) (T : Text) (sys : SyscallHandler) :=
  HostCallContract T.ver p.site.arch.profile (oracleEnv p.site.abi) sys

def machine (p : Placement) (ir : PackedIrProg) (img : Image)
    {T : Text} {sys : SyscallHandler} (H : Host p T sys) : HostMachine Native where
  step s t := ((p.site.arch.oracleMachine H).step s.1 t.1 ∧ t.2 = s.2) ∨
    ∃ dst, callback p ir img dst s = some t

variable {p : Placement} {ir : PackedIrProg} {img : Image} {T : Text} {sys : SyscallHandler}
  {H : Host p T sys}

theorem lift_hosted {n : Nat} {s t : X64Arch.HostedState} (c : Cache)
    (h : StepN (p.site.arch.oracleMachine H) n s t) :
    StepN (machine p ir img H) n (s, c) (t, c) := by
  induction h with
  | zero => exact .zero _
  | @succ _ _ u _ h _ ih => exact .succ (ms₁ := (u, c)) (.inl ⟨h, rfl⟩) ih

theorem lift_isa {n : Nat} {s t : X64Arch.MachineState} (g : HostSide) (c : Cache)
    (h : StepN p.site.arch.machine n s t) :
    StepN (machine p ir img H) n ((s, g), c) ((t, g), c) :=
  lift_hosted c (p.site.arch.stepN_oracle_of_machine H g h)

theorem lift_callback {dst : UInt64} {s t : Native} (h : callback p ir img dst s = some t) :
    StepN (machine p ir img H) 1 s t :=
  .succ (.inr ⟨dst, h⟩) (.zero _)

/-- The lazy scanner has a fallback to the reference verifier. Every Text can
    therefore supply the preparation premise to the composition results. -/
theorem can_prepare (text : Text) : ∃ prog, LazyText text prog := by
  suffices h : ∃ prog, verify text.ver text.cfg text.text text.entry = .ok prog by
    obtain ⟨prog, eq⟩ := h
    exact ⟨prog, lazyText_of_verify text eq⟩
  unfold verify
  cases scan? text.ver text.text text.entry <;>
    simp only [text.ok, bind, Except.bind, pure, Except.pure, Std.Legacy.Range.forIn_eq_forIn_range', list_forIn_leaders] <;> exact ⟨_, rfl⟩

#trjitt_verify_axioms can_prepare

section Dispatch
open Trjitt.Emit.MemAndCallSim Trjitt.Emit.X64Encoder X64IsaLemmas
open Trjitt.Tactics.ZellicX86Sim

/-- The very table read by the C model is the one the two loads of the resolver see. -/
theorem lookup_hit {s : State} {l1 l2 : HostSpan} {pc : UInt32} {ptr e : Addr}
    (h : LazyTableAt p.site.arch.profile.feat s p.table l1 l2 pc ptr e) (nz : ptr ≠ 0) :
    lookup p s.proc.mm.mem pc.toNat = e := by
  have h1 : load64 s.proc.mm.mem (firstSlot p pc.toNat) = ptr := by
    unfold firstSlot; rw [← h.l1base]; exact h.l1val
  unfold lookup
  rw [h1, ite_eq_right (by simpa using nz), ← h.l2base nz]
  exact h.l2val nz

/-- A warm dispatch in the production lazy runtime takes twelve ISA steps,
    including the indirect jump. The cache and host side do not change. -/
theorem warm_dispatch {s : State} {l1 l2 : HostSpan} {pc : UInt32} {ptr e : Addr}
    {vm : VmState} (g : HostSide) (cache : Cache) (cursor : Nat)
    (ok : ImgOk ir p.owner p.callback p.table p.site.abi.codeBase)
    (loaded : CodeBuf.LoadedX64 p.site.arch.profile.feat s p.site.abi.codeBase (lazyImage p ir).bytes)
    (rel : X64SimRel vm s) (ac : s.cpu.rflags.ac = false)
    (rip : s.cpu.rip = p.site.abi.codeBase.add (stageOff ir p.owner p.callback p.table 0))
    (arg : s.cpu.gpr.get rdx = pc.toBitVec.setWidth 64)
    (slots : LazyTableAt p.site.arch.profile.feat s p.table l1 l2 pc ptr e)
    (page : ptr ≠ 0) (hit : e ≠ 0) (can : Addr.canonical p.site.arch.profile.feat.la57 e = true) :
    ∃ t : X64Arch.MachineState,
      StepN (machine p ir (lazyImage p ir) H) 12 (((s, cursor), g), cache) ((t, g), cache) ∧
      t.1.cpu.rip = lookup p s.proc.mm.mem pc.toNat ∧ t.1.proc = s.proc ∧ X64SimRel vm t.1 ∧
      ∀ r, DispatchKept r → t.1.cpu.gpr.get r = s.cpu.gpr.get r := by
  obtain ⟨b, bm, _, miss, _, fast, _⟩ := runtime_dispatch_loaded ok p.site.arch.profile.feat
  obtain ⟨t, steps, st⟩ := p.site.arch.of_execSteps
    (resolver_fast_hit _ _ _ _ b p.table miss _ _ _ _ _ _ pc ptr e loaded fast rel.1 ac rip arg
      slots page hit can) cursor
  refine ⟨t, lift_isa g cache steps, st.rip.trans (lookup_hit slots page).symm,
    st.proc, regStep_simRel_of_rax_rcx st rel, fun r hr => ?_⟩
  rw [st.gpr, gprs_get_set_ne _ (Ne.symm (dispatchKept_ne_rax hr)),
    gprs_get_set_ne _ (Ne.symm (dispatchKept_ne_rcx hr))]

/-- A successful callback at the specified SysV address has only one possible
    result for a given allocation. Both the return address and the caller's
    saved registers come from the native stack. -/
theorem callback_of_resolve {sc : State} {pc : UInt32} {slow : Bool} {cache : Cache}
    {dst : UInt64} {ans : Answer} (cursor : Nat) (g : HostSide)
    (rip : sc.cpu.rip = p.callback.toBitVec) (owner : sc.cpu.gpr.rdi = p.owner.toBitVec)
    (pcArg : sc.cpu.gpr.rsi = pc.toBitVec.setWidth 64)
    (mode : sc.cpu.gpr.rdx = if slow then 1 else 0)
    (alloc : resolve p ir img sc.proc.mm.mem cache pc slow dst = some ans)
    (nz : ans.entry ≠ 0) (can : Addr.canonical p.site.arch.profile.feat.la57 ans.entry = true) :
    callback p ir img dst (((sc, cursor), g), cache) =
      some (((resume sc ans, cursor), g), ans.cache) := by
  change ans.entry ≠ 0#64 at nz
  cases slow <;> simp [callback, rip, owner, pcArg, mode, alloc, nz, can, guard]

/-- What the allocator has to preserve at a miss. The returned bytes and address
    are determined by `resolve`. -/
def Supplies (p : Placement) (ir : PackedIrProg) (img : Image) (cache : Cache)
    (code sp : HostSpan) (off spOff : Nat) (s : State) (pc : UInt32) (slow : Bool) : Prop :=
  ∀ sc, ResolverEntry p.site.arch.profile code sp img.bytes spOff (off + 41) p.callback s sc →
    ∃ dst ans, resolve p ir img sc.proc.mm.mem cache pc slow dst = some ans ∧
      ans.entry ≠ 0 ∧ Addr.canonical p.site.arch.profile.feat.la57 ans.entry = true ∧
      LazyResolveReturn p.site.arch.profile.feat s (resume sc ans) code sp img.bytes spOff (off + 41) ans.entry

/-- From the miss label, execute thirteen instructions, one resolver
    transition and eleven instructions restoring the registers and jumping to RAX.
    This applies also to requests for precise single-step fragments. -/
theorem cold_dispatch {code sp : HostSpan} {b : CodeBuf} {slow : Bool} {failed : UInt32}
    {off jccLen failedOff spOff : Nat} {pc : UInt32} {s : State} {vm : VmState} {cache : Cache}
    (g : HostSide) (cursor : Nat)
    (ctx : StackCtx p.site.arch.profile.feat s code sp img.bytes spOff) (room : 72 ≤ spOff)
    (stub : ResolverMissLoaded img.bytes code.base p.site.arch.profile.feat b p.owner
      p.callback slow failed off jccLen failedOff)
    (rip : s.cpu.rip = code.base.add off) (cb : Addr.canonical p.site.arch.profile.feat.la57 p.callback.toBitVec = true)
    (arg : s.cpu.gpr.get rdx = pc.toBitVec.setWidth 64) (rel : X64SimRel vm s)
    (supplies : Supplies p ir img cache code sp off spOff s pc slow) :
    ∃ (sc : State) (dst : UInt64) (ans : Answer) (t : X64Arch.MachineState),
      resolve p ir img sc.proc.mm.mem cache pc slow dst = some ans ∧
      StepN (machine p ir img H) 25 (((s, cursor), g), cache) ((t, g), ans.cache) ∧
      t.1.cpu.rip = ans.entry ∧ t.1.proc.mm.mem = ans.mem ∧ X64SimRel vm t.1 ∧
      ∀ r, r ≠ rax → t.1.cpu.gpr.get r = s.cpu.gpr.get r := by
  obtain ⟨⟨sc, j⟩, a, hr, hg, hc, _, ret, saved⟩ := p.site.arch.of_execSteps
    (resolver_miss_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctx room stub rip cb) cursor
  dsimp only at hr hg hc ret saved
  have entry : ResolverEntry p.site.arch.profile code sp img.bytes spOff (off + 41) p.callback s sc := by
    refine ⟨hr, hc, ret, saved, fun r h => ?_⟩
    rw [hg]
    rcases h with h | h | h | h | h | h <;> subst h <;> rfl
  obtain ⟨dst, ans, ha, hn, hcan, hret⟩ := supplies sc entry
  have call := callback_of_resolve j g hr (by rw [hg]; rfl) (by
    have he : (pc.toBitVec.setWidth 64).setWidth 32 = pc.toBitVec := by
      rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
    rw [hg, arg, he]; rfl)
    (by rw [hg]; cases slow <;> rfl) ha hn hcan
  obtain ⟨t, c, regs, st, _, restored⟩ := p.site.arch.of_execSteps
    (resolver_return_enter p.site.arch.profile s (resume sc ans) code sp img.bytes b p.owner
      p.callback slow failed off jccLen failedOff spOff ans.entry (by omega) ctx.spHi ctx.rspAt stub
      hret hn hcan) j
  have first : StepN (machine p ir img H) 13 (((s, cursor), g), cache) (((sc, j), g), cache) :=
    lift_isa g cache a
  refine ⟨sc, dst, ans, t, ha, (first.trans (lift_callback call)).trans (lift_isa g ans.cache c),
    st.rip, by rw [st.proc]; rfl, ⟨st.tf, rel.2.1, fun i => ?_⟩, fun r h => ?_⟩
  · rw [st.gpr, restored _ (hostReg_ne_rax i)]
    exact rel.2.2 i
  · rw [st.gpr]; exact restored r h

#trjitt_verify_axioms warm_dispatch
#trjitt_verify_axioms cold_dispatch

end Dispatch

/-- One source segment, stopping early on any halt. A target outside the text
    still takes a source step (overrun or exhausted meter). -/
def segment (prog : VerifiedProgram) (sys : SyscallHandler) : Nat → VmState → StepOutcome
  | 0, v => .cont v
  | n + 1, v =>
    match stepInsn prog sys v with
    | .cont w => segment prog sys n w
    | .halt c w => .halt c w

def cost (ir : PackedIrProg) (pc : Nat) : Nat := max 1 (nextBlock ir pc).insnCount

/-- Artificial fuel exhaustion has the same code as a guest meter halt. When
    the meter has actually expired, even at zero fuel, the next step agrees. -/
theorem split_segment {prog : VerifiedProgram} {n fuel : Nat} {v w : VmState} {code : ExitCode}
    (h : Sbpf.runFuel prog sys fuel v = .halt code w)
    (real : code = .outOfCompute → w.cu ≤ 0) :
    match segment prog sys n v with
    | .cont u => n ≤ fuel ∧ Sbpf.runFuel prog sys (fuel - n) u = .halt code w
    | .halt d u => d = code ∧ u = w := by
  induction n generalizing v fuel with
  | zero => exact ⟨Nat.zero_le _, h⟩
  | succ n ih =>
    rw [segment]
    cases fuel with
    | zero =>
      rw [Sbpf.runFuel] at h
      cases h
      rw [show stepInsn prog sys w = .halt .outOfCompute w from
        by rw [stepInsn, ite_eq_left (real rfl)]]
      exact ⟨rfl, rfl⟩
    | succ fuel =>
      rw [Sbpf.runFuel] at h
      cases e : stepInsn prog sys v with
      | halt c u =>
        rw [e] at h
        dsimp only at h ⊢
        cases h
        exact ⟨rfl, rfl⟩
      | cont u =>
        rw [e] at h
        dsimp only at h ⊢
        have a := ih (v := u) (fuel := fuel) h
        cases f : segment prog sys n u with
        | halt c t => rw [f] at a; exact a
        | cont t =>
          rw [f] at a
          exact ⟨Nat.succ_le_succ a.1, by rw [Nat.succ_sub_succ_eq_sub]; exact a.2⟩

/-- The same observation as the eager ABI, with memory and host data on success. -/
structure Returned (p : Placement) (code : ExitCode) (v : VmState) (z : Native) : Prop where
  clean : atCleanReturn p.site.abi z.1.1.1
  reads : Reads (readExitCode p.site.abi z.1.1.1) (readRemCu p.site.abi z.1.1.1)
    (readHaltPc p.site.abi z.1.1.1) (readRetR0 p.site.abi z.1.1.1) code v
  final : code = .ok → X64ProgramMem.HostReads p.site.abi v.mem z.1.1.1 ∧ z.1.2 = .of v

def Returns (M : HostMachine Native) (p : Placement) (s : Native) (code : ExitCode) (v : VmState) : Prop :=
  ∃ k t, 1 ≤ k ∧ StepN M k s t ∧ Returned p code v t

/-- A SysV entry, including the full guest memory relation and the host's private side. -/
structure Entered (p : Placement) (img : Image) (T : Text) (v : VmState) (s : Native) : Prop where
  call : X64EntryLive.AbiCall p.site.arch.profile p.site.abi img.bytes T.ver T.cfg v s.1.1.1
  side : s.1.2 = .of v

/-- A local simulation can start at a dispatcher or inside a fragment. The relation
    may carry additional invariants on the publication table, meter and register file. -/
def BlockStep (p : Placement) (ir : PackedIrProg) (img : Image) {T : Text} {sys : SyscallHandler}
    (H : Host p T sys) (R : VmState → Native → Prop) (v : VmState) (s : Native) : Prop :=
  ∃ k t, 1 ≤ k ∧ StepN (machine p ir img H) k s t ∧
    match segment T.prog sys (cost ir v.pc) v with
    | .cont w => R w t
    | .halt c w => Returned p c w t

/-- The missing local proof obligation for general emitted code. In particular
    `block` must prove that all required allocations can be made along the segment. -/
structure BlockSimulation (p : Placement) (ir : PackedIrProg) (img : Image) {T : Text} {sys : SyscallHandler}
    (H : Host p T sys) (R : VmState → Native → Prop) (v : VmState) (s : Native) : Prop where
  start : T.Starts v → Entered p img T v s →
    ∃ k t, StepN (machine p ir img H) k s t ∧ R v t
  block : ∀ u z, R u z →
    (u.pc < T.prog.numSlots → (∃ i, T.prog.insns[u.pc]! = some i) →
      (nextBlock ir u.pc).endPc = slotAfter ir u.pc (nextBlock ir u.pc).insnCount ∧
      WalkOk ir T.prog u.pc (nextBlock ir u.pc).insnCount) →
    BlockStep p ir img H R u z

theorem Returns.prepend {M : HostMachine Native} {k : Nat} {s t : Native} {code : ExitCode} {w : VmState}
    (a : StepN M k s t) (b : Returns M p t code w) : Returns M p s code w := by
  obtain ⟨n, z, hn, tr, ret⟩ := b
  exact ⟨k + n, z, by omega, a.trans tr, ret⟩

variable {R : VmState → Native → Prop} {v w : VmState} {s : Native} {fuel : Nat} {code : ExitCode}

/-- Compose any number of segments. An early fault inside a segment and the last,
    partially funded block both use the halt case of `split_segment`. -/
theorem compose (prep : LazyText T ir) (sim : BlockSimulation p ir img H R v s)
    {u : VmState} {z : Native} (hz : R u z)
    (hrun : Sbpf.runFuel T.prog sys fuel u = .halt code w)
    (real : code = .outOfCompute → w.cu ≤ 0) : Returns (machine p ir img H) p z code w := by
  induction fuel using Nat.strongRecOn generalizing u z with
  | ind fuel ih =>
    obtain ⟨k, t, hk, steps, post⟩ := sim.block u z hz (fun hp hi => prep.blocks hp hi)
    have a := split_segment (n := cost ir u.pc) hrun real
    cases e : segment T.prog sys (cost ir u.pc) u with
    | halt c f =>
      rw [e] at a post
      obtain ⟨rfl, rfl⟩ := a
      exact ⟨k, t, hk, steps, post⟩
    | cont x =>
      rw [e] at a post
      have pos : 0 < cost ir u.pc := Nat.le_max_left _ _
      have le := a.1
      exact Returns.prepend steps (ih (fuel - cost ir u.pc) (by omega) post a.2)

/-- Whole-run induction for a specified shared image and a verified lazy text.
    A callback may publish many entries and later blocks may revisit any of them. -/
theorem fragments_whole_run_x64 (prep : LazyText T ir) (sim : BlockSimulation p ir img H R v s)
    (start : T.Starts v) (entry : Entered p img T v s)
    (hrun : Sbpf.runFuel T.prog sys fuel v = .halt code w)
    (real : code = .outOfCompute → w.cu ≤ 0) : Returns (machine p ir img H) p s code w := by
  obtain ⟨_, _, steps, hz⟩ := sim.start start entry
  exact Returns.prepend steps (compose prep sim hz hrun real)

/-- The unconditional fuel dichotomy of `ExportsProved.image_x64_ends`, under
    the same local simulation as the exact composition theorem above. -/
theorem fragments_whole_run_or_fuel (prep : LazyText T ir) (sim : BlockSimulation p ir img H R v s)
    (start : T.Starts v) (entry : Entered p img T v s)
    (hrun : Sbpf.runFuel T.prog sys fuel v = .halt code w) :
    Returns (machine p ir img H) p s code w ∨ (code = .outOfCompute ∧ ¬ w.cu ≤ 0) := by
  by_cases short : code = .outOfCompute ∧ ¬ w.cu ≤ 0
  · exact .inr short
  · exact .inl (fragments_whole_run_x64 prep sim start entry hrun
      (fun e => Classical.byContradiction fun h => short ⟨e, h⟩))

end WholeRun

open Trjitt.Sbpf Trjitt.Ir Trjitt.ExportsProved WholeRun

section
variable {p : Placement} {ir : PackedIrProg} {T : Text} {sys : SyscallHandler} {H : Host p T sys}
    {R : VmState → Native → Prop} {v w : VmState} {s : Native} {fuel : Nat} {code : ExitCode}

/-- **Conditional Lazy composition** for the production shared runtime. -/
theorem lazy_whole_run_x64 (prep : LazyText T ir)
    (sim : BlockSimulation p ir (lazyImage p ir) H R v s)
    (start : T.Starts v) (entry : Entered p (lazyImage p ir) T v s)
    (hrun : Sbpf.runFuel T.prog sys fuel v = .halt code w)
    (real : code = .outOfCompute → w.cu ≤ 0) :
    Returns (machine p ir (lazyImage p ir) H) p s code w :=
  fragments_whole_run_x64 prep sim start entry hrun real

/-- **Conditional Compact composition** for the worker export and its packed index. -/
theorem compact_whole_run_x64 {workers : UInt32} (prep : LazyText T ir)
    (sim : BlockSimulation p ir (compactImage p ir workers) H R v s)
    (start : T.Starts v) (entry : Entered p (compactImage p ir workers) T v s)
    (hrun : Sbpf.runFuel T.prog sys fuel v = .halt code w)
    (real : code = .outOfCompute → w.cu ≤ 0) :
    Returns (machine p ir (compactImage p ir workers) H) p s code w :=
  fragments_whole_run_x64 prep sim start entry hrun real

end

#trjitt_verify_axioms WholeRun.fresh_disjoint
#trjitt_verify_axioms WholeRun.lift_hosted
#trjitt_verify_axioms WholeRun.lift_isa
#trjitt_verify_axioms WholeRun.lift_callback
#trjitt_verify_axioms WholeRun.split_segment
#trjitt_verify_axioms WholeRun.compose
#trjitt_verify_axioms WholeRun.fragments_whole_run_or_fuel
#trjitt_verify_axioms WholeRun.fragments_whole_run_x64
#trjitt_verify_axioms lazy_whole_run_x64
#trjitt_verify_axioms compact_whole_run_x64

/-! ## A cold, branching fragment with two visited blocks

We specialize the local relation at the two executable block entries. `check_sound`
works for a supplied image. `production_of_check` and `compact_of_check` take
the closed machine check for each production image as a premise. The kernel
discharges the check below for the runtime through the last helper used here,
including the real prologue, resolver, debit, exit and epilogue.
-/

namespace WholeRun.Branch

open ZellicX86 X64Adequacy X64EntryLive X64HostOracle X64OpSimCall
open X64Emit X64EmitOps X64CodeBuf Trjitt.Emit.X64Encoder
open Trjitt.EndToEnd (nonVacSbpfVm0)
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

/-- JEQ r0, 0, +1 followed by two distinct EXITs. -/
def text : ByteArray := ⟨#[0x15,0,1,0,0,0,0,0, 0x95,0,0,0,0,0,0,0, 0x95,0,0,0,0,0,0,0]⟩

private theorem get_ok {α : Type} (r : Except VerifyError α) (h : r.toOption.isSome) :
    r = .ok (r.toOption.get h) := by
  cases r with
  | ok => rfl
  | error => cases h

def prog : VerifiedProgram :=
  (verifyProgramWithConfig .v3 text 0 (.forVersion .v3)).toOption.get (by decide +kernel)

def source : Text := ⟨.v3, .forVersion .v3, text, 0, prog, get_ok _ (by decide +kernel),
  targetConfigWf_forVersion .v3, by decide⟩

def ir : PackedIrProg := (verify .v3 (.forVersion .v3) text 0).toOption.get (by decide +kernel)

theorem prepared : LazyText source ir := lazyText_of_verify source (get_ok _ (by decide +kernel))

/-- For this leaf program the bottom of the reserved host stack is unused.
    Put the two dispatch levels there, below all native frames in this run. -/
def p : Placement where
  site := ⟨X64Target.arch, callAbi 64⟩
  owner := 0x600000
  callback := 0x700000
  table := 0x400000000
  page := fun i => BitVec.ofNat 64 (0x400001000 + i * 4096)

def dst : UInt64 := 0x100010000
def v := nonVacSbpfVm0
def mid : VmState := { v with pc := 2, cu := 99 }
def last : VmState := { v with pc := 2, cu := 98 }

def host : Host p source defaultSyscallHandler :=
  refusingHost source.ver p.site.arch.profile (oracleEnv p.site.abi)

theorem starts : source.Starts v := ⟨Nat.le_refl _, by decide +kernel, rfl⟩
theorem take_branch : stepInsn prog defaultSyscallHandler v = .cont mid := by
  rw [stepInsn, ite_eq_right (by decide), ite_eq_right (by decide +kernel),
    show prog.insns[v.pc]! = some (.jcc64Imm .eq 0 1 0) by decide +kernel]
  rfl

theorem take_exit : stepInsn prog defaultSyscallHandler mid = .halt .ok last := by
  rw [stepInsn, ite_eq_right (by decide), ite_eq_right (by decide +kernel),
    show prog.insns[mid.pc]! = some .exit by decide +kernel]
  rfl

theorem runs : Sbpf.runFuel source.prog defaultSyscallHandler 2 v = .halt .ok last := by
  simp only [show source.prog = prog from rfl, Sbpf.runFuel, take_branch, take_exit]

/- `mkIdx` uses the platform word width, which is opaque to kernel reduction.
   Expose just the small bucket indices used by this fragment. -/
section Buckets
open Std.DHashMap.Internal
private abbrev Labels := Std.HashMap Nat UInt32
private abbrev RawLabels := Raw₀ Nat (fun _ => UInt32)

private def bucket (n : Nat) (hn : 0 < n) (k : UInt64) : Fin n :=
  if h : n = 16 ∧ (scrambleHash k).toNat < 2^32 then
    ⟨(scrambleHash k).toNat &&& 15, by have : (scrambleHash k).toNat &&& 15 ≤ 15 := Nat.and_le_right; omega⟩
  else ⟨(mkIdx n hn k).1.toNat, (mkIdx n hn k).2⟩

private theorem bucket_eq (n : Nat) (hn : 0 < n) (k : UInt64) :
    bucket n hn k = ⟨(mkIdx n hn k).1.toNat, (mkIdx n hn k).2⟩ := by
  unfold bucket
  split
  · rename_i h
    obtain ⟨rfl, hk⟩ := h
    apply Fin.ext
    simp only [mkIdx, USize.toNat_and, USize.toNat_sub, USize.toNat_one, USize.toNat_ofNat',
      UInt64.toNat_toUSize]
    rcases System.Platform.numBits_eq with e | e <;> rw [e, Nat.mod_eq_of_lt (show (scrambleHash k).toNat < _ by omega)] <;> rfl
  · rfl

private def addRaw (m : RawLabels) (a : Nat) (b : UInt32) : RawLabels :=
  let ⟨⟨size, buckets⟩, hm⟩ := m
  let ⟨i, h⟩ := bucket buckets.size hm (hash a)
  let bkt := buckets[i]
  if bkt.contains a then
    let buckets' := buckets.set i .nil
    ⟨⟨size, buckets'.set i (bkt.replace a b) (by simpa [buckets'])⟩, by simpa [buckets']⟩
  else
    let buckets' := buckets.set i (AssocList.cons a b bkt)
    Raw₀.expandIfNecessary ⟨⟨size + 1, buckets'⟩, by simpa [buckets']⟩

private theorem addRaw_eq (m : RawLabels) (a : Nat) (b : UInt32) :
    addRaw m a b = Raw₀.insert m a b := by
  obtain ⟨⟨size, buckets⟩, hm⟩ := m
  simp only [addRaw, bucket_eq, Raw₀.insert]
  rfl

private def add (m : Labels) (a : Nat) (b : UInt32) : Labels :=
  ⟨⟨(addRaw ⟨m.inner.inner, m.inner.wf.size_buckets_pos⟩ a b).1,
    by rw [addRaw_eq]; exact (m.inner.insert a b).wf⟩⟩

private theorem insert_eq (m : Labels) (a : Nat) (b : UInt32) : m.insert a b = add m a b := by
  have ext : ∀ x y : Labels, x.inner.inner = y.inner.inner → x = y := by
    rintro ⟨⟨x, _⟩⟩ ⟨⟨y, _⟩⟩ e
    cases e
    rfl
  apply ext
  exact (congrArg Subtype.val (addRaw_eq ⟨m.inner.inner, m.inner.wf.size_buckets_pos⟩ a b)).symm

private def atBucket (m : Labels) (a : Nat) :=
  let bs := m.inner.inner.buckets
  bs[bucket bs.size m.inner.wf.size_buckets_pos (hash a)]

private theorem contains_eq (m : Labels) (a : Nat) : m.contains a = (atBucket m a).contains a := by
  unfold atBucket
  simp only [bucket_eq]
  rfl

private theorem get_eq (m : Labels) (a : Nat) : m[a]! = (atBucket m a).get! a := by
  unfold atBucket
  simp only [bucket_eq]
  rfl

end Buckets

/-- Link the actual runtime stages through the region-table initializer.
    Omit the unused translation, syscall, probe and fault helpers. -/
def headState : EmitState :=
  ((rtExits ir p.owner p.callback p.table).markTargetHere rtT.refreshWinTables).withCb fun b =>
    emitRet (emitX64InitRegionTables ir.version ir.cfg b rdi frameOffRoWinTbl frameOffWrWinTbl rsi)

def img : Image :=
  ⟨applyX64Rel32Fixups headState.cb headState.targetOffs, headState.targetOffs, false⟩

def initialState (image : Image) : Native :=
  (((abiEntry p.site.abi image.bytes 0 v, 0), HostSide.of v), emptyCache ir image)

/-- A checker for a quiet ISA interval. A stopped machine or any event fails the check. -/
def advance (n : Nat) (z : Native) : Option Native :=
  match ZellicX86.run p.site.arch.profile p.site.arch.oracle n z.1.1.1 z.1.1.2 with
  | (.running t, [], j) => some (((t, j), z.1.2), z.2)
  | _ => none

def cleanB (a : X64Abi) (s : State) : Bool :=
  s.cpu.rip == a.retAddr && s.cpu.gpr.rsp == a.callerRsp.add 8 &&
  s.cpu.gpr.rbx == a.saved.rbx && s.cpu.gpr.rbp == a.saved.rbp &&
  s.cpu.gpr.r12 == a.saved.r12 && s.cpu.gpr.r13 == a.saved.r13 &&
  s.cpu.gpr.r14 == a.saved.r14 && s.cpu.gpr.r15 == a.saved.r15

def emptyB (a : X64Abi) (s : State) : Bool :=
  let word := (oracleEnv a).field64 s.proc.mm.mem
  word (flatLenOff .rodata) == 0 && word (flatLenOff .stack) == 0 &&
  word (flatLenOff .heap) == 0 && word (flatLenOff .input) == 0 && word 0x110 == 0

def finalB (s : State) : Bool :=
  let a := p.site.abi
  cleanB a s && readExitCode a s == 0 && readRemCu a s == 98 &&
    readHaltPc a s == 2 && readRetR0 a s == 0 && emptyB a s

def publishedB (z : Native) : Bool :=
  let m := z.1.1.1.proc.mm.mem
  lookup p m 0 == dst.toBitVec && lookup p m 1 == dst.toBitVec.add 19 &&
    lookup p m 2 == dst.toBitVec.add 39 && z.2.published.test 0 &&
    z.2.published.test 1 && z.2.published.test 2

/-- Lazy publishes all three entries together. Compact publishes just the
    requested indexed entry and branches to another offset in the image. -/
def locations (image : Image) (first second : Native) : Bool :=
  if image.indexed then
    let atPc := fun pc off =>
      indexOffset image pc == some off
    atPc 0 8679 && atPc 1 8694 && atPc 2 8714 &&
    lookup p first.1.1.1.proc.mm.mem 0 == p.site.abi.codeBase.add 8679 &&
    first.1.1.1.cpu.rip == p.site.abi.codeBase.add 8679 &&
    second.1.1.1.cpu.rip == p.site.abi.codeBase.add 8714 && first.2.used.isEmpty
  else first.1.1.1.cpu.rip == dst.toBitVec && publishedB first &&
    second.1.1.1.cpu.rip == dst.toBitVec.add 39

/-- At entry the dispatch table is empty. Stop at both block boundaries to
    check that execution took the branch and charged the first block once. -/
def check (image : Image) : Bool :=
  match advance 127 (initialState image) with
  | none => false
  | some sc =>
    match callback p ir image dst sc with
    | none => false
    | some ret =>
      match advance 11 ret with
      | none => false
      | some first =>
        match advance 9 first with
        | none => false
        | some second =>
          match advance 37 second with
          | none => false
          | some t =>
            decide (image.bytes.size < 2^31 - 4096) &&
            locations image first second &&
            second.1.1.1.cpu.gpr.r15 == 99 && finalB t.1.1.1

abbrev M (image : Image) := machine p ir image host

theorem advance_sound (image : Image) {n : Nat} {z t : Native} (e : advance n z = some t) :
    StepN (M image) n z t ∧ t.1.2 = z.1.2 := by
  unfold advance at e
  split at e
  · rename_i u pos hr
    cases e
    exact ⟨lift_isa z.1.2 z.2 ((p.site.arch.steps_iff _ _ (u, pos)).mpr hr), rfl⟩
  · contradiction

theorem callback_side {image : Image} {s t : Native} (h : callback p ir image dst s = some t) :
    t.1.2 = s.1.2 := by
  simp only [callback, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h
  rfl

theorem empty_sound {s : State} (h : emptyB p.site.abi s = true) :
    X64ProgramMem.HostReads p.site.abi last.mem s := by
  simp only [emptyB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨r, st⟩, hp⟩, i⟩, n⟩ := h
  have noExt : ∀ k, ¬ k < last.mem.extRegions.size := fun k => Nat.not_lt_zero k
  refine ⟨?_, ?_, ?_, plainLayout p.site.abi last.mem, n, by decide, ?_,
    TableOk.empty rfl rfl ?_, ?_, ?_⟩
  · intro rid
    cases rid with
    | rodata => exact r
    | stack => exact st
    | heap => exact hp
    | input => exact i
  · intro rid j hj
    cases rid <;> exact absurd hj (Nat.not_lt_zero j)
  · intro rid; cases rid <;> decide
  · intro j hj; exact absurd hj (Nat.not_lt_zero j)
  · intro rid; cases rid <;> rfl
  · refine ⟨?_, ?_, fun _ j _ hj => absurd hj (noExt j), fun j hj => absurd hj (noExt j),
      fun j hj => absurd hj (noExt j)⟩
    · intro rid hr; cases rid <;> first | rfl | contradiction
    · intro rid _; cases rid <;> decide
  · intro j hj; exact absurd hj (noExt j)

theorem final_sound {z : Native} (h : finalB z.1.1.1 = true) (side : z.1.2 = .of v) :
    Returned p .ok last z := by
  simp only [finalB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨cl, ec⟩, cu⟩, pc⟩, r0⟩, mem⟩ := h
  simp only [cleanB, Bool.and_eq_true, beq_iff_eq, and_assoc] at cl
  exact ⟨cl, ⟨fun _ => ec, (fun e => nomatch e), cu, fun _ => pc, fun _ => r0⟩,
    fun _ => ⟨empty_sound mem, side⟩⟩

/-- Machine evidence at both block entries, including the actual table slots
    and the exact number of instructions in each interval. -/
structure Trace (image : Image) (first second t : Native) : Prop where
  entered : Entered p image source v (initialState image)
  dispatch : StepN (M image) 139 (initialState image) first
  blocks : locations image first second = true
  branch : StepN (M image) 9 first second
  cu : second.1.1.1.cpu.gpr.r15 = 99
  exit : StepN (M image) 37 second t
  result : Returned p .ok last t

theorem check_sound {image : Image} (h : check image = true) :
    ∃ first second t, Trace image first second t := by
  unfold check at h
  split at h
  · contradiction
  rename_i sc hsc
  split at h
  · contradiction
  rename_i ret hr
  split at h
  · contradiction
  rename_i first hf
  split at h
  · contradiction
  rename_i second hs
  split at h
  · contradiction
  rename_i t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨fits, blocks⟩, cu⟩, obs⟩ := h
  obtain ⟨a, sa⟩ := advance_sound image hsc
  obtain ⟨b, sb⟩ := advance_sound image hf
  obtain ⟨d, sd⟩ := advance_sound image hs
  obtain ⟨e, se⟩ := advance_sound image ht
  have c : StepN (M image) 1 sc ret := lift_callback hr
  refine ⟨first, second, t, ⟨?_, rfl⟩, (a.trans c).trans b, blocks, d, cu, e,
    final_sound obs (se.trans (sd.trans (sb.trans ((callback_side hr).trans sa))))⟩
  exact callAbi_call (ver := source.ver) (cfg := source.cfg) (img := image.bytes)
    (vm := v) (S := 0) (by decide) (by decide) rfl fits

/-- This two-point relation has one case per visited block. -/
inductive At (first second : Native) : VmState → Native → Prop where
  | here : At first second v first
  | there : At first second mid second

theorem branch_seg : segment prog defaultSyscallHandler (cost ir v.pc) v = .cont mid := by
  rw [show cost ir v.pc = 1 by decide +kernel, segment, take_branch]
  rfl

theorem exit_seg : segment prog defaultSyscallHandler (cost ir mid.pc) mid = .halt .ok last := by
  rw [show cost ir mid.pc = 1 by decide +kernel, segment, take_exit]

theorem Trace.sim {image : Image} {first second t : Native} (tr : Trace image first second t) :
    BlockSimulation p ir image host (At first second) v (initialState image) where
  start _ _ := ⟨_, _, tr.dispatch, .here⟩
  block u z h _ := by
    cases h with
    | here =>
      refine ⟨9, second, by decide, tr.branch, ?_⟩
      rw [show source.prog = prog from rfl, branch_seg]
      exact .there
    | there =>
      refine ⟨37, t, by decide, tr.exit, ?_⟩
      rw [show source.prog = prog from rfl, exit_seg]
      exact tr.result

/-- A finite trace check suffices to discharge every premise for this program. -/
theorem production_of_check (h : check (lazyImage p ir) = true) :
    Returns (M (lazyImage p ir)) p (initialState (lazyImage p ir)) .ok last := by
  obtain ⟨_, _, _, tr⟩ := check_sound h
  exact lazy_whole_run_x64 prepared tr.sim starts tr.entered runs (fun e => nomatch e)

theorem compact_of_check (h : check (compactImage p ir 1) = true) :
    Returns (M (compactImage p ir 1)) p (initialState (compactImage p ir 1)) .ok last := by
  obtain ⟨_, _, _, tr⟩ := check_sound h
  exact compact_whole_run_x64 prepared tr.sim starts tr.entered runs (fun e => nomatch e)

#trjitt_verify_axioms compact_of_check
#trjitt_verify_axioms prepared
#trjitt_verify_axioms runs
#trjitt_verify_axioms check_sound
#trjitt_verify_axioms Trace.sim
#trjitt_verify_axioms production_of_check

set_option maxHeartbeats 80000000 in
theorem checked : check img = true := by
  simp only [check, callback, resolve, install, compileFunction, finish, insert_eq, contains_eq, get_eq]
  decide +kernel

#trjitt_verify_axioms checked

theorem branch_trace : ∃ first second t, Trace img first second t := check_sound checked

/-- Two actual blocks of a cold fragment. The shared runtime used here stops
    after refreshWinTables. This closed example does not require a template
    correctness hypothesis. -/
theorem branch_witness : Returns (M img) p (initialState img) .ok last := by
  obtain ⟨_, _, _, tr⟩ := branch_trace
  exact fragments_whole_run_x64 prepared tr.sim starts tr.entered runs (fun e => nomatch e)

#trjitt_verify_axioms branch_trace
#trjitt_verify_axioms branch_witness

end WholeRun.Branch
end Trjitt.Backend.X64Lazy
