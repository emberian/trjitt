import Trjitt.Emit.MemAndCallSim.Arm64Mem
import Trjitt.Pass.DynamicFrame

/-!
# Certified ARMv8-A Internal `CallFrame` & External `SyscallHandler` Simulation (`Trjitt.Emit.MemAndCallSim.Arm64Call`)

Section 6 of `Trjitt.Emit.MemAndCallSim`:
- 6A. Internal BPF-to-BPF `CallFrame` (`depth ≤ 64`) push/pop & depth-exceeded trap soundness over unmodified `LNSym` `Arm.run`.
- 6B. External Solana `SyscallHandler` spill/reload trampoline soundness over unmodified `LNSym` `Arm.run`.
-/

namespace Trjitt.Emit.MemAndCallSim

open BitVec
open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder hiding stepi_encodeLdr64 stepi_encodeStr64 stepi_encodeLdp64Signed stepi_encodeStp64Signed

/-! ## 6. Internal BPF `CallFrame` (`depth ≤ 64`) & External `SyscallHandler` Trampoline (`LNSym`) -/

section CallFrameAndSyscallSim

/-- Pure-kernel 16-byte ↔ pair-of-8-byte `read_mem_bytes` decomposition (`LDP` bridge). -/
theorem read_mem_bytes_16_lo_hi (s : ArmState) (addr : BitVec 64) :
    BitVec.extractLsb' 0 64 (read_mem_bytes 16 addr s) = read_mem_bytes 8 addr s ∧
    BitVec.extractLsb' 64 64 (read_mem_bytes 16 addr s) = read_mem_bytes 8 (addr + 8#64) s := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', Memory.State.read_mem_bytes_eq_mem_read_bytes,
        Memory.State.read_mem_bytes_eq_mem_read_bytes,
        Memory.getLsbD_read_bytes (by decide), Memory.getLsbD_read_bytes (by decide)]
    simp only [hi, decide_true, Bool.true_and, Nat.zero_add, show i < 16 * 8 by omega]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', Memory.State.read_mem_bytes_eq_mem_read_bytes,
        Memory.State.read_mem_bytes_eq_mem_read_bytes,
        Memory.getLsbD_read_bytes (by decide), Memory.getLsbD_read_bytes (by decide)]
    have hdiv : (64 + i) / 8 = 8 + i / 8 := by omega
    have hmod : (64 + i) % 8 = i % 8 := by omega
    have haddr : addr + BitVec.ofNat 64 (8 + i / 8) = addr + 8#64 + BitVec.ofNat 64 (i / 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [hi, decide_true, Bool.true_and, show 64 + i < 16 * 8 by omega,
               hdiv, hmod, haddr]

/-- Pure-kernel `STP` write-then-read pair roundtrip: writing `(v2 ++ v1)` at `addr` via
`write_mem_bytes 16` stores `v1` at `addr` and `v2` at `addr + 8#64`. -/
theorem read_mem_bytes_16_write_pair (s : ArmState) (addr v1 v2 : BitVec 64)
    (hnowrap : addr.toNat + 16 ≤ 2 ^ 64) :
    read_mem_bytes 8 addr (write_mem_bytes 16 addr ((v2 ++ v1).cast (by decide)) s) = v1 ∧
    read_mem_bytes 8 (addr + 8#64) (write_mem_bytes 16 addr ((v2 ++ v1).cast (by decide)) s) = v2 := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.getLsbD_read_bytes (by decide),
        Memory.write_mem_bytes_eq_mem_write_bytes]
    dsimp only
    rw [Memory.write_bytes_eq hnowrap]
    have hdiv : i / 8 < 8 := by omega
    have hadd : (addr + BitVec.ofNat 64 (i / 8)).toNat = addr.toNat + i / 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hnlt : ¬ (addr + BitVec.ofNat 64 (i / 8) < addr) := by
      intro h; have := BitVec.lt_def.mp h; omega
    have hnge : ¬ ((addr + BitVec.ofNat 64 (i / 8)).toNat ≥ addr.toNat + 16) := by omega
    have hsub : ((addr + BitVec.ofNat 64 (i / 8)) - addr).toNat = i / 8 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hadd]; omega
    simp only [show i < 8 * 8 by omega, decide_true, Bool.true_and, hnlt, hnge, ↓reduceIte, hsub,
               BitVec.getLsbD_extractLsByte, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    have hm7 : i % 8 ≤ 7 := by omega
    have hrec : i / 8 * 8 + i % 8 = i := by omega
    simp [hm7, hrec, hi]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.getLsbD_read_bytes (by decide),
        Memory.write_mem_bytes_eq_mem_write_bytes]
    dsimp only
    rw [Memory.write_bytes_eq hnowrap]
    have hdiv : i / 8 < 8 := by omega
    have haddr_eq : addr + 8#64 + BitVec.ofNat 64 (i / 8) = addr + BitVec.ofNat 64 (8 + i / 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [haddr_eq]
    have hadd : (addr + BitVec.ofNat 64 (8 + i / 8)).toNat = addr.toNat + (8 + i / 8) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hnlt : ¬ (addr + BitVec.ofNat 64 (8 + i / 8) < addr) := by
      intro h; have := BitVec.lt_def.mp h; omega
    have hnge : ¬ ((addr + BitVec.ofNat 64 (8 + i / 8)).toNat ≥ addr.toNat + 16) := by omega
    have hsub : ((addr + BitVec.ofNat 64 (8 + i / 8)) - addr).toNat = 8 + i / 8 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hadd]; omega
    simp only [show i < 8 * 8 by omega, decide_true, Bool.true_and, hnlt, hnge, ↓reduceIte, hsub,
               BitVec.getLsbD_extractLsByte, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    have hm7 : i % 8 ≤ 7 := by omega
    have hrec : (8 + i / 8) * 8 + i % 8 = 64 + i := by omega
    have hn64 : ¬ (64 + i < 64) := by omega
    have hsub64 : 64 + i - 64 = i := by omega
    simp [hm7, hrec, hn64, hsub64]

/-- Intra-span disjointness: writing `wn` bytes at `sp.base + wOff` preserves any `rn`-byte read
at `sp.base + rOff` inside the same canonical `HostSpan sp` whenever `[wOff, wOff+wn)` and `[rOff, rOff+rn)`
do not overlap. -/
theorem read_mem_bytes_of_write_mem_bytes_disjoint_offsets
    (s : ArmState) (sp : HostSpan) (wOff wn rOff rn : Nat) (val : BitVec (wn * 8))
    (hcan : sp.canonicalLa48)
    (hw : wOff + wn ≤ sp.len) (hr : rOff + rn ≤ sp.len)
    (hdisj : wOff + wn ≤ rOff ∨ rOff + rn ≤ wOff) :
    read_mem_bytes rn (sp.base + BitVec.ofNat 64 rOff)
      (write_mem_bytes wn (sp.base + BitVec.ofNat 64 wOff) val s) =
    read_mem_bytes rn (sp.base + BitVec.ofNat 64 rOff) s := by
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan
  have hwBase : (sp.base + BitVec.ofNat 64 wOff).toNat = sp.base.toNat + wOff := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hrBase : (sp.base + BitVec.ofNat 64 rOff).toNat = sp.base.toNat + rOff := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h := read_mem_bytes_of_write_mem_bytes_disjoint_span s
    ⟨sp.base + BitVec.ofNat 64 wOff, wn⟩ ⟨sp.base + BitVec.ofNat 64 rOff, rn⟩ 0 wn 0 rn val
    (by unfold HostSpan.canonicalLa48 la48UserLimit; dsimp only; omega)
    (by unfold HostSpan.canonicalLa48 la48UserLimit; dsimp only; omega)
    (by unfold HostSpan.disjoint; dsimp only; omega)
    (by simp) (by simp)
  simpa [BitVec.add_zero] using h

/-- Writing inside `arena.hostSpSpan` preserves `GuestMemMapped`, `CtxMetadataLoaded`, and `ProgramLoadedAt`. -/
theorem write_hostSp_preserves_guest_ctx_prog
    (arena : NativeArena) (m : Sbpf.GuestMem) (s : ArmState) (words : List (BitVec 32))
    (off n : Nat) (val : BitVec (n * 8))
    (hdisj : NativeArenaDisjoint arena)
    (hmap : GuestMemMapped arena m s)
    (hctx : CtxMetadataLoaded arena s)
    (hprog : ProgramLoadedAt s arena.codeBase words)
    (hin : off + n ≤ arena.spSize) :
    let s' := write_mem_bytes n (arena.spBase + BitVec.ofNat 64 off) val s
    GuestMemMapped arena m s' ∧ CtxMetadataLoaded arena s' ∧ ProgramLoadedAt s' arena.codeBase words := by
  intro s'
  have hcanSp := hdisj.hostSp_canonical
  have hctx' : CtxMetadataLoaded arena s' :=
    hctx.of_write_disjoint_span arena.hostSpSpan off n val hcanSp hdisj.ctx_canonical hdisj.hostSp_disjoint_ctx hin
  have hprog' : ProgramLoadedAt s' arena.codeBase words := programLoadedAt_write_mem_bytes hprog
  obtain ⟨hroS, hroW, hroB, hstS, hstW, hstB, hhpS, hhpW, hhpB, hinS, hinW, hinB⟩ := hmap
  refine ⟨⟨hroS, hroW, fun i hi => ?_, hstS, hstW, fun i hi => ?_, hhpS, hhpW, fun i hi => ?_, hinS, hinW, fun i hi => ?_⟩,
          hctx', hprog'⟩
  · exact (write_mem_bytes_preserves_disjoint_span s arena.hostSpSpan (arena.regionSpan .rodata) off n val
      hcanSp (hdisj.region_canonical .rodata) (hdisj.hostSp_disjoint_region .rodata) hin i (by simp [NativeArena.regionSpan, NativeArena.regionLen]; omega)).trans (hroB i hi)
  · exact (write_mem_bytes_preserves_disjoint_span s arena.hostSpSpan (arena.regionSpan .stack) off n val
      hcanSp (hdisj.region_canonical .stack) (hdisj.hostSp_disjoint_region .stack) hin i (by simp [NativeArena.regionSpan, NativeArena.regionLen]; omega)).trans (hstB i hi)
  · exact (write_mem_bytes_preserves_disjoint_span s arena.hostSpSpan (arena.regionSpan .heap) off n val
      hcanSp (hdisj.region_canonical .heap) (hdisj.hostSp_disjoint_region .heap) hin i (by simp [NativeArena.regionSpan, NativeArena.regionLen]; omega)).trans (hhpB i hi)
  · exact (write_mem_bytes_preserves_disjoint_span s arena.hostSpSpan (arena.regionSpan .input) off n val
      hcanSp (hdisj.region_canonical .input) (hdisj.hostSp_disjoint_region .input) hin i (by simp [NativeArena.regionSpan, NativeArena.regionLen]; omega)).trans (hinB i hi)

/-! ### 6A. Internal BPF-to-BPF `CallFrame` (`depth ≤ 64`) Push & Pop Soundness -/

/-- Host byte offset within `arena.hostSpSpan` for saved BPF call frame `k` (`0 ≤ k < 63`),
each frame occupying 48 bytes (16-byte aligned: `(r6, r7)`, `(r8, r9)`, `(r10, outerLr)`). -/
def callFrameBaseOff (arena : NativeArena) (k : Nat) : Nat :=
  arena.spSize - 48 * (k + 1)

/-- Expected host link register `x30` at call depth `k`:
`rootLr` at top level (`k = 0`), else `pcToAddr frames[k - 1].returnPc`. -/
def expectedOuterLr (pcToAddr : Nat → BitVec 64) (rootLr : BitVec 64)
    (frames : Array Sbpf.CallFrame) (k : Nat) : BitVec 64 :=
  if h : 0 < k ∧ k ≤ frames.size then
    pcToAddr (frames[k - 1]'(by omega)).returnPc
  else
    rootLr

/-- **BPF-to-BPF Call Stack Simulation Invariant (`CallStackSynced`):**
Models up to `64` active frames (`frames.size < 64`), 16-byte aligned host `SP`, `xCallDepth = frames.size`,
`x30 = expectedOuterLr frames.size`, and all `frames.size` 48-byte saved frames in `arena.hostSpSpan`. -/
def CallStackSynced (arena : NativeArena) (pcToAddr : Nat → BitVec 64)
    (rootLr : BitVec 64) (frames : Array Sbpf.CallFrame) (s : ArmState) : Prop :=
  frames.size < 64 ∧
  64 * 48 ≤ arena.spSize ∧
  Aligned (arena.spBase + BitVec.ofNat 64 arena.spSize) 4 ∧
  r (.GPR xCallDepth) s = BitVec.ofNat 64 frames.size ∧
  r (.GPR 31#5) s = arena.spBase + BitVec.ofNat 64 (arena.spSize - 48 * frames.size) ∧
  CheckSPAlignment s ∧
  r (.GPR 30#5) s = expectedOuterLr pcToAddr rootLr frames frames.size ∧
  (∀ (k : Nat) (hk : k < frames.size),
    let fb := arena.spBase + BitVec.ofNat 64 (callFrameBaseOff arena k)
    read_mem_bytes 8 fb s = frames[k].savedR6.toBitVec ∧
    read_mem_bytes 8 (fb + 8#64) s = frames[k].savedR7.toBitVec ∧
    read_mem_bytes 8 (fb + 16#64) s = frames[k].savedR8.toBitVec ∧
    read_mem_bytes 8 (fb + 24#64) s = frames[k].savedR9.toBitVec ∧
    read_mem_bytes 8 (fb + 32#64) s = frames[k].savedR10.toBitVec ∧
    read_mem_bytes 8 (fb + 40#64) s = expectedOuterLr pcToAddr rootLr frames k)

theorem CallStackSynced.of_w {arena : NativeArena} {pcToAddr : Nat → BitVec 64}
    {rootLr : BitVec 64} {frames : Array Sbpf.CallFrame} {s : ArmState}
    (hc : CallStackSynced arena pcToAddr rootLr frames s)
    {fld : StateField} {v : state_value fld}
    (hcd : fld ≠ .GPR xCallDepth) (hsp : fld ≠ .GPR 31#5) (hlr : fld ≠ .GPR 30#5) :
    CallStackSynced arena pcToAddr rootLr frames (w fld v s) := by
  obtain ⟨hsz, hspSz, hal, hcdEq, hspEq, hchk, hlrEq, hfr⟩ := hc
  refine ⟨hsz, hspSz, hal,
    (r_of_w_different hcd.symm).trans hcdEq,
    (r_of_w_different hsp.symm).trans hspEq,
    ?_,
    (r_of_w_different hlr.symm).trans hlrEq,
    fun k hk => ?_⟩
  · unfold CheckSPAlignment read_gpr at hchk ⊢
    rwa [r_of_w_different hsp.symm]
  · obtain ⟨r6, r7, r8, r9, r10, lr⟩ := hfr k hk
    exact ⟨read_mem_bytes_of_w.trans r6, read_mem_bytes_of_w.trans r7,
           read_mem_bytes_of_w.trans r8, read_mem_bytes_of_w.trans r9,
           read_mem_bytes_of_w.trans r10, read_mem_bytes_of_w.trans lr⟩

theorem CallStackSynced.of_write_disjoint_span {arena : NativeArena} {pcToAddr : Nat → BitVec 64}
    {rootLr : BitVec 64} {frames : Array Sbpf.CallFrame} {s : ArmState}
    (hc : CallStackSynced arena pcToAddr rootLr frames s)
    (targetSpan : HostSpan) (off n : Nat) (val : BitVec (n * 8))
    (hcanT : targetSpan.canonicalLa48) (hcanSp : arena.hostSpSpan.canonicalLa48)
    (hdisj : targetSpan.disjoint arena.hostSpSpan) (hin : off + n ≤ targetSpan.len) :
    CallStackSynced arena pcToAddr rootLr frames
      (write_mem_bytes n (targetSpan.base + BitVec.ofNat 64 off) val s) := by
  obtain ⟨hsz, hspSz, hal, hcdEq, hspEq, hchk, hlrEq, hfr⟩ := hc
  have hrm : ∀ (rOff : Nat), rOff + 8 ≤ arena.spSize →
      read_mem_bytes 8 (arena.spBase + BitVec.ofNat 64 rOff)
        (write_mem_bytes n (targetSpan.base + BitVec.ofNat 64 off) val s) =
      read_mem_bytes 8 (arena.spBase + BitVec.ofNat 64 rOff) s := fun rOff hr =>
    read_mem_bytes_of_write_mem_bytes_disjoint_span s targetSpan arena.hostSpSpan off n rOff 8 val
      hcanT hcanSp hdisj hin hr
  refine ⟨hsz, hspSz, hal,
    by rw [r_of_write_mem_bytes]; exact hcdEq,
    by rw [r_of_write_mem_bytes]; exact hspEq,
    by unfold CheckSPAlignment read_gpr at hchk ⊢; rwa [r_of_write_mem_bytes],
    by rw [r_of_write_mem_bytes]; exact hlrEq,
    fun k hk => ?_⟩
  obtain ⟨r6, r7, r8, r9, r10, lr⟩ := hfr k hk
  have hfb : callFrameBaseOff arena k + 48 ≤ arena.spSize := by unfold callFrameBaseOff; omega
  have hadd : ∀ d : Nat, arena.spBase + BitVec.ofNat 64 (callFrameBaseOff arena k) + BitVec.ofNat 64 d =
      arena.spBase + BitVec.ofNat 64 (callFrameBaseOff arena k + d) := fun d => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨(hrm _ (by omega)).trans r6, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hadd 8, hrm _ (by omega), ← hadd 8]; exact r7
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hadd 16, hrm _ (by omega), ← hadd 16]; exact r8
  · rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, hadd 24, hrm _ (by omega), ← hadd 24]; exact r9
  · rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, hadd 32, hrm _ (by omega), ← hadd 32]; exact r10
  · rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, hadd 40, hrm _ (by omega), ← hadd 40]; exact lr

private theorem read_mem_bytes_of_write_hostSp_disjoint
    (arena : NativeArena) (s : ArmState) (off1 n1 off2 n2 : Nat) (val : BitVec (n1 * 8))
    (hcan : arena.hostSpSpan.canonicalLa48)
    (h1 : off1 + n1 ≤ arena.spSize) (h2 : off2 + n2 ≤ arena.spSize)
    (hdisj : off1 + n1 ≤ off2 ∨ off2 + n2 ≤ off1) :
    read_mem_bytes n2 (arena.spBase + BitVec.ofNat 64 off2)
      (write_mem_bytes n1 (arena.spBase + BitVec.ofNat 64 off1) val s) =
    read_mem_bytes n2 (arena.spBase + BitVec.ofNat 64 off2) s :=
  read_mem_bytes_of_write_mem_bytes_disjoint_offsets s arena.hostSpSpan off1 n1 off2 n2 val hcan h1 h2 hdisj

private theorem read_mem_bytes_of_write_ctx_disjoint
    (arena : NativeArena) (s : ArmState) (off1 n1 off2 n2 : Nat) (val : BitVec (n1 * 8))
    (hcan : arena.ctxSpan.canonicalLa48)
    (h1 : off1 + n1 ≤ 168) (h2 : off2 + n2 ≤ 168)
    (hdisj : off1 + n1 ≤ off2 ∨ off2 + n2 ≤ off1) :
    read_mem_bytes n2 (arena.ctxBase + BitVec.ofNat 64 off2)
      (write_mem_bytes n1 (arena.ctxBase + BitVec.ofNat 64 off1) val s) =
    read_mem_bytes n2 (arena.ctxBase + BitVec.ofNat 64 off2) s :=
  read_mem_bytes_of_write_mem_bytes_disjoint_offsets s arena.ctxSpan off1 n1 off2 n2 val hcan h1 h2 hdisj

/-- Version-dependent sBPF `r10` stack-frame bump on `callImm` (`0` for v1/v2, `8192` for v0, `4096` for v3). -/
def callImmStackBump (ver : Sbpf.Version) : UInt64 :=
  if ver.manualStackFrameBump then 0
  else if ver.stackFrameGaps then 8192
  else 4096

/-- ARMv8-A `r10` stack-frame bump word(s) matching `callImmStackBump ver`. -/
def emitCallBumpWords (ver : Sbpf.Version) : List (BitVec 32) :=
  if ver.manualStackFrameBump then []
  else if ver.stackFrameGaps then [encodeAddImm64 (sbpfGpr 10) (sbpfGpr 10) 2#12 1#1]
  else [encodeAddImm64 (sbpfGpr 10) (sbpfGpr 10) 1#12 1#1]

/-- Register-pinned ARMv8-A internal `callImm` instruction sequence (7 words for v1/v2, 8 words for v0/v3):
1. `CMP xCallDepth, #63`
2. `B.HS depthTrapRel19` (traps `.callDepthExceeded` when `depth + 1 ≥ 64`)
3. `STP r6, r7, [SP, #-48]!`
4. `STP r8, r9, [SP, #16]`
5. `STP r10, x30, [SP, #32]`
6. `ADD xCallDepth, xCallDepth, #1`
7. Version-dependent `r10` frame bump (`0` / `+8192` / `+4096`)
8. `BL tgtRel26` (writes `x30 := returnAddr` and jumps to callee!). -/
def emitCallImmWords (ver : Sbpf.Version) (depthTrapRel19 : BitVec 19) (tgtRel26 : BitVec 26) : List (BitVec 32) :=
  [ encodeCmpImm64 xCallDepth 63#12,
    encodeBcond Cond.hs depthTrapRel19,
    encodeStp64Pre (sbpfGpr 6) (sbpfGpr 7) 31#5 (BitVec.ofInt 7 (-6)),
    encodeStp64Signed (sbpfGpr 8) (sbpfGpr 9) 31#5 2#7,
    encodeStp64Signed (sbpfGpr 10) 30#5 31#5 4#7,
    encodeAddImm64 xCallDepth xCallDepth 1#12 0#1 ] ++
  emitCallBumpWords ver ++
  [ encodeBl tgtRel26 ]

/-- Register-pinned ARMv8-A `exit` instruction sequence (7 words, x30-safe!):
1. `CBZ xCallDepth, okRel19` (branches to `.halt .ok` at depth 0)
2. `SUB xCallDepth, xCallDepth, #1`
3. `MOV xTmp1, x30` (preserves callee's return address before restoring caller's outer `x30`!)
4. `LDP r10, x30, [SP, #32]`
5. `LDP r8, r9, [SP, #16]`
6. `LDP r6, r7, [SP], #48`
7. `RET xTmp1` (jumps directly to callee's return address!). -/
def emitExitWords (okRel19 : BitVec 19) : List (BitVec 32) :=
  [ encodeCbz64 xCallDepth okRel19,
    encodeSubImm64 xCallDepth xCallDepth 1#12 0#1,
    encodeMovReg64 xTmp1 30#5,
    encodeLdp64Signed (sbpfGpr 10) 30#5 31#5 4#7,
    encodeLdp64Signed (sbpfGpr 8) (sbpfGpr 9) 31#5 2#7,
    encodeLdp64Post (sbpfGpr 6) (sbpfGpr 7) 31#5 6#7,
    encodeRet xTmp1 ]

private theorem sp_sub48_eq (spBase : BitVec 64) (off : Nat) (hge : 48 ≤ off) (hcan : spBase.toNat + off < la48UserLimit) :
    spBase + BitVec.ofNat 64 off + ((BitVec.signExtend 64 (BitVec.ofInt 7 (-6))) <<< 3) =
      spBase + BitVec.ofNat 64 (off - 48) := by
  have hm48 : ((BitVec.signExtend 64 (BitVec.ofInt 7 (-6))) <<< 3) = BitVec.ofInt 64 (-48) := by decide
  have h1 : (BitVec.ofInt 64 (-48)).toNat = 2 ^ 64 - 48 := by decide
  rw [hm48]
  apply BitVec.eq_of_toNat_eq
  unfold la48UserLimit at hcan
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1,
      show off % 2 ^ 64 = off from Nat.mod_eq_of_lt (by omega),
      show (spBase.toNat + off) % 2 ^ 64 = spBase.toNat + off from Nat.mod_eq_of_lt (by omega),
      show (off - 48) % 2 ^ 64 = off - 48 from Nat.mod_eq_of_lt (by omega),
      show (spBase.toNat + (off - 48)) % 2 ^ 64 = spBase.toNat + (off - 48) from Nat.mod_eq_of_lt (by omega)]
  have hadd : spBase.toNat + off + (2 ^ 64 - 48) = 2 ^ 64 + (spBase.toNat + (off - 48)) := by omega
  rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem sp_add48_eq (spBase : BitVec 64) (off : Nat) (hge : 48 ≤ off) (_hcan : spBase.toNat + off < la48UserLimit) :
    spBase + BitVec.ofNat 64 (off - 48) + ((BitVec.signExtend 64 (6#7 : BitVec 7)) <<< 3) =
      spBase + BitVec.ofNat 64 off := by
  have hp48 : ((BitVec.signExtend 64 (6#7 : BitVec 7)) <<< 3) = 48#64 := by decide
  rw [hp48, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1
  exact congrArg (BitVec.ofNat 64) (by omega)

/-- **Internal `callImm` Depth-Exceeded Trap Theorem (`emitCallImm_depthExceeded_lnsym_sound`):**
When `vm.frames.size = 63` (`vm.frames.size + 1 ≥ 64`), unmodified `LNSym` `run 2 s` traps directly to
`depthTrapAddr` (`.callDepthExceeded`) without modifying ANY guest register, call frame, or memory byte! -/
theorem emitCallImm_depthExceeded_lnsym_sound
    (arena : NativeArena) (pcToAddr : Nat → BitVec 64) (rootLr : BitVec 64)
    (vm : Sbpf.VmState) (s : ArmState) (base : BitVec 64) (words : List (BitVec 32))
    (ver : Sbpf.Version) (depthTrapRel19 : BitVec 19) (tgtRel26 : BitVec 26)
    (hdepth : vm.frames.size = 63)
    (hreg : Arm64RegRel vm s)
    (hmap : GuestMemMapped arena vm.mem s)
    (hctx : CtxMetadataLoaded arena s)
    (hcs : CallStackSynced arena pcToAddr rootLr vm.frames s)
    (hprogAll : ProgramLoadedAt s arena.codeBase words)
    (hpc : r .PC s = base)
    (hprog : ProgramLoadedAt s base (emitCallImmWords ver depthTrapRel19 tgtRel26)) :
    let trapAddr := (base + 4#64) + BitVec.signExtend 64 (depthTrapRel19 ++ 0b00#2)
    let s' := run 2 s
    s'.mem = s.mem ∧
    Arm64RegRel vm s' ∧
    r (.GPR xCu) s' = r (.GPR xCu) s ∧
    GuestMemMapped arena vm.mem s' ∧
    CtxMetadataLoaded arena s' ∧
    CallStackSynced arena pcToAddr rootLr vm.frames s' ∧
    ProgramLoadedAt s' arena.codeBase words ∧
    r .PC s' = trapAddr := by
  intro trapAddr s'
  have hpre : ProgramLoadedAt s base
      [ encodeCmpImm64 xCallDepth 63#12,
        encodeBcond Cond.hs depthTrapRel19,
        encodeStp64Pre (sbpfGpr 6) (sbpfGpr 7) 31#5 (BitVec.ofInt 7 (-6)),
        encodeStp64Signed (sbpfGpr 8) (sbpfGpr 9) 31#5 2#7,
        encodeStp64Signed (sbpfGpr 10) 30#5 31#5 4#7,
        encodeAddImm64 xCallDepth xCallDepth 1#12 0#1 ] :=
    hprog.append_left.append_left
  have hf0 : fetch_inst base s = some (encodeCmpImm64 xCallDepth 63#12) := by
    simpa using hpre.fetch_at 0 (by simp)
  have hcd63 : r (.GPR xCallDepth) s = 63#64 := by rw [hcs.2.2.2.1, hdepth]
  have hs1 : stepi s = write_pstate (AddWithCarry 63#64 (~~~(BitVec.zeroExtend 64 63#12)) 1#1).snd (w .PC (base + 4#64) s) := by
    rw [stepi_encodeCmpImm64 s base xCallDepth 63#12 hreg.1 hpc hf0, hcd63]
  let s1 := stepi s
  have h1_err : r .ERR s1 = .None := by
    change r .ERR (stepi s) = _; rw [hs1, r_write_pstate_other _ _ _ (by decide) (by decide) (by decide) (by decide), r_of_w_different (by decide)]; exact hreg.1
  have h1_pc : r .PC s1 = base + 4#64 := by
    change r .PC (stepi s) = _; rw [hs1, r_write_pstate_other _ _ _ (by decide) (by decide) (by decide) (by decide), r_of_w_same]
  have h1_c : r (.FLAG .C) s1 = 1#1 := by
    change r (.FLAG .C) (stepi s) = _
    rw [hs1, r_flag_c_write_pstate, addWithCarry_sub_c_iff]
    decide
  have hf1 : fetch_inst (base + 4#64) s1 = some (encodeBcond Cond.hs depthTrapRel19) := by
    rw [fetch_inst_from_program, show s1.program = s.program by change (stepi s).program = _; rw [hs1, program_write_pstate, w_program],
        ← fetch_inst_from_program]
    simpa using hpre.fetch_at 1 (by simp)
  have hs2 : stepi s1 = w .PC trapAddr s1 := by
    rw [stepi_encodeBhs s1 (base + 4#64) depthTrapRel19 h1_err h1_pc hf1, h1_c]
    simp only [↓reduceIte]
    rfl
  have hs'_eq : s' = w .PC trapAddr s1 := hs2
  have hfr : ScratchFramePreserved s s' := by
    have hfr1 : ScratchFramePreserved s s1 :=
      ⟨h1_err, by change (stepi s).mem = _; rw [hs1, mem_write_pstate, ArmState.mem_w_eq_mem],
       by change (stepi s).program = _; rw [hs1, program_write_pstate, w_program],
       fun fld hpc' _ _ _ hn hz hc hv => by
         change r fld (stepi s) = _; rw [hs1, r_write_pstate_other _ _ _ hn hz hc hv, r_of_w_different hpc']⟩
    exact hfr1.trans ⟨by change r .ERR (stepi s1) = _; rw [hs2, r_of_w_different (by decide)]; exact h1_err,
                      by change (stepi s1).mem = _; rw [hs2, ArmState.mem_w_eq_mem],
                      by change (stepi s1).program = _; rw [hs2, w_program],
                      fun fld hpc' _ _ _ _ _ _ _ => by change r fld (stepi s1) = _; rw [hs2, r_of_w_different hpc']⟩
  refine ⟨hfr.2.1, hfr.preserves_regRel hreg,
          hfr.2.2.2 (.GPR xCu) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hfr.preserves_guestMem hmap, hfr.preserves_ctx hctx, ?_, hfr.preserves_prog hprogAll,
          by rw [hs'_eq, r_of_w_same]⟩
  obtain ⟨hsz, hspSz, hal, hcdEq, hspEq, hchk, hlrEq, hframes⟩ := hcs
  have hrm : ∀ a, read_mem_bytes 8 a s' = read_mem_bytes 8 a s := fun a => by
    rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.State.read_mem_bytes_eq_mem_read_bytes, hfr.2.1]
  refine ⟨hsz, hspSz, hal,
    (hfr.2.2.2 (.GPR xCallDepth) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcdEq,
    (hfr.2.2.2 (.GPR 31#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hspEq,
    by unfold CheckSPAlignment read_gpr at hchk ⊢; rw [hfr.2.2.2 (.GPR 31#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hchk,
    (hfr.2.2.2 (.GPR 30#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hlrEq,
    fun k hk => ?_⟩
  obtain ⟨r6, r7, r8, r9, r10, lr⟩ := hframes k hk
  exact ⟨(hrm _).trans r6, (hrm _).trans r7, (hrm _).trans r8, (hrm _).trans r9, (hrm _).trans r10, (hrm _).trans lr⟩

/-- **Internal `callImm` Frame-Push Simulation Theorem (`emitCallImm_push_lnsym_sound`):**
Universally (`∀ arena vm ver s ...`) proves that whenever `vm.frames.size < 63`, executing
`emitCallImmWords` under **100% unmodified `LNSym` `Arm.run`** pushes the exact 48-byte `CallFrame`
`(r6, r7, r8, r9, r10, outerLr)` onto `arena.hostSpSpan`, increments `xCallDepth`, applies the exact
version-dependent `r10` stack bump (`0` / `+8192` / `+4096`), sets `x30 := pcToAddr nextPc`, jumps
to `pcToAddr tgt`, and preserves `Arm64RegRel`, `GuestMemMapped`, `CtxMetadataLoaded`,
`CallStackSynced`, and `ProgramLoadedAt`! -/
theorem emitCallImm_push_lnsym_sound
    (arena : NativeArena) (pcToAddr : Nat → BitVec 64) (rootLr : BitVec 64)
    (vm : Sbpf.VmState) (s : ArmState) (base : BitVec 64) (words : List (BitVec 32))
    (ver : Sbpf.Version) (depthTrapRel19 : BitVec 19) (tgtRel26 : BitVec 26)
    (tgt nextPc : Nat)
    (hdisj : NativeArenaDisjoint arena)
    (hdepth : vm.frames.size < 63)
    (hreg : Arm64RegRel vm s)
    (hmap : GuestMemMapped arena vm.mem s)
    (hctx : CtxMetadataLoaded arena s)
    (hcs : CallStackSynced arena pcToAddr rootLr vm.frames s)
    (hprogAll : ProgramLoadedAt s arena.codeBase words)
    (hpc : r .PC s = base)
    (hprog : ProgramLoadedAt s base (emitCallImmWords ver depthTrapRel19 tgtRel26))
    (hret : base + BitVec.ofNat 64 (4 * (emitCallImmWords ver depthTrapRel19 tgtRel26).length) = pcToAddr nextPc)
    (htgt : (base + BitVec.ofNat 64 (4 * (6 + (emitCallBumpWords ver).length))) +
              BitVec.signExtend 64 (tgtRel26 ++ 0b00#2) = pcToAddr tgt) :
    let newFrame : Sbpf.CallFrame := {
      savedR6  := vm.getReg 6
      savedR7  := vm.getReg 7
      savedR8  := vm.getReg 8
      savedR9  := vm.getReg 9
      savedR10 := vm.getReg 10
      returnPc := nextPc
    }
    let vm' : Sbpf.VmState := { vm.setReg 10 (vm.getReg 10 + callImmStackBump ver) with
                                frames := vm.frames.push newFrame, pc := tgt }
    let steps := (emitCallImmWords ver depthTrapRel19 tgtRel26).length
    let s' := run steps s
    Arm64RegRel vm' s' ∧
    r (.GPR xCu) s' = r (.GPR xCu) s ∧
    GuestMemMapped arena vm'.mem s' ∧
    CtxMetadataLoaded arena s' ∧
    CallStackSynced arena pcToAddr rootLr vm'.frames s' ∧
    ProgramLoadedAt s' arena.codeBase words ∧
    s'.program = s.program ∧
    r .PC s' = pcToAddr tgt := by
  intro newFrame vm' steps s'
  obtain ⟨hsz, hspSz, halTop, hcdEq, hspEq, hchk, hlrEq, hframes⟩ := hcs
  have hcanSp := hdisj.hostSp_canonical
  have hcanSpNat : arena.spBase.toNat + arena.spSize < la48UserLimit := hcanSp
  have hpre : ProgramLoadedAt s base
      [ encodeCmpImm64 xCallDepth 63#12,
        encodeBcond Cond.hs depthTrapRel19,
        encodeStp64Pre (sbpfGpr 6) (sbpfGpr 7) 31#5 (BitVec.ofInt 7 (-6)),
        encodeStp64Signed (sbpfGpr 8) (sbpfGpr 9) 31#5 2#7,
        encodeStp64Signed (sbpfGpr 10) 30#5 31#5 4#7,
        encodeAddImm64 xCallDepth xCallDepth 1#12 0#1 ] :=
    hprog.append_left.append_left
  -- Step 0: CMP xCallDepth, #63
  have hf0 : fetch_inst base s = some (encodeCmpImm64 xCallDepth 63#12) := by
    simpa using hpre.fetch_at 0 (by simp)
  have hs1 : stepi s = write_pstate (AddWithCarry (BitVec.ofNat 64 vm.frames.size) (~~~(BitVec.zeroExtend 64 63#12)) 1#1).snd
      (w .PC (base + 4#64) s) := by
    rw [stepi_encodeCmpImm64 s base xCallDepth 63#12 hreg.1 hpc hf0, hcdEq]
  let s1 := stepi s
  have h1_err : r .ERR s1 = .None := by
    change r .ERR (stepi s) = _; rw [hs1, r_write_pstate_other _ _ _ (by decide) (by decide) (by decide) (by decide), r_of_w_different (by decide)]; exact hreg.1
  have h1_pc : r .PC s1 = base + 4#64 := by
    change r .PC (stepi s) = _; rw [hs1, r_write_pstate_other _ _ _ (by decide) (by decide) (by decide) (by decide), r_of_w_same]
  have h1_nc : r (.FLAG .C) s1 ≠ 1#1 := by
    change r (.FLAG .C) (stepi s) ≠ 1#1
    rw [hs1, r_flag_c_write_pstate]
    intro h1
    have hle := BitVec.le_def.mp ((addWithCarry_sub_c_iff _ _).mp h1)
    have h63 : (BitVec.zeroExtend 64 63#12).toNat = 63 := by decide
    rw [h63, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hle
    omega
  have h1_prog : s1.program = s.program := by change (stepi s).program = _; rw [hs1, program_write_pstate, w_program]
  -- Step 1: B.HS (not taken)
  have hf1 : fetch_inst (base + 4#64) s1 = some (encodeBcond Cond.hs depthTrapRel19) := by
    rw [fetch_inst_from_program, h1_prog, ← fetch_inst_from_program]; simpa using hpre.fetch_at 1 (by simp)
  have hs2 : stepi s1 = w .PC (base + 8#64) s1 := by
    rw [stepi_encodeBhs s1 (base + 4#64) depthTrapRel19 h1_err h1_pc hf1]
    have hfc : ¬ (r (.FLAG .C) s1 = 1#1) := h1_nc
    simp only [hfc, ↓reduceIte, bv64_add_assoc_const]; rfl
  let s2 := stepi s1
  have h1_fr : ScratchFramePreserved s s1 :=
    ⟨h1_err, by change (stepi s).mem = _; rw [hs1, mem_write_pstate, ArmState.mem_w_eq_mem], h1_prog,
     fun fld hpc' _ _ _ hn hz hc hv => by change r fld (stepi s) = _; rw [hs1, r_write_pstate_other _ _ _ hn hz hc hv, r_of_w_different hpc']⟩
  have h2_fr : ScratchFramePreserved s s2 :=
    h1_fr.trans ⟨by change r .ERR (stepi s1) = _; rw [hs2, r_of_w_different (by decide)]; exact h1_err,
                 by change (stepi s1).mem = _; rw [hs2, ArmState.mem_w_eq_mem],
                 by change (stepi s1).program = _; rw [hs2, w_program],
                 fun fld hpc' _ _ _ _ _ _ _ => by change r fld (stepi s1) = _; rw [hs2, r_of_w_different hpc']⟩
  have h2_pc : r .PC s2 = base + 8#64 := by change r .PC (stepi s1) = _; rw [hs2, r_of_w_same]
  have h2_sp : r (.GPR 31#5) s2 = arena.spBase + BitVec.ofNat 64 (arena.spSize - 48 * vm.frames.size) :=
    (h2_fr.2.2.2 (.GPR 31#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hspEq
  have h2_chk : CheckSPAlignment s2 := by
    unfold CheckSPAlignment read_gpr at hchk ⊢
    rw [h2_fr.2.2.2 (.GPR 31#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hchk
  have h2_reg : Arm64RegRel vm s2 := h2_fr.preserves_regRel hreg
  have h2_r6 : r (.GPR (sbpfGpr 6)) s2 = (vm.getReg 6).toBitVec := arm64RegRel_read h2_reg (reg := 6) (by decide)
  have h2_r7 : r (.GPR (sbpfGpr 7)) s2 = (vm.getReg 7).toBitVec := arm64RegRel_read h2_reg (reg := 7) (by decide)
  have h2_r8 : r (.GPR (sbpfGpr 8)) s2 = (vm.getReg 8).toBitVec := arm64RegRel_read h2_reg (reg := 8) (by decide)
  have h2_r9 : r (.GPR (sbpfGpr 9)) s2 = (vm.getReg 9).toBitVec := arm64RegRel_read h2_reg (reg := 9) (by decide)
  have h2_r10 : r (.GPR (sbpfGpr 10)) s2 = (vm.getReg 10).toBitVec := arm64RegRel_read h2_reg (reg := 10) (by decide)
  have h2_lr : r (.GPR 30#5) s2 = expectedOuterLr pcToAddr rootLr vm.frames vm.frames.size :=
    (h2_fr.2.2.2 (.GPR 30#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hlrEq
  have h2_cd : r (.GPR xCallDepth) s2 = BitVec.ofNat 64 vm.frames.size :=
    (h2_fr.2.2.2 (.GPR xCallDepth) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcdEq
  have h2_cu : r (.GPR xCu) s2 = r (.GPR xCu) s :=
    h2_fr.2.2.2 (.GPR xCu) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Frame offset arithmetic
  let fbOff := callFrameBaseOff arena vm.frames.size
  let fb := arena.spBase + BitVec.ofNat 64 fbOff
  have hfb_eq : arena.spSize - 48 * vm.frames.size - 48 = fbOff := by unfold fbOff callFrameBaseOff; omega
  have hnewSp_eq : r (.GPR 31#5) s2 + ((BitVec.signExtend 64 (BitVec.ofInt 7 (-6))) <<< 3) = fb := by
    rw [h2_sp, sp_sub48_eq arena.spBase (arena.spSize - 48 * vm.frames.size) (by omega) (by omega), hfb_eq]
  have hcanSp47 : arena.spBase.toNat + arena.spSize < 2 ^ 47 := hcanSpNat
  have hfb_le : fbOff + 48 ≤ arena.spSize := by dsimp only [fbOff, callFrameBaseOff]; omega
  have hfb_nowrap : fb.toNat + 48 ≤ 2 ^ 64 := by
    have hfbNat : fb.toNat = arena.spBase.toNat + fbOff := by
      dsimp only [fb]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  -- Step 2: STP r6, r7, [SP, #-48]!
  have hf2 : fetch_inst (base + 8#64) s2 = some (encodeStp64Pre (sbpfGpr 6) (sbpfGpr 7) 31#5 (BitVec.ofInt 7 (-6))) := by
    rw [fetch_inst_from_program, h2_fr.2.2.1, ← fetch_inst_from_program]; simpa using hpre.fetch_at 2 (by simp)
  have hs3 : stepi s2 = w .PC (base + 12#64) (w (.GPR 31#5) fb
      (write_mem_bytes 16 fb (((vm.getReg 7).toBitVec ++ (vm.getReg 6).toBitVec).cast (by decide)) s2)) := by
    rw [stepi_encodeStp64Pre_sp s2 (base + 8#64) (sbpfGpr 6) (sbpfGpr 7) (BitVec.ofInt 7 (-6))
          (by decide) (by decide) h2_chk h2_fr.1 h2_pc hf2,
        hnewSp_eq, h2_r6, h2_r7, bv64_add_assoc_const]; rfl
  let s3 := stepi s2
  have h3_err : r .ERR s3 = .None := by
    change r .ERR (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_different (by decide), r_of_write_mem_bytes]; exact h2_fr.1
  have h3_pc : r .PC s3 = base + 12#64 := by change r .PC (stepi s2) = _; rw [hs3, r_of_w_same]
  have h3_sp : r (.GPR 31#5) s3 = fb := by change r (.GPR 31#5) (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_same]
  have h3_chk : CheckSPAlignment s3 := by
    unfold CheckSPAlignment read_gpr at h2_chk ⊢
    simp only [BitVec.setWidth_eq] at h2_chk ⊢
    rw [h3_sp, ← hnewSp_eq, show ((BitVec.signExtend 64 (BitVec.ofInt 7 (-6))) <<< 3) = BitVec.ofInt 64 (16 * (-3)) by decide]
    exact aligned4_add_mul16 (r (.GPR 31#5) s2) (-3) h2_chk
  have h3_prog : s3.program = s.program := by
    change (stepi s2).program = _; rw [hs3, w_program, w_program, write_mem_bytes_program]; exact h2_fr.2.2.1
  have ⟨h3_map, h3_ctx, h3_pAll⟩ := write_hostSp_preserves_guest_ctx_prog arena vm.mem s2 words fbOff 16
    (((vm.getReg 7).toBitVec ++ (vm.getReg 6).toBitVec).cast (by decide)) hdisj
    (h2_fr.preserves_guestMem hmap) (h2_fr.preserves_ctx hctx) (h2_fr.preserves_prog hprogAll) (by unfold fbOff callFrameBaseOff; omega)
  -- Step 3: STP r8, r9, [SP, #16]
  have hf3 : fetch_inst (base + 12#64) s3 = some (encodeStp64Signed (sbpfGpr 8) (sbpfGpr 9) 31#5 2#7) := by
    rw [fetch_inst_from_program, h3_prog, ← fetch_inst_from_program]; simpa using hpre.fetch_at 3 (by simp)
  have h3_r8 : r (.GPR (sbpfGpr 8)) s3 = (vm.getReg 8).toBitVec := by
    change r (.GPR (sbpfGpr 8)) (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_different (by decide), r_of_write_mem_bytes]; exact h2_r8
  have h3_r9 : r (.GPR (sbpfGpr 9)) s3 = (vm.getReg 9).toBitVec := by
    change r (.GPR (sbpfGpr 9)) (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_different (by decide), r_of_write_mem_bytes]; exact h2_r9
  have hfb16 : fb + ((BitVec.signExtend 64 (2#7 : BitVec 7)) <<< 3) = arena.spBase + BitVec.ofNat 64 (fbOff + 16) := by
    rw [show ((BitVec.signExtend 64 (2#7 : BitVec 7)) <<< 3) = 16#64 by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs4 : stepi s3 = w .PC (base + 16#64)
      (write_mem_bytes 16 (arena.spBase + BitVec.ofNat 64 (fbOff + 16))
        (((vm.getReg 9).toBitVec ++ (vm.getReg 8).toBitVec).cast (by decide)) s3) := by
    rw [stepi_encodeStp64Signed s3 (base + 12#64) (sbpfGpr 8) (sbpfGpr 9) 31#5 2#7
          (by decide) (by decide) (fun _ => h3_chk) h3_err h3_pc hf3,
        h3_sp, hfb16, h3_r8, h3_r9, bv64_add_assoc_const]; rfl
  let s4 := stepi s3
  have h4_err : r .ERR s4 = .None := by
    change r .ERR (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_write_mem_bytes]; exact h3_err
  have h4_pc : r .PC s4 = base + 16#64 := by change r .PC (stepi s3) = _; rw [hs4, r_of_w_same]
  have h4_sp : r (.GPR 31#5) s4 = fb := by change r (.GPR 31#5) (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_write_mem_bytes]; exact h3_sp
  have h4_chk : CheckSPAlignment s4 := by
    unfold CheckSPAlignment read_gpr at h3_chk ⊢
    rw [h4_sp, ← h3_sp]; exact h3_chk
  have h4_prog : s4.program = s.program := by
    change (stepi s3).program = _; rw [hs4, w_program, write_mem_bytes_program]; exact h3_prog
  -- Step 4: STP r10, x30, [SP, #32]
  have hf4 : fetch_inst (base + 16#64) s4 = some (encodeStp64Signed (sbpfGpr 10) 30#5 31#5 4#7) := by
    rw [fetch_inst_from_program, h4_prog, ← fetch_inst_from_program]; simpa using hpre.fetch_at 4 (by simp)
  have h4_r10 : r (.GPR (sbpfGpr 10)) s4 = (vm.getReg 10).toBitVec := by
    change r (.GPR (sbpfGpr 10)) (stepi s3) = _
    rw [hs4, r_of_w_different (by decide), r_of_write_mem_bytes]
    change r (.GPR (sbpfGpr 10)) (stepi s2) = _
    rw [hs3, r_of_w_different (by decide), r_of_w_different (by decide), r_of_write_mem_bytes]; exact h2_r10
  have h4_lr : r (.GPR 30#5) s4 = expectedOuterLr pcToAddr rootLr vm.frames vm.frames.size := by
    change r (.GPR 30#5) (stepi s3) = _
    rw [hs4, r_of_w_different (by decide), r_of_write_mem_bytes]
    change r (.GPR 30#5) (stepi s2) = _
    rw [hs3, r_of_w_different (by decide), r_of_w_different (by decide), r_of_write_mem_bytes]; exact h2_lr
  have hfb32 : fb + ((BitVec.signExtend 64 (4#7 : BitVec 7)) <<< 3) = arena.spBase + BitVec.ofNat 64 (fbOff + 32) := by
    rw [show ((BitVec.signExtend 64 (4#7 : BitVec 7)) <<< 3) = 32#64 by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs5 : stepi s4 = w .PC (base + 20#64)
      (write_mem_bytes 16 (arena.spBase + BitVec.ofNat 64 (fbOff + 32))
        ((expectedOuterLr pcToAddr rootLr vm.frames vm.frames.size ++ (vm.getReg 10).toBitVec).cast (by decide)) s4) := by
    rw [stepi_encodeStp64Signed s4 (base + 16#64) (sbpfGpr 10) 30#5 31#5 4#7
          (by decide) (by decide) (fun _ => h4_chk) h4_err h4_pc hf4,
        h4_sp, hfb32, h4_r10, h4_lr, bv64_add_assoc_const]; rfl
  let s5 := stepi s4
  have h5_err : r .ERR s5 = .None := by
    change r .ERR (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_write_mem_bytes]; exact h4_err
  have h5_pc : r .PC s5 = base + 20#64 := by change r .PC (stepi s4) = _; rw [hs5, r_of_w_same]
  have h5_sp : r (.GPR 31#5) s5 = fb := by change r (.GPR 31#5) (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_write_mem_bytes]; exact h4_sp
  have h5_chk : CheckSPAlignment s5 := by unfold CheckSPAlignment read_gpr at h4_chk ⊢; rw [h5_sp, ← h4_sp]; exact h4_chk
  have h5_prog : s5.program = s.program := by change (stepi s4).program = _; rw [hs5, w_program, write_mem_bytes_program]; exact h4_prog
  -- Verify all 3 pairs of the new frame + all older frames in `s5`!
  have h5_reg : Arm64RegRel vm s5 := by
    refine ⟨h5_err, hreg.2.1, fun reg => ?_⟩
    change r (.GPR (sbpfGpr reg.val)) (stepi s4) = _
    rw [hs5, r_of_w_different (by simp), r_of_write_mem_bytes]
    change r (.GPR (sbpfGpr reg.val)) (stepi s3) = _
    rw [hs4, r_of_w_different (by simp), r_of_write_mem_bytes]
    change r (.GPR (sbpfGpr reg.val)) (stepi s2) = _
    rw [hs3, r_of_w_different (by simp), r_of_w_different (fun h => sbpfGpr_ne_31 reg.isLt (StateField.GPR.inj h)), r_of_write_mem_bytes]
    exact h2_reg.2.2 reg
  have h5_cd : r (.GPR xCallDepth) s5 = BitVec.ofNat 64 vm.frames.size := by
    change r (.GPR xCallDepth) (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_write_mem_bytes]
    change r (.GPR xCallDepth) (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_write_mem_bytes]
    change r (.GPR xCallDepth) (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_different (by decide), r_of_write_mem_bytes]
    exact h2_cd
  have h5_cu : r (.GPR xCu) s5 = r (.GPR xCu) s := by
    change r (.GPR xCu) (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_write_mem_bytes]
    change r (.GPR xCu) (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_write_mem_bytes]
    change r (.GPR xCu) (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_different (by decide), r_of_write_mem_bytes]
    exact h2_cu
  have ⟨h4_map, h4_ctx, h4_pAll⟩ := write_hostSp_preserves_guest_ctx_prog arena vm.mem s3 words (fbOff + 16) 16
    (((vm.getReg 9).toBitVec ++ (vm.getReg 8).toBitVec).cast (by decide)) hdisj
    (by change GuestMemMapped arena vm.mem (stepi s2); rw [hs3]; exact (h3_map.of_w _ _).of_w _ _)
    (by change CtxMetadataLoaded arena (stepi s2); rw [hs3]; exact (h3_ctx.of_w (by decide)).of_w (by decide))
    (by change ProgramLoadedAt (stepi s2) _ _; rw [hs3]; exact programLoadedAt_w (programLoadedAt_w h3_pAll))
    (by unfold fbOff callFrameBaseOff; omega)
  have ⟨h5_map', h5_ctx', h5_pAll'⟩ := write_hostSp_preserves_guest_ctx_prog arena vm.mem s4 words (fbOff + 32) 16
    ((expectedOuterLr pcToAddr rootLr vm.frames vm.frames.size ++ (vm.getReg 10).toBitVec).cast (by decide)) hdisj
    (by change GuestMemMapped arena vm.mem (stepi s3); rw [hs4]; exact h4_map.of_w _ _)
    (by change CtxMetadataLoaded arena (stepi s3); rw [hs4]; exact h4_ctx.of_w (by decide))
    (by change ProgramLoadedAt (stepi s3) _ _; rw [hs4]; exact programLoadedAt_w h4_pAll)
    (by unfold fbOff callFrameBaseOff; omega)
  have h5_map : GuestMemMapped arena vm.mem s5 := by change GuestMemMapped arena vm.mem (stepi s4); rw [hs5]; exact h5_map'.of_w _ _
  have h5_ctx : CtxMetadataLoaded arena s5 := by change CtxMetadataLoaded arena (stepi s4); rw [hs5]; exact h5_ctx'.of_w (by decide)
  have h5_pAll : ProgramLoadedAt s5 arena.codeBase words := by change ProgramLoadedAt (stepi s4) _ _; rw [hs5]; exact programLoadedAt_w h5_pAll'
  -- Saved-frame memory invariant in `s5` for all `k < vm'.frames.size`:
  have h5_frames : ∀ (k : Nat) (hk : k < (vm.frames.push newFrame).size),
      let kfb := arena.spBase + BitVec.ofNat 64 (callFrameBaseOff arena k)
      read_mem_bytes 8 kfb s5 = (vm.frames.push newFrame)[k].savedR6.toBitVec ∧
      read_mem_bytes 8 (kfb + 8#64) s5 = (vm.frames.push newFrame)[k].savedR7.toBitVec ∧
      read_mem_bytes 8 (kfb + 16#64) s5 = (vm.frames.push newFrame)[k].savedR8.toBitVec ∧
      read_mem_bytes 8 (kfb + 24#64) s5 = (vm.frames.push newFrame)[k].savedR9.toBitVec ∧
      read_mem_bytes 8 (kfb + 32#64) s5 = (vm.frames.push newFrame)[k].savedR10.toBitVec ∧
      read_mem_bytes 8 (kfb + 40#64) s5 = expectedOuterLr pcToAddr rootLr (vm.frames.push newFrame) k := by
    intro k hk
    have hszP : (vm.frames.push newFrame).size = vm.frames.size + 1 := by simp
    have houter_push : expectedOuterLr pcToAddr rootLr (vm.frames.push newFrame) k =
        expectedOuterLr pcToAddr rootLr vm.frames k := by
      unfold expectedOuterLr
      by_cases h0 : 0 < k
      · have hle1 : k ≤ (vm.frames.push newFrame).size := by omega
        have hle2 : k ≤ vm.frames.size := by omega
        simp only [h0, hle1, hle2, _root_.and_self, ↓reduceDIte]
        rw [Array.getElem_push_lt (by omega)]
      · simp [h0]
    rw [houter_push]
    have haddK : ∀ d : Nat, arena.spBase + BitVec.ofNat 64 (callFrameBaseOff arena k) + BitVec.ofNat 64 d =
        arena.spBase + BitVec.ofNat 64 (callFrameBaseOff arena k + d) := fun d => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    by_cases hlt : k < vm.frames.size
    · -- Old frame `k < vm.frames.size`: strictly above `[fbOff, fbOff + 48)`!
      rw [Array.getElem_push_lt hlt]
      have hfb_le_sp : fbOff + 48 ≤ arena.spSize := by unfold fbOff callFrameBaseOff; omega
      have hdisj_old : ∀ (rOff : Nat), fbOff + 48 ≤ rOff → rOff + 8 ≤ arena.spSize →
          read_mem_bytes 8 (arena.spBase + BitVec.ofNat 64 rOff) s5 =
          read_mem_bytes 8 (arena.spBase + BitVec.ofNat 64 rOff) s := by
        intro rOff hge hr
        change read_mem_bytes 8 _ (stepi s4) = _
        rw [hs5, read_mem_bytes_of_w,
            read_mem_bytes_of_write_hostSp_disjoint arena s4 (fbOff + 32) 16 rOff 8 _ hcanSp (by omega) hr (Or.inl (by omega))]
        change read_mem_bytes 8 _ (stepi s3) = _
        rw [hs4, read_mem_bytes_of_w,
            read_mem_bytes_of_write_hostSp_disjoint arena s3 (fbOff + 16) 16 rOff 8 _ hcanSp (by omega) hr (Or.inl (by omega))]
        change read_mem_bytes 8 _ (stepi s2) = _
        rw [hs3, read_mem_bytes_of_w, read_mem_bytes_of_w,
            read_mem_bytes_of_write_hostSp_disjoint arena s2 fbOff 16 rOff 8 _ hcanSp (by omega) hr (Or.inl (by omega))]
        rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, h2_fr.2.1, ← Memory.State.read_mem_bytes_eq_mem_read_bytes]
      have hgeK : fbOff + 48 ≤ callFrameBaseOff arena k := by unfold fbOff callFrameBaseOff; omega
      have hleK : callFrameBaseOff arena k + 48 ≤ arena.spSize := by unfold callFrameBaseOff; omega
      obtain ⟨r6, r7, r8, r9, r10, lr⟩ := hframes k hlt
      refine ⟨(hdisj_old _ (by omega) (by omega)).trans r6, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, haddK 8, hdisj_old _ (by omega) (by omega), ← haddK 8]; exact r7
      · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, haddK 16, hdisj_old _ (by omega) (by omega), ← haddK 16]; exact r8
      · rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, haddK 24, hdisj_old _ (by omega) (by omega), ← haddK 24]; exact r9
      · rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, haddK 32, hdisj_old _ (by omega) (by omega), ← haddK 32]; exact r10
      · rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, haddK 40, hdisj_old _ (by omega) (by omega), ← haddK 40]; exact lr
    · -- New top frame `k = vm.frames.size`: written by our 3 `STP`s!
      have heqK : k = vm.frames.size := by omega
      subst heqK
      rw [Array.getElem_push_eq]
      have hpair1 := read_mem_bytes_16_write_pair s2 fb (vm.getReg 6).toBitVec (vm.getReg 7).toBitVec (by omega)
      have hfb16_nw : (arena.spBase + BitVec.ofNat 64 (fbOff + 16)).toNat + 16 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hpair2 := read_mem_bytes_16_write_pair s3 (arena.spBase + BitVec.ofNat 64 (fbOff + 16))
        (vm.getReg 8).toBitVec (vm.getReg 9).toBitVec hfb16_nw
      have hfb32_nw : (arena.spBase + BitVec.ofNat 64 (fbOff + 32)).toNat + 16 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hpair3 := read_mem_bytes_16_write_pair s4 (arena.spBase + BitVec.ofNat 64 (fbOff + 32))
        (vm.getReg 10).toBitVec (expectedOuterLr pcToAddr rootLr vm.frames vm.frames.size) hfb32_nw
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- +0: savedR6
        change read_mem_bytes 8 fb (stepi s4) = _
        rw [hs5, read_mem_bytes_of_w,
            read_mem_bytes_of_write_hostSp_disjoint arena s4 (fbOff + 32) 16 fbOff 8 _ hcanSp (by omega) (by omega) (Or.inr (by omega))]
        change read_mem_bytes 8 fb (stepi s3) = _
        rw [hs4, read_mem_bytes_of_w,
            read_mem_bytes_of_write_hostSp_disjoint arena s3 (fbOff + 16) 16 fbOff 8 _ hcanSp (by omega) (by omega) (Or.inr (by omega))]
        change read_mem_bytes 8 fb (stepi s2) = _
        rw [hs3, read_mem_bytes_of_w, read_mem_bytes_of_w]; exact hpair1.1
      · -- +8: savedR7
        change read_mem_bytes 8 (fb + 8#64) (stepi s4) = _
        rw [show fb + 8#64 = arena.spBase + BitVec.ofNat 64 (fbOff + 8) from haddK 8, hs5, read_mem_bytes_of_w,
            read_mem_bytes_of_write_hostSp_disjoint arena s4 (fbOff + 32) 16 (fbOff + 8) 8 _ hcanSp (by omega) (by omega) (Or.inr (by omega))]
        change read_mem_bytes 8 _ (stepi s3) = _
        rw [hs4, read_mem_bytes_of_w,
            read_mem_bytes_of_write_hostSp_disjoint arena s3 (fbOff + 16) 16 (fbOff + 8) 8 _ hcanSp (by omega) (by omega) (Or.inr (by omega))]
        change read_mem_bytes 8 _ (stepi s2) = _
        rw [hs3, read_mem_bytes_of_w, read_mem_bytes_of_w, ← haddK 8]; exact hpair1.2
      · -- +16: savedR8
        change read_mem_bytes 8 (fb + 16#64) (stepi s4) = _
        rw [show fb + 16#64 = arena.spBase + BitVec.ofNat 64 (fbOff + 16) from haddK 16, hs5, read_mem_bytes_of_w,
            read_mem_bytes_of_write_hostSp_disjoint arena s4 (fbOff + 32) 16 (fbOff + 16) 8 _ hcanSp (by omega) (by omega) (Or.inr (by omega))]
        change read_mem_bytes 8 _ (stepi s3) = _
        rw [hs4, read_mem_bytes_of_w]; exact hpair2.1
      · -- +24: savedR9
        change read_mem_bytes 8 (fb + 24#64) (stepi s4) = _
        rw [show fb + 24#64 = arena.spBase + BitVec.ofNat 64 (fbOff + 24) from haddK 24, hs5, read_mem_bytes_of_w,
            read_mem_bytes_of_write_hostSp_disjoint arena s4 (fbOff + 32) 16 (fbOff + 24) 8 _ hcanSp (by omega) (by omega) (Or.inr (by omega))]
        change read_mem_bytes 8 _ (stepi s3) = _
        rw [hs4, read_mem_bytes_of_w,
            show arena.spBase + BitVec.ofNat 64 (fbOff + 24) = arena.spBase + BitVec.ofNat 64 (fbOff + 16) + 8#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
        exact hpair2.2
      · -- +32: savedR10
        change read_mem_bytes 8 (fb + 32#64) (stepi s4) = _
        rw [show fb + 32#64 = arena.spBase + BitVec.ofNat 64 (fbOff + 32) from haddK 32, hs5, read_mem_bytes_of_w]
        exact hpair3.1
      · -- +40: outerLr
        change read_mem_bytes 8 (fb + 40#64) (stepi s4) = _
        rw [show fb + 40#64 = arena.spBase + BitVec.ofNat 64 (fbOff + 32) + 8#64 by rw [haddK 40, BitVec.add_assoc, ← BitVec.ofNat_add],
            hs5, read_mem_bytes_of_w]
        exact hpair3.2
  -- Step 5: ADD xCallDepth, xCallDepth, #1
  have hf5 : fetch_inst (base + 20#64) s5 = some (encodeAddImm64 xCallDepth xCallDepth 1#12 0#1) := by
    rw [fetch_inst_from_program, h5_prog, ← fetch_inst_from_program]; simpa using hpre.fetch_at 5 (by simp)
  have hs6 : stepi s5 = w (.GPR xCallDepth) (BitVec.ofNat 64 (vm.frames.size + 1)) (w .PC (base + 24#64) s5) := by
    rw [stepi_encodeAddImm64Shift s5 (base + 20#64) xCallDepth xCallDepth 1#12 0#1 (by decide) h5_err h5_pc hf5]
    simp only [↓reduceIte, h5_cd, show BitVec.zeroExtend 64 1#12 = 1#64 by decide, bv64_add_assoc_const]
    rw [← BitVec.ofNat_add]; rfl
  let s6 := stepi s5
  have h6_err : r .ERR s6 = .None := by
    change r .ERR (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h5_err
  have h6_pc : r .PC s6 = base + 24#64 := by
    change r .PC (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_same]
  have h6_cd : r (.GPR xCallDepth) s6 = BitVec.ofNat 64 (vm.frames.size + 1) := by
    change r (.GPR xCallDepth) (stepi s5) = _; rw [hs6, r_of_w_same]
  have h6_sp : r (.GPR 31#5) s6 = fb := by
    change r (.GPR 31#5) (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h5_sp
  have h6_chk : CheckSPAlignment s6 := by unfold CheckSPAlignment read_gpr at h5_chk ⊢; rw [h6_sp, ← h5_sp]; exact h5_chk
  have h6_cu : r (.GPR xCu) s6 = r (.GPR xCu) s := by
    change r (.GPR xCu) (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h5_cu
  have h6_prog : s6.program = s.program := by change (stepi s5).program = _; rw [hs6, w_program, w_program]; exact h5_prog
  have h6_mem : s6.mem = s5.mem := by change (stepi s5).mem = _; rw [hs6, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]
  have h6_reg : Arm64RegRel vm s6 := by
    refine ⟨h6_err, hreg.2.1, fun reg => ?_⟩
    change r (.GPR (sbpfGpr reg.val)) (stepi s5) = _
    rw [hs6, r_of_w_different (fun h => sbpfGpr_ne_xCallDepth reg.isLt (StateField.GPR.inj h)), r_of_w_different (by simp)]
    exact h5_reg.2.2 reg
  have h6_map : GuestMemMapped arena vm.mem s6 := by change GuestMemMapped arena vm.mem (stepi s5); rw [hs6]; exact (h5_map.of_w _ _).of_w _ _
  have h6_ctx : CtxMetadataLoaded arena s6 := by change CtxMetadataLoaded arena (stepi s5); rw [hs6]; exact (h5_ctx.of_w (by decide)).of_w (by decide)
  have h6_pAll : ProgramLoadedAt s6 arena.codeBase words := by change ProgramLoadedAt (stepi s5) _ _; rw [hs6]; exact programLoadedAt_w (programLoadedAt_w h5_pAll)
  -- Helper finishing `BL` from state `sMid` right after `emitCallBumpWords ver`
  have finishBl : ∀ (sMid : ArmState) (blAddr : BitVec 64),
      r .ERR sMid = .None →
      r .PC sMid = blAddr →
      blAddr + 4#64 = pcToAddr nextPc →
      blAddr + BitVec.signExtend 64 (tgtRel26 ++ 0b00#2) = pcToAddr tgt →
      sMid.program = s.program →
      sMid.mem = s5.mem →
      fetch_inst blAddr sMid = some (encodeBl tgtRel26) →
      Arm64RegRel vm' sMid →
      r (.GPR xCu) sMid = r (.GPR xCu) s →
      r (.GPR xCallDepth) sMid = BitVec.ofNat 64 (vm.frames.size + 1) →
      r (.GPR 31#5) sMid = fb →
      CheckSPAlignment sMid →
      GuestMemMapped arena vm'.mem sMid →
      CtxMetadataLoaded arena sMid →
      ProgramLoadedAt sMid arena.codeBase words →
      let sEnd := stepi sMid
      Arm64RegRel vm' sEnd ∧
      r (.GPR xCu) sEnd = r (.GPR xCu) s ∧
      GuestMemMapped arena vm'.mem sEnd ∧
      CtxMetadataLoaded arena sEnd ∧
      CallStackSynced arena pcToAddr rootLr vm'.frames sEnd ∧
      ProgramLoadedAt sEnd arena.codeBase words ∧
      sEnd.program = s.program ∧
      r .PC sEnd = pcToAddr tgt := by
    intro sMid blAddr hmErr hmPc hRetBl hTgtBl hmProg hmMem hmFetch hmReg hmCu hmCd hmSp hmChk hmMap hmCtx hmPAll
    have hsBl : stepi sMid = w .PC (pcToAddr tgt) (w (.GPR 30#5) (pcToAddr nextPc) sMid) := by
      rw [stepi_encodeBl sMid blAddr tgtRel26 hmErr hmPc hmFetch, hTgtBl, hRetBl]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by change r .ERR (stepi sMid) = _; rw [hsBl, r_of_w_different (by decide), r_of_w_different (by decide)]; exact hmErr,
              hmReg.2.1, fun reg => ?_⟩
      change r (.GPR (sbpfGpr reg.val)) (stepi sMid) = _
      rw [hsBl, r_of_w_different (by simp), r_of_w_different (fun h => sbpfGpr_ne_30 reg.isLt (StateField.GPR.inj h))]
      exact hmReg.2.2 reg
    · change r (.GPR xCu) (stepi sMid) = _; rw [hsBl, r_of_w_different (by decide), r_of_w_different (by decide)]; exact hmCu
    · change GuestMemMapped arena vm'.mem (stepi sMid); rw [hsBl]; exact (hmMap.of_w _ _).of_w _ _
    · change CtxMetadataLoaded arena (stepi sMid); rw [hsBl]; exact (hmCtx.of_w (by decide)).of_w (by decide)
    · have hsz' : vm'.frames.size = vm.frames.size + 1 := by simp [vm']
      have hlr' : expectedOuterLr pcToAddr rootLr vm'.frames vm'.frames.size = pcToAddr nextPc := by
        unfold expectedOuterLr
        have hpos : 0 < vm'.frames.size ∧ vm'.frames.size ≤ vm'.frames.size := ⟨by omega, Nat.le_refl _⟩
        simp only [hpos, _root_.and_self, ↓reduceDIte]
        have htop : vm'.frames[vm'.frames.size - 1]'(by omega) = newFrame := by
          dsimp only [vm']
          have hsub : (vm.frames.push newFrame).size - 1 = vm.frames.size := by simp
          simp only [hsub, Array.getElem_push_eq]
        rw [htop]
      have hmemEnd : (stepi sMid).mem = s5.mem := by rw [hsBl, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]; exact hmMem
      refine ⟨by omega, hspSz, halTop,
        by change r (.GPR xCallDepth) (stepi sMid) = _; rw [hsBl, r_of_w_different (by decide), r_of_w_different (by decide), hmCd, hsz'],
        by change r (.GPR 31#5) (stepi sMid) = _; rw [hsBl, r_of_w_different (by decide), r_of_w_different (by decide), hmSp]; dsimp only [fb, fbOff, callFrameBaseOff]; rw [hsz'],
        by unfold CheckSPAlignment read_gpr at hmChk ⊢; rw [hsBl, r_of_w_different (by decide), r_of_w_different (by decide)]; exact hmChk,
        by change r (.GPR 30#5) (stepi sMid) = _; rw [hsBl, r_of_w_different (by decide), r_of_w_same, hlr'],
        fun k hk => ?_⟩
      have hrm5 : ∀ a, read_mem_bytes 8 a (stepi sMid) = read_mem_bytes 8 a s5 := fun a => by
        rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.State.read_mem_bytes_eq_mem_read_bytes, hmemEnd]
      obtain ⟨r6, r7, r8, r9, r10, lr⟩ := h5_frames k hk
      exact ⟨(hrm5 _).trans r6, (hrm5 _).trans r7, (hrm5 _).trans r8, (hrm5 _).trans r9, (hrm5 _).trans r10, (hrm5 _).trans lr⟩
    · change ProgramLoadedAt (stepi sMid) _ _; rw [hsBl]; exact programLoadedAt_w (programLoadedAt_w hmPAll)
    · change (stepi sMid).program = _; rw [hsBl, w_program, w_program]; exact hmProg
    · change r .PC (stepi sMid) = _; rw [hsBl, r_of_w_same]
  -- Split on sBPF version (`manualStackFrameBump` vs `stackFrameGaps` vs v3)
  by_cases hman : ver.manualStackFrameBump = true
  · -- v1/v2: bump = 0, 0 bump words, 7 total steps (`s6` → `BL` → `s7`)
    have hbumpW0 : emitCallBumpWords ver = [] := by
      unfold emitCallBumpWords; simp only [hman, ↓reduceIte]
    have hlen7 : steps = 7 := by
      dsimp only [steps, emitCallImmWords]
      rw [hbumpW0]
      simp only [List.length_append, List.length_cons, List.length_nil]
    have hrun7 : s' = stepi s6 := by change run steps s = _; rw [hlen7]; rfl
    have hfBl : fetch_inst (base + 24#64) s6 = some (encodeBl tgtRel26) := by
      rw [fetch_inst_from_program, h6_prog, ← fetch_inst_from_program]
      have hr := hprog.append_right
      rw [hbumpW0] at hr
      simp only [List.length_append, List.length_cons, List.length_nil] at hr
      simpa using hr.fetch_zero
    have hreg6' : Arm64RegRel vm' s6 := by
      have hbump0 : callImmStackBump ver = 0 := by unfold callImmStackBump; simp only [hman, ↓reduceIte]
      have hlt10 : 10 < vm.regs.size := by have := hreg.2.1; omega
      have hsetRegs : (vm.setReg 10 (vm.getReg 10 + 0)).regs = vm.regs := by
        dsimp only [Sbpf.VmState.setReg, Sbpf.VmState.getReg]
        rw [UInt64.add_zero]
        have h10 : (10 : Sbpf.Reg).toNat = 10 := rfl
        rw [h10, Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD]
        apply Array.ext
        · simp [hlt10]
        · intro i hi1 hi2
          by_cases hi : i = 10
          · subst hi; simp [Array.getD, hlt10]
          · rw [Array.getElem_setIfInBounds]; simp [Ne.symm hi]; exact hi2
      have hvm'_regs : vm'.regs = vm.regs := by
        dsimp only [vm']; rw [hbump0, hsetRegs]
      refine ⟨h6_reg.1, by rw [hvm'_regs]; exact h6_reg.2.1, fun reg => ?_⟩
      have hg : vm'.getReg reg.val.toUInt8 = vm.getReg reg.val.toUInt8 := by
        unfold Sbpf.VmState.getReg; rw [hvm'_regs]
      rw [hg]; exact h6_reg.2.2 reg
    rw [hrun7]
    have hret7 : base + 24#64 + 4#64 = pcToAddr nextPc := by
      have hl : (emitCallImmWords ver depthTrapRel19 tgtRel26).length = 7 := hlen7
      rw [hl] at hret; rw [bv64_add_assoc_const]; exact hret
    have htgt7 : base + 24#64 + BitVec.signExtend 64 (tgtRel26 ++ 0b00#2) = pcToAddr tgt := by
      rw [hbumpW0, List.length_nil] at htgt; exact htgt
    exact finishBl s6 (base + 24#64) h6_err h6_pc hret7 htgt7
      h6_prog h6_mem hfBl hreg6' h6_cu h6_cd h6_sp h6_chk h6_map h6_ctx h6_pAll
  · -- v0 or v3: 1 bump word (`ADD r10, r10, #(1 or 2), LSL #12`), 8 total steps (`s6` → `s7` → `BL` → `s8`)
    have hmanF : ver.manualStackFrameBump = false := by cases h : ver.manualStackFrameBump <;> simp_all
    let bumpImm12 : BitVec 12 := if ver.stackFrameGaps then 2#12 else 1#12
    have hbumpW : emitCallBumpWords ver = [encodeAddImm64 (sbpfGpr 10) (sbpfGpr 10) bumpImm12 1#1] := by
      unfold emitCallBumpWords; simp only [hmanF, Bool.false_eq_true, ↓reduceIte]
      dsimp only [bumpImm12]; cases ver.stackFrameGaps <;> rfl
    have hbumpVal : (BitVec.zeroExtend 64 bumpImm12) <<< 12 = (callImmStackBump ver).toBitVec := by
      unfold bumpImm12 callImmStackBump; simp only [hmanF, Bool.false_eq_true, ↓reduceIte]
      cases ver.stackFrameGaps <;> decide
    have hlen8 : steps = 8 := by
      dsimp only [steps, emitCallImmWords]
      rw [hbumpW]
      simp only [List.length_append, List.length_cons, List.length_nil]
    have hf6 : fetch_inst (base + 24#64) s6 = some (encodeAddImm64 (sbpfGpr 10) (sbpfGpr 10) bumpImm12 1#1) := by
      rw [fetch_inst_from_program, h6_prog, ← fetch_inst_from_program]
      have hr := hprog.append_left.append_right
      rw [hbumpW] at hr
      simp only [List.length_cons, List.length_nil] at hr
      simpa using hr.fetch_zero
    have hs7 : stepi s6 = w (.GPR (sbpfGpr 10)) ((vm.getReg 10 + callImmStackBump ver).toBitVec) (w .PC (base + 28#64) s6) := by
      rw [stepi_encodeAddImm64Shift s6 (base + 24#64) (sbpfGpr 10) (sbpfGpr 10) bumpImm12 1#1 (by decide) h6_err h6_pc hf6]
      have hne : ¬ ((1#1 : BitVec 1) = 0#1) := by decide
      have h6_r10 : r (.GPR (sbpfGpr 10)) s6 = (vm.getReg 10).toBitVec := arm64RegRel_read h6_reg (reg := 10) (by decide)
      simp only [hne, ↓reduceIte, hbumpVal, h6_r10, bv64_add_assoc_const]
      rw [← UInt64.toBitVec_add, show (24#64 + 4#64 : BitVec 64) = 28#64 by decide]
    let s7 := stepi s6
    have hrun8 : s' = stepi s7 := by change run steps s = _; rw [hlen8]; rfl
    have h7_err : r .ERR s7 = .None := by
      change r .ERR (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h6_err
    have h7_pc : r .PC s7 = base + 28#64 := by
      change r .PC (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_same]
    have h7_prog : s7.program = s.program := by change (stepi s6).program = _; rw [hs7, w_program, w_program]; exact h6_prog
    have h7_mem : s7.mem = s5.mem := by change (stepi s6).mem = _; rw [hs7, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]; exact h6_mem
    have hfBl : fetch_inst (base + 28#64) s7 = some (encodeBl tgtRel26) := by
      rw [fetch_inst_from_program, h7_prog, ← fetch_inst_from_program]
      have hr := hprog.append_right
      rw [hbumpW] at hr
      simp only [List.length_append, List.length_cons, List.length_nil] at hr
      simpa using hr.fetch_zero
    have h7_reg : Arm64RegRel vm' s7 := by
      have hsr := arm64RegRel_setReg h6_reg (dst := 10) (by decide) (vm.getReg 10 + callImmStackBump ver) h7_err
        (by change r (.GPR (sbpfGpr 10)) (stepi s6) = _; rw [hs7, r_of_w_same])
        (fun reg hne => by
          change r (.GPR (sbpfGpr reg.val)) (stepi s6) = _
          have hne10 : reg.val ≠ 10 := hne
          rw [hs7, r_of_w_different (fun h => sbpfGpr_ne_of_ne reg.isLt (by decide) hne10 (StateField.GPR.inj h)), r_of_w_different (by simp)])
      exact ⟨hsr.1, hsr.2.1, hsr.2.2⟩
    rw [hrun8]
    have hret8 : base + 28#64 + 4#64 = pcToAddr nextPc := by
      have hl : (emitCallImmWords ver depthTrapRel19 tgtRel26).length = 8 := hlen8
      rw [hl] at hret; rw [bv64_add_assoc_const]; exact hret
    have htgt8 : base + 28#64 + BitVec.signExtend 64 (tgtRel26 ++ 0b00#2) = pcToAddr tgt := by
      rw [hbumpW, List.length_cons, List.length_nil] at htgt; exact htgt
    exact finishBl s7 (base + 28#64) h7_err h7_pc hret8 htgt8
      h7_prog h7_mem hfBl h7_reg
      (by change r (.GPR xCu) (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h6_cu)
      (by change r (.GPR xCallDepth) (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h6_cd)
      (by change r (.GPR 31#5) (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h6_sp)
      (by unfold CheckSPAlignment read_gpr at h6_chk ⊢; dsimp only [s7]; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h6_chk)
      (by change GuestMemMapped arena vm.mem (stepi s6); rw [hs7]; exact (h6_map.of_w _ _).of_w _ _)
      (by change CtxMetadataLoaded arena (stepi s6); rw [hs7]; exact (h6_ctx.of_w (by decide)).of_w (by decide))
      (by change ProgramLoadedAt (stepi s6) _ _; rw [hs7]; exact programLoadedAt_w (programLoadedAt_w h6_pAll))

/-- **Top-Level `exit` Theorem (`emitExit_topLevel_lnsym_sound`):**
At call depth `0` (`vm.frames.size = 0`), unmodified `LNSym` `run 1 s` branches directly to `okAddr`
(`.halt .ok`) with all registers, guest memory, metadata, and `rootLr` intact! -/
theorem emitExit_topLevel_lnsym_sound
    (arena : NativeArena) (pcToAddr : Nat → BitVec 64) (rootLr : BitVec 64)
    (vm : Sbpf.VmState) (s : ArmState) (base : BitVec 64) (words : List (BitVec 32))
    (okRel19 : BitVec 19)
    (hdepth0 : vm.frames.size = 0)
    (hreg : Arm64RegRel vm s)
    (hmap : GuestMemMapped arena vm.mem s)
    (hctx : CtxMetadataLoaded arena s)
    (hcs : CallStackSynced arena pcToAddr rootLr vm.frames s)
    (hprogAll : ProgramLoadedAt s arena.codeBase words)
    (hpc : r .PC s = base)
    (hprog : ProgramLoadedAt s base (emitExitWords okRel19)) :
    let okAddr := base + BitVec.signExtend 64 (okRel19 ++ 0b00#2)
    let s' := run 1 s
    Arm64RegRel vm s' ∧
    r (.GPR xCu) s' = r (.GPR xCu) s ∧
    GuestMemMapped arena vm.mem s' ∧
    CtxMetadataLoaded arena s' ∧
    CallStackSynced arena pcToAddr rootLr vm.frames s' ∧
    ProgramLoadedAt s' arena.codeBase words ∧
    r .PC s' = okAddr := by
  intro okAddr s'
  have hf0 : fetch_inst base s = some (encodeCbz64 xCallDepth okRel19) := by
    simpa [emitExitWords] using hprog.fetch_at 0 (by simp [emitExitWords])
  have hcd0 : r (.GPR xCallDepth) s = 0#64 := by rw [hcs.2.2.2.1, hdepth0]
  have hs1 : stepi s = w .PC okAddr s := by
    rw [stepi_encodeCbz64 s base xCallDepth okRel19 (by decide) hreg.1 hpc hf0, hcd0]
    simp only [↓reduceIte]
    rfl
  have hs'_eq : s' = w .PC okAddr s := hs1
  refine ⟨⟨by rw [hs'_eq, r_of_w_different (by decide)]; exact hreg.1, hreg.2.1,
           fun reg => by rw [hs'_eq, r_of_w_different (by simp)]; exact hreg.2.2 reg⟩,
          by rw [hs'_eq, r_of_w_different (by decide)],
          by rw [hs'_eq]; exact hmap.of_w _ _,
          by rw [hs'_eq]; exact hctx.of_w (by decide),
          by rw [hs'_eq]; exact hcs.of_w (by decide) (by decide) (by decide),
          by rw [hs'_eq]; exact programLoadedAt_w hprogAll,
          by rw [hs'_eq, r_of_w_same]⟩

/-- **Callee Return `exit` Frame-Pop Theorem (`emitExit_pop_lnsym_sound`):**
At any non-zero call depth `0 < vm.frames.size`, executing `emitExitWords` (7 steps of **unmodified
`LNSym` `Arm.run 7`**) decrements `xCallDepth`, preserves the callee's return address across `LDP r10, x30`
via `MOV xTmp1, x30`, restores callee-saved `r6..r10` and outer `x30` from `arena.hostSpSpan`, pops
`SP += 48`, and jumps to `pcToAddr frame.returnPc` via `RET xTmp1` — inductively preserving
`Arm64RegRel`, `GuestMemMapped`, `CtxMetadataLoaded`, `CallStackSynced`, and `ProgramLoadedAt`! -/
theorem emitExit_pop_lnsym_sound
    (arena : NativeArena) (pcToAddr : Nat → BitVec 64) (rootLr : BitVec 64)
    (vm : Sbpf.VmState) (s : ArmState) (base : BitVec 64) (words : List (BitVec 32))
    (okRel19 : BitVec 19)
    (hdisj : NativeArenaDisjoint arena)
    (hpos : 0 < vm.frames.size)
    (hreg : Arm64RegRel vm s)
    (hmap : GuestMemMapped arena vm.mem s)
    (hctx : CtxMetadataLoaded arena s)
    (hcs : CallStackSynced arena pcToAddr rootLr vm.frames s)
    (hprogAll : ProgramLoadedAt s arena.codeBase words)
    (hpc : r .PC s = base)
    (hprog : ProgramLoadedAt s base (emitExitWords okRel19)) :
    let frame := vm.frames.back!
    let vm' := { (vm.setReg 6 frame.savedR6
                  |>.setReg 7 frame.savedR7
                  |>.setReg 8 frame.savedR8
                  |>.setReg 9 frame.savedR9
                  |>.setReg 10 frame.savedR10) with
                 frames := vm.frames.pop, pc := frame.returnPc }
    let s' := run 7 s
    Arm64RegRel vm' s' ∧
    r (.GPR xCu) s' = r (.GPR xCu) s ∧
    GuestMemMapped arena vm'.mem s' ∧
    CtxMetadataLoaded arena s' ∧
    CallStackSynced arena pcToAddr rootLr vm'.frames s' ∧
    ProgramLoadedAt s' arena.codeBase words ∧
    r .PC s' = pcToAddr frame.returnPc := by
  intro frame vm' s'
  obtain ⟨hsz, hspSz, halTop, hcdEq, hspEq, hchk, hlrEq, hframes⟩ := hcs
  have hcanSp := hdisj.hostSp_canonical
  let d := vm.frames.size - 1
  have hd_lt : d < vm.frames.size := by omega
  have hd_succ : d + 1 = vm.frames.size := by omega
  have hframe_eq : frame = vm.frames[d] := by
    dsimp only [frame]
    have hd_lt' : vm.frames.size - 1 < vm.frames.size := hd_lt
    rw [Array.back!, Array.getElem!_eq_getD]; simp [Array.getD, hd_lt']; rfl
  have hpop_size : vm.frames.pop.size = d := by simp [d]
  have htop_fb : arena.spSize - 48 * vm.frames.size = callFrameBaseOff arena d := by
    unfold callFrameBaseOff; omega
  let fb := arena.spBase + BitVec.ofNat 64 (callFrameBaseOff arena d)
  have hsp_fb : r (.GPR 31#5) s = fb := by rw [hspEq, htop_fb]
  have hret_lr : r (.GPR 30#5) s = pcToAddr frame.returnPc := by
    rw [hlrEq]; unfold expectedOuterLr
    have hc : 0 < vm.frames.size ∧ vm.frames.size ≤ vm.frames.size := ⟨hpos, Nat.le_refl _⟩
    simp only [hc]
    exact congrArg (fun f => pcToAddr f.returnPc) hframe_eq.symm
  obtain ⟨hf_r6, hf_r7, hf_r8, hf_r9, hf_r10, hf_lr⟩ := hframes d hd_lt
  -- Step 0: CBZ xCallDepth, okRel19 (not taken since frames.size > 0)
  have hf0 : fetch_inst base s = some (encodeCbz64 xCallDepth okRel19) := by
    simpa [emitExitWords] using hprog.fetch_at 0 (by simp [emitExitWords])
  have hcd_ne0 : r (.GPR xCallDepth) s ≠ 0#64 := by
    rw [hcdEq]; intro h0; have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have hs1 : stepi s = w .PC (base + 4#64) s := by
    rw [stepi_encodeCbz64 s base xCallDepth okRel19 (by decide) hreg.1 hpc hf0]; simp [hcd_ne0]
  let s1 := stepi s
  have h1_err : r .ERR s1 = .None := by change r .ERR (stepi s) = _; rw [hs1, r_of_w_different (by decide)]; exact hreg.1
  have h1_pc : r .PC s1 = base + 4#64 := by change r .PC (stepi s) = _; rw [hs1, r_of_w_same]
  have h1_prog : s1.program = s.program := by change (stepi s).program = _; rw [hs1, w_program]
  -- Step 1: SUB xCallDepth, xCallDepth, #1
  have hf1 : fetch_inst (base + 4#64) s1 = some (encodeSubImm64 xCallDepth xCallDepth 1#12 0#1) := by
    rw [fetch_inst_from_program, h1_prog, ← fetch_inst_from_program]; simpa [emitExitWords] using hprog.fetch_at 1 (by simp [emitExitWords])
  have hcd_sub : BitVec.ofNat 64 vm.frames.size - BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.zeroExtend 64 1#12).toNat = 1 := by decide
    have hle : BitVec.zeroExtend 64 1#12 ≤ BitVec.ofNat 64 vm.frames.size := BitVec.le_def.mpr (by
      rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    rw [BitVec.toNat_sub_of_le hle, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hs2 : stepi s1 = w (.GPR xCallDepth) (BitVec.ofNat 64 d) (w .PC (base + 8#64) s1) := by
    rw [stepi_encodeSubImm64_0 s1 (base + 4#64) xCallDepth xCallDepth 1#12 (by decide) h1_err h1_pc hf1]
    have h1_cd : r (.GPR xCallDepth) s1 = BitVec.ofNat 64 vm.frames.size := by
      change r (.GPR xCallDepth) (stepi s) = _; rw [hs1, r_of_w_different (by decide)]; exact hcdEq
    rw [h1_cd, hcd_sub, bv64_add_assoc_const]; rfl
  let s2 := stepi s1
  have h2_err : r .ERR s2 = .None := by
    change r .ERR (stepi s1) = _; rw [hs2, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h1_err
  have h2_pc : r .PC s2 = base + 8#64 := by change r .PC (stepi s1) = _; rw [hs2, r_of_w_different (by decide), r_of_w_same]
  have h2_prog : s2.program = s.program := by change (stepi s1).program = _; rw [hs2, w_program, w_program]; exact h1_prog
  -- Step 2: MOV xTmp1, x30
  have hf2 : fetch_inst (base + 8#64) s2 = some (encodeMovReg64 xTmp1 30#5) := by
    rw [fetch_inst_from_program, h2_prog, ← fetch_inst_from_program]; simpa [emitExitWords] using hprog.fetch_at 2 (by simp [emitExitWords])
  have h2_lr : r (.GPR 30#5) s2 = pcToAddr frame.returnPc := by
    change r (.GPR 30#5) (stepi s1) = _; rw [hs2, r_of_w_different (by decide), r_of_w_different (by decide)]
    change r (.GPR 30#5) (stepi s) = _; rw [hs1, r_of_w_different (by decide)]; exact hret_lr
  have hs3 : stepi s2 = w (.GPR xTmp1) (pcToAddr frame.returnPc) (w .PC (base + 12#64) s2) := by
    rw [stepi_encodeMovReg64 s2 (base + 8#64) xTmp1 30#5 (by decide) (by decide) h2_err h2_pc hf2,
        h2_lr, bv64_add_assoc_const]; rfl
  let s3 := stepi s2
  have h3_err : r .ERR s3 = .None := by
    change r .ERR (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h2_err
  have h3_pc : r .PC s3 = base + 12#64 := by change r .PC (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_same]
  have h3_prog : s3.program = s.program := by change (stepi s2).program = _; rw [hs3, w_program, w_program]; exact h2_prog
  have h3_mem : s3.mem = s.mem := by
    change (stepi s2).mem = _; rw [hs3, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]
    change (stepi s1).mem = _; rw [hs2, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]
    change (stepi s).mem = _; rw [hs1, ArmState.mem_w_eq_mem]
  have h3_sp : r (.GPR 31#5) s3 = fb := by
    change r (.GPR 31#5) (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_different (by decide)]
    change r (.GPR 31#5) (stepi s1) = _; rw [hs2, r_of_w_different (by decide), r_of_w_different (by decide)]
    change r (.GPR 31#5) (stepi s) = _; rw [hs1, r_of_w_different (by decide)]; exact hsp_fb
  have h3_chk : CheckSPAlignment s3 := by unfold CheckSPAlignment read_gpr at hchk ⊢; rw [h3_sp, ← hsp_fb]; exact hchk
  -- Step 3: LDP r10, x30, [SP, #32]
  have hf3 : fetch_inst (base + 12#64) s3 = some (encodeLdp64Signed (sbpfGpr 10) 30#5 31#5 4#7) := by
    rw [fetch_inst_from_program, h3_prog, ← fetch_inst_from_program]; simpa [emitExitWords] using hprog.fetch_at 3 (by simp [emitExitWords])
  have h3_pair3 : BitVec.extractLsb' 0 64 (read_mem_bytes 16 (fb + 32#64) s3) = frame.savedR10.toBitVec ∧
      BitVec.extractLsb' 64 64 (read_mem_bytes 16 (fb + 32#64) s3) = expectedOuterLr pcToAddr rootLr vm.frames d := by
    have hp := read_mem_bytes_16_lo_hi s3 (fb + 32#64)
    have hrm : ∀ a, read_mem_bytes 8 a s3 = read_mem_bytes 8 a s := fun a => by
      rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.State.read_mem_bytes_eq_mem_read_bytes, h3_mem]
    have h40 : (fb + 32#64) + 8#64 = fb + 40#64 := by rw [BitVec.add_assoc]; rfl
    rw [hp.1, hp.2, hrm, hrm, h40, hframe_eq]
    exact ⟨hf_r10, hf_lr⟩
  have hs4 : stepi s3 = w .PC (base + 16#64) (w (.GPR 30#5) (expectedOuterLr pcToAddr rootLr vm.frames d)
      (w (.GPR (sbpfGpr 10)) frame.savedR10.toBitVec s3)) := by
    rw [stepi_encodeLdp64Signed s3 (base + 12#64) (sbpfGpr 10) 30#5 31#5 4#7
          (by decide) (by decide) (by decide) (fun _ => h3_chk) h3_err h3_pc hf3,
        h3_sp, show ((BitVec.signExtend 64 (4#7 : BitVec 7)) <<< 3) = 32#64 by decide,
        h3_pair3.1, h3_pair3.2, bv64_add_assoc_const]; rfl
  let s4 := stepi s3
  have h4_err : r .ERR s4 = .None := by
    change r .ERR (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]; exact h3_err
  have h4_pc : r .PC s4 = base + 16#64 := by change r .PC (stepi s3) = _; rw [hs4, r_of_w_same]
  have h4_prog : s4.program = s.program := by change (stepi s3).program = _; rw [hs4, w_program, w_program, w_program]; exact h3_prog
  have h4_mem : s4.mem = s.mem := by change (stepi s3).mem = _; rw [hs4, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]; exact h3_mem
  have h4_sp : r (.GPR 31#5) s4 = fb := by
    change r (.GPR 31#5) (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]; exact h3_sp
  have h4_chk : CheckSPAlignment s4 := by unfold CheckSPAlignment read_gpr at h3_chk ⊢; rw [h4_sp, ← h3_sp]; exact h3_chk
  -- Step 4: LDP r8, r9, [SP, #16]
  have hf4 : fetch_inst (base + 16#64) s4 = some (encodeLdp64Signed (sbpfGpr 8) (sbpfGpr 9) 31#5 2#7) := by
    rw [fetch_inst_from_program, h4_prog, ← fetch_inst_from_program]; simpa [emitExitWords] using hprog.fetch_at 4 (by simp [emitExitWords])
  have h4_pair2 : BitVec.extractLsb' 0 64 (read_mem_bytes 16 (fb + 16#64) s4) = frame.savedR8.toBitVec ∧
      BitVec.extractLsb' 64 64 (read_mem_bytes 16 (fb + 16#64) s4) = frame.savedR9.toBitVec := by
    have hp := read_mem_bytes_16_lo_hi s4 (fb + 16#64)
    have hrm : ∀ a, read_mem_bytes 8 a s4 = read_mem_bytes 8 a s := fun a => by
      rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.State.read_mem_bytes_eq_mem_read_bytes, h4_mem]
    have h24 : (fb + 16#64) + 8#64 = fb + 24#64 := by rw [BitVec.add_assoc]; rfl
    rw [hp.1, hp.2, hrm, hrm, h24, hframe_eq]
    exact ⟨hf_r8, hf_r9⟩
  have hs5 : stepi s4 = w .PC (base + 20#64) (w (.GPR (sbpfGpr 9)) frame.savedR9.toBitVec
      (w (.GPR (sbpfGpr 8)) frame.savedR8.toBitVec s4)) := by
    rw [stepi_encodeLdp64Signed s4 (base + 16#64) (sbpfGpr 8) (sbpfGpr 9) 31#5 2#7
          (by decide) (by decide) (by decide) (fun _ => h4_chk) h4_err h4_pc hf4,
        h4_sp, show ((BitVec.signExtend 64 (2#7 : BitVec 7)) <<< 3) = 16#64 by decide,
        h4_pair2.1, h4_pair2.2, bv64_add_assoc_const]; rfl
  let s5 := stepi s4
  have h5_err : r .ERR s5 = .None := by
    change r .ERR (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]; exact h4_err
  have h5_pc : r .PC s5 = base + 20#64 := by change r .PC (stepi s4) = _; rw [hs5, r_of_w_same]
  have h5_prog : s5.program = s.program := by change (stepi s4).program = _; rw [hs5, w_program, w_program, w_program]; exact h4_prog
  have h5_mem : s5.mem = s.mem := by change (stepi s4).mem = _; rw [hs5, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]; exact h4_mem
  have h5_sp : r (.GPR 31#5) s5 = fb := by
    change r (.GPR 31#5) (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]; exact h4_sp
  have h5_chk : CheckSPAlignment s5 := by unfold CheckSPAlignment read_gpr at h4_chk ⊢; rw [h5_sp, ← h4_sp]; exact h4_chk
  -- Step 5: LDP r6, r7, [SP], #48
  have hf5 : fetch_inst (base + 20#64) s5 = some (encodeLdp64Post (sbpfGpr 6) (sbpfGpr 7) 31#5 6#7) := by
    rw [fetch_inst_from_program, h5_prog, ← fetch_inst_from_program]; simpa [emitExitWords] using hprog.fetch_at 5 (by simp [emitExitWords])
  have h5_pair1 : BitVec.extractLsb' 0 64 (read_mem_bytes 16 fb s5) = frame.savedR6.toBitVec ∧
      BitVec.extractLsb' 64 64 (read_mem_bytes 16 fb s5) = frame.savedR7.toBitVec := by
    have hp := read_mem_bytes_16_lo_hi s5 fb
    have hrm : ∀ a, read_mem_bytes 8 a s5 = read_mem_bytes 8 a s := fun a => by
      rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.State.read_mem_bytes_eq_mem_read_bytes, h5_mem]
    rw [hp.1, hp.2, hrm, hrm, hframe_eq]; exact ⟨hf_r6, hf_r7⟩
  let spAfter := arena.spBase + BitVec.ofNat 64 (arena.spSize - 48 * d)
  have hsp_pop : fb + ((BitVec.signExtend 64 (6#7 : BitVec 7)) <<< 3) = spAfter := by
    have hsubEq : callFrameBaseOff arena d = arena.spSize - 48 * d - 48 := by unfold callFrameBaseOff; omega
    have hcanSpNat : arena.spBase.toNat + arena.spSize < la48UserLimit := hcanSp
    dsimp only [fb, spAfter]; rw [hsubEq]
    exact sp_add48_eq arena.spBase (arena.spSize - 48 * d) (by omega) (by omega)
  have hs6 : stepi s5 = w .PC (base + 24#64) (w (.GPR 31#5) spAfter
      (w (.GPR (sbpfGpr 7)) frame.savedR7.toBitVec (w (.GPR (sbpfGpr 6)) frame.savedR6.toBitVec s5))) := by
    rw [stepi_encodeLdp64Post_sp s5 (base + 20#64) (sbpfGpr 6) (sbpfGpr 7) 6#7
          (by decide) (by decide) (by decide) h5_chk h5_err h5_pc hf5,
        h5_sp, hsp_pop, h5_pair1.1, h5_pair1.2, bv64_add_assoc_const]; rfl
  let s6 := stepi s5
  have h6_err : r .ERR s6 = .None := by
    change r .ERR (stepi s5) = _
    rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]; exact h5_err
  have h6_pc : r .PC s6 = base + 24#64 := by change r .PC (stepi s5) = _; rw [hs6, r_of_w_same]
  have h6_prog : s6.program = s.program := by change (stepi s5).program = _; rw [hs6, w_program, w_program, w_program, w_program]; exact h5_prog
  have h6_mem : s6.mem = s.mem := by
    change (stepi s5).mem = _; rw [hs6, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]; exact h5_mem
  have h6_t1 : r (.GPR xTmp1) s6 = pcToAddr frame.returnPc := by
    change r (.GPR xTmp1) (stepi s5) = _
    rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
    change r (.GPR xTmp1) (stepi s4) = _
    rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
    change r (.GPR xTmp1) (stepi s3) = _
    rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
    change r (.GPR xTmp1) (stepi s2) = _; rw [hs3, r_of_w_same]
  -- Step 6: RET xTmp1
  have hf6 : fetch_inst (base + 24#64) s6 = some (encodeRet xTmp1) := by
    rw [fetch_inst_from_program, h6_prog, ← fetch_inst_from_program]; simpa [emitExitWords] using hprog.fetch_at 6 (by simp [emitExitWords])
  have hs7 : stepi s6 = w .PC (pcToAddr frame.returnPc) s6 := by
    rw [stepi_encodeRet s6 (base + 24#64) xTmp1 h6_err h6_pc hf6, h6_t1]
  have hs'_eq : s' = w .PC (pcToAddr frame.returnPc) s6 := hs7
  have h7_mem : s'.mem = s.mem := by rw [hs'_eq, ArmState.mem_w_eq_mem]; exact h6_mem
  have h7_prog : s'.program = s.program := by rw [hs'_eq, w_program]; exact h6_prog
  have h7_err : r .ERR s' = .None := by rw [hs'_eq, r_of_w_different (by decide)]; exact h6_err
  -- Helper: register read in `s'` for every architectural register `0..10`
  have hget_other : ∀ fld : StateField,
      fld ≠ .PC → fld ≠ .GPR xCallDepth → fld ≠ .GPR xTmp1 → fld ≠ .GPR 30#5 → fld ≠ .GPR 31#5 →
      fld ≠ .GPR (sbpfGpr 6) → fld ≠ .GPR (sbpfGpr 7) → fld ≠ .GPR (sbpfGpr 8) →
      fld ≠ .GPR (sbpfGpr 9) → fld ≠ .GPR (sbpfGpr 10) →
      r fld s' = r fld s := by
    intro fld hpc' hcd' ht1' h30' h31' h6' h7' h8' h9' h10'
    rw [hs'_eq, r_of_w_different hpc']
    change r fld (stepi s5) = _; rw [hs6, r_of_w_different hpc', r_of_w_different h31', r_of_w_different h7', r_of_w_different h6']
    change r fld (stepi s4) = _; rw [hs5, r_of_w_different hpc', r_of_w_different h9', r_of_w_different h8']
    change r fld (stepi s3) = _; rw [hs4, r_of_w_different hpc', r_of_w_different h30', r_of_w_different h10']
    change r fld (stepi s2) = _; rw [hs3, r_of_w_different ht1', r_of_w_different hpc']
    change r fld (stepi s1) = _; rw [hs2, r_of_w_different hcd', r_of_w_different hpc']
    change r fld (stepi s) = _; rw [hs1, r_of_w_different hpc']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Arm64RegRel vm' s'
    have hsz11 : 11 ≤ vm'.regs.size := by simp [vm', Sbpf.VmState.setReg, hreg.2.1]
    refine ⟨h7_err, hsz11, fun reg => ?_⟩
    have h6v : r (.GPR (sbpfGpr 6)) s' = frame.savedR6.toBitVec := by
      rw [hs'_eq, r_of_w_different (by decide)]; change r _ (stepi s5) = _
      rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]
    have h7v : r (.GPR (sbpfGpr 7)) s' = frame.savedR7.toBitVec := by
      rw [hs'_eq, r_of_w_different (by decide)]; change r _ (stepi s5) = _
      rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]
    have h8v : r (.GPR (sbpfGpr 8)) s' = frame.savedR8.toBitVec := by
      rw [hs'_eq, r_of_w_different (by decide)]; change r _ (stepi s5) = _
      rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]
    have h9v : r (.GPR (sbpfGpr 9)) s' = frame.savedR9.toBitVec := by
      rw [hs'_eq, r_of_w_different (by decide)]; change r _ (stepi s5) = _
      rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_same]
    have h10v : r (.GPR (sbpfGpr 10)) s' = frame.savedR10.toBitVec := by
      rw [hs'_eq, r_of_w_different (by decide)]; change r _ (stepi s5) = _
      rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]
    rcases reg with ⟨rv, hrv⟩
    by_cases hlt6 : rv < 6
    · have hget_r : r (.GPR (sbpfGpr rv)) s' = r (.GPR (sbpfGpr rv)) s :=
        hget_other _ (by simp) (fun h => sbpfGpr_ne_xCallDepth hrv (StateField.GPR.inj h))
          (fun h => sbpfGpr_ne_xTmp1 hrv (StateField.GPR.inj h))
          (fun h => sbpfGpr_ne_30 hrv (StateField.GPR.inj h))
          (fun h => sbpfGpr_ne_31 hrv (StateField.GPR.inj h))
          (fun h => sbpfGpr_ne_of_ne hrv (by decide) (by omega) (StateField.GPR.inj h))
          (fun h => sbpfGpr_ne_of_ne hrv (by decide) (by omega) (StateField.GPR.inj h))
          (fun h => sbpfGpr_ne_of_ne hrv (by decide) (by omega) (StateField.GPR.inj h))
          (fun h => sbpfGpr_ne_of_ne hrv (by decide) (by omega) (StateField.GPR.inj h))
          (fun h => sbpfGpr_ne_of_ne hrv (by decide) (by omega) (StateField.GPR.inj h))
      have hrv_u8 : rv.toUInt8.toNat = rv := by
        simp [Nat.toUInt8]; omega
      have hg : vm'.getReg rv.toUInt8 = vm.getReg rv.toUInt8 := by
        simp [vm', Sbpf.VmState.getReg, Sbpf.VmState.setReg, hrv_u8, Array.set!_eq_setIfInBounds,
              show rv < vm.regs.size by have := hreg.2.1; omega,
              show (6 : Nat) ≠ rv by omega, show (7 : Nat) ≠ rv by omega, show (8 : Nat) ≠ rv by omega,
              show (9 : Nat) ≠ rv by omega, show (10 : Nat) ≠ rv by omega]
      dsimp only
      rw [hget_r, hg]
      exact hreg.2.2 ⟨rv, hrv⟩
    · match rv with
      | 6 =>
        have hg : vm'.getReg (6 : Nat).toUInt8 = frame.savedR6 := by
          simp [vm', Sbpf.VmState.getReg, Sbpf.VmState.setReg, Array.set!_eq_setIfInBounds, show 6 < vm.regs.size by have := hreg.2.1; omega]
        rw [hg]; exact h6v
      | 7 =>
        have hg : vm'.getReg (7 : Nat).toUInt8 = frame.savedR7 := by
          simp [vm', Sbpf.VmState.getReg, Sbpf.VmState.setReg, Array.set!_eq_setIfInBounds, show 7 < vm.regs.size by have := hreg.2.1; omega]
        rw [hg]; exact h7v
      | 8 =>
        have hg : vm'.getReg (8 : Nat).toUInt8 = frame.savedR8 := by
          simp [vm', Sbpf.VmState.getReg, Sbpf.VmState.setReg, Array.set!_eq_setIfInBounds, show 8 < vm.regs.size by have := hreg.2.1; omega]
        rw [hg]; exact h8v
      | 9 =>
        have hg : vm'.getReg (9 : Nat).toUInt8 = frame.savedR9 := by
          simp [vm', Sbpf.VmState.getReg, Sbpf.VmState.setReg, Array.set!_eq_setIfInBounds, show 9 < vm.regs.size by have := hreg.2.1; omega]
        rw [hg]; exact h9v
      | 10 =>
        have hg : vm'.getReg (10 : Nat).toUInt8 = frame.savedR10 := by
          simp [vm', Sbpf.VmState.getReg, Sbpf.VmState.setReg, Array.set!_eq_setIfInBounds, show 10 < vm.regs.size by have := hreg.2.1; omega]
        rw [hg]; exact h10v
      | 0 | 1 | 2 | 3 | 4 | 5 | _ + 11 => omega
  · -- xCu preserved
    exact hget_other (.GPR xCu) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- GuestMemMapped preserved
    obtain ⟨hroS, hroW, hroB, hstS, hstW, hstB, hhpS, hhpW, hhpB, hinS, hinW, hinB⟩ := hmap
    exact ⟨hroS, hroW, fun i hi => by rw [h7_mem]; exact hroB i hi,
           hstS, hstW, fun i hi => by rw [h7_mem]; exact hstB i hi,
           hhpS, hhpW, fun i hi => by rw [h7_mem]; exact hhpB i hi,
           hinS, hinW, fun i hi => by rw [h7_mem]; exact hinB i hi⟩
  · -- CtxMetadataLoaded preserved
    have hrm : ∀ a, read_mem_bytes 8 a s' = read_mem_bytes 8 a s := fun a => by
      rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.State.read_mem_bytes_eq_mem_read_bytes, h7_mem]
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hctx
    exact ⟨(hget_other (.GPR 0#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0,
           (hrm _).trans h1, (hrm _).trans h2, (hrm _).trans h3, (hrm _).trans h4,
           (hrm _).trans h5, (hrm _).trans h6, (hrm _).trans h7, (hrm _).trans h8⟩
  · -- CallStackSynced for `vm.frames.pop`
    have hcd7 : r (.GPR xCallDepth) s' = BitVec.ofNat 64 vm'.frames.size := by
      rw [show vm'.frames.size = d from hpop_size, hs'_eq, r_of_w_different (by decide)]
      change r _ (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s1) = _; rw [hs2, r_of_w_same]
    have hsp7 : r (.GPR 31#5) s' = arena.spBase + BitVec.ofNat 64 (arena.spSize - 48 * vm'.frames.size) := by
      rw [show vm'.frames.size = d from hpop_size, hs'_eq, r_of_w_different (by decide)]
      change r _ (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_same]
    have hchk7 : CheckSPAlignment s' := by
      unfold CheckSPAlignment read_gpr at hchk ⊢
      simp only [BitVec.setWidth_eq] at hchk ⊢
      rw [hsp7, show vm'.frames.size = d from hpop_size]
      change Aligned spAfter 4
      rw [← hsp_pop, show ((BitVec.signExtend 64 (6#7 : BitVec 7)) <<< 3) = BitVec.ofInt 64 (16 * 3) by decide]
      exact aligned4_add_mul16 fb 3 (by rwa [← hsp_fb])
    have houter_pop : ∀ k, k ≤ d → expectedOuterLr pcToAddr rootLr vm.frames.pop k = expectedOuterLr pcToAddr rootLr vm.frames k := by
      intro k hk
      unfold expectedOuterLr
      by_cases h0 : 0 < k
      · have hle1 : k ≤ vm.frames.pop.size := by omega
        have hle2 : k ≤ vm.frames.size := by omega
        simp only [h0, hle1, hle2, _root_.and_self, ↓reduceDIte]
        rw [Array.getElem_pop]
      · simp [h0]
    have hlr7 : r (.GPR 30#5) s' = expectedOuterLr pcToAddr rootLr vm'.frames vm'.frames.size := by
      rw [show vm'.frames.size = d from hpop_size, show vm'.frames = vm.frames.pop from rfl, houter_pop d (Nat.le_refl d)]
      rw [hs'_eq, r_of_w_different (by decide)]
      change r _ (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_same]
    have hrm : ∀ a, read_mem_bytes 8 a s' = read_mem_bytes 8 a s := fun a => by
      rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.State.read_mem_bytes_eq_mem_read_bytes, h7_mem]
    have hsz_vm' : vm'.frames.size = d := hpop_size
    refine ⟨by omega, hspSz, halTop, hcd7, hsp7, hchk7, hlr7, fun k hk => ?_⟩
    have hk_d : k < d := by omega
    have hk_lt : k < vm.frames.size := by omega
    obtain ⟨r6, r7, r8, r9, r10, lr⟩ := hframes k hk_lt
    have helem : vm'.frames[k] = vm.frames[k] := by
      dsimp only [vm']; exact Array.getElem_pop hk
    rw [helem, show vm'.frames = vm.frames.pop from rfl, houter_pop k (by omega)]
    exact ⟨(hrm _).trans r6, (hrm _).trans r7, (hrm _).trans r8, (hrm _).trans r9, (hrm _).trans r10, (hrm _).trans lr⟩
  · -- ProgramLoadedAt preserved
    exact hprogAll.of_program_eq h7_prog
  · -- PC = pcToAddr frame.returnPc
    rw [hs'_eq, r_of_w_same]

/-- **Unified BPF-to-BPF `CallFrame` Push/Pop Soundness Theorem (`callFrame_push_pop_sound`):**
Universally (`∀ arena vm ver s ...`) certifies the complete internal BPF call/return protocol up to
depth `64` over **100% unmodified `LNSym` `Arm.run`**:
- At depth `63` (`frames.size + 1 ≥ 64`): `emitCallImmWords` traps directly to `.callDepthExceeded`
  with zero register or memory corruption.
- At any depth `0 ≤ frames.size < 63`: `emitCallImmWords` pushes the callee-saved frame `(r6..r10, retPc)`
  and transfers to `pcToAddr tgt`, and executing `emitExitWords` at `pcToAddr tgt` pops the frame,
  restores ALL of `r6..r10`, `xCallDepth`, `SP`, `x30`, `CallStackSynced`, and returns to `pcToAddr nextPc`! -/
theorem callFrame_push_pop_sound
    (arena : NativeArena) (pcToAddr : Nat → BitVec 64) (rootLr : BitVec 64)
    (vm : Sbpf.VmState) (s : ArmState) (callBase : BitVec 64) (words : List (BitVec 32))
    (ver : Sbpf.Version) (depthTrapRel19 okRel19 : BitVec 19) (tgtRel26 : BitVec 26)
    (tgt nextPc : Nat)
    (hdisj : NativeArenaDisjoint arena)
    (hreg : Arm64RegRel vm s)
    (hmap : GuestMemMapped arena vm.mem s)
    (hctx : CtxMetadataLoaded arena s)
    (hcs : CallStackSynced arena pcToAddr rootLr vm.frames s)
    (hprogAll : ProgramLoadedAt s arena.codeBase words)
    (hpc : r .PC s = callBase)
    (hprogCall : ProgramLoadedAt s callBase (emitCallImmWords ver depthTrapRel19 tgtRel26))
    (hprogExit : ProgramLoadedAt s (pcToAddr tgt) (emitExitWords okRel19))
    (hret : callBase + BitVec.ofNat 64 (4 * (emitCallImmWords ver depthTrapRel19 tgtRel26).length) = pcToAddr nextPc)
    (htgt : (callBase + BitVec.ofNat 64 (4 * (6 + (emitCallBumpWords ver).length))) +
              BitVec.signExtend 64 (tgtRel26 ++ 0b00#2) = pcToAddr tgt) :
    if vm.frames.size + 1 ≥ 64 then
      let s' := run 2 s
      s'.mem = s.mem ∧
      Arm64RegRel vm s' ∧
      CallStackSynced arena pcToAddr rootLr vm.frames s' ∧
      r .PC s' = (callBase + 4#64) + BitVec.signExtend 64 (depthTrapRel19 ++ 0b00#2)
    else
      let totalSteps := (emitCallImmWords ver depthTrapRel19 tgtRel26).length + 7
      let s' := run totalSteps s
      Arm64RegRel { vm with pc := nextPc } s' ∧
      r (.GPR xCu) s' = r (.GPR xCu) s ∧
      GuestMemMapped arena vm.mem s' ∧
      CtxMetadataLoaded arena s' ∧
      CallStackSynced arena pcToAddr rootLr vm.frames s' ∧
      ProgramLoadedAt s' arena.codeBase words ∧
      r .PC s' = pcToAddr nextPc := by
  have hlt64 := hcs.1
  by_cases hge : vm.frames.size + 1 ≥ 64
  · simp only [hge, ↓reduceIte]
    have h63 : vm.frames.size = 63 := by omega
    obtain ⟨hm, hr, _, _, _, hcs', _, hpc'⟩ :=
      emitCallImm_depthExceeded_lnsym_sound arena pcToAddr rootLr vm s callBase words ver depthTrapRel19 tgtRel26
        h63 hreg hmap hctx hcs hprogAll hpc hprogCall
    exact ⟨hm, hr, hcs', hpc'⟩
  · simp only [hge, ↓reduceIte]
    have hlt63 : vm.frames.size < 63 := by omega
    let newFrame : Sbpf.CallFrame := {
      savedR6 := vm.getReg 6, savedR7 := vm.getReg 7, savedR8 := vm.getReg 8,
      savedR9 := vm.getReg 9, savedR10 := vm.getReg 10, returnPc := nextPc
    }
    let vm1 : Sbpf.VmState := { vm.setReg 10 (vm.getReg 10 + callImmStackBump ver) with
                                frames := vm.frames.push newFrame, pc := tgt }
    have hpos1 : 0 < vm1.frames.size := by simp [vm1]
    have hback : vm1.frames.back! = newFrame := by simp [vm1, Array.back!]
    have hpop : vm1.frames.pop = vm.frames := by simp [vm1]
    have hregs_eq : ∀ reg : Fin 11,
        (vm1.setReg 6 newFrame.savedR6
          |>.setReg 7 newFrame.savedR7
          |>.setReg 8 newFrame.savedR8
          |>.setReg 9 newFrame.savedR9
          |>.setReg 10 newFrame.savedR10).getReg reg.val.toUInt8 =
        vm.getReg reg.val.toUInt8 := by
      intro reg
      have hsz11 := hreg.2.1
      rcases reg with ⟨rv, hrv⟩
      have hrv_u8 : rv.toUInt8.toNat = rv := by
        simp [Nat.toUInt8]; omega
      by_cases hlt6 : rv < 6
      · simp [vm1, newFrame, Sbpf.VmState.getReg, Sbpf.VmState.setReg, hrv_u8, Array.set!_eq_setIfInBounds,
              show rv < vm.regs.size by omega,
              show (6 : Nat) ≠ rv by omega, show (7 : Nat) ≠ rv by omega, show (8 : Nat) ≠ rv by omega,
              show (9 : Nat) ≠ rv by omega, show (10 : Nat) ≠ rv by omega]
      · match rv with
        | 6 | 7 | 8 | 9 | 10 =>
          simp [vm1, newFrame, Sbpf.VmState.getReg, Sbpf.VmState.setReg, Array.set!_eq_setIfInBounds,
                show 6 < vm.regs.size by omega, show 7 < vm.regs.size by omega, show 8 < vm.regs.size by omega,
                show 9 < vm.regs.size by omega, show 10 < vm.regs.size by omega]
        | 0 | 1 | 2 | 3 | 4 | 5 | _ + 11 => omega
    have hcall := emitCallImm_push_lnsym_sound arena pcToAddr rootLr vm s callBase words ver depthTrapRel19 tgtRel26 tgt nextPc
      hdisj hlt63 hreg hmap hctx hcs hprogAll hpc hprogCall hret htgt
    have hcompose : ∀ (s1 : ArmState),
        (Arm64RegRel vm1 s1 ∧
         r (.GPR xCu) s1 = r (.GPR xCu) s ∧
         GuestMemMapped arena vm1.mem s1 ∧
         CtxMetadataLoaded arena s1 ∧
         CallStackSynced arena pcToAddr rootLr vm1.frames s1 ∧
         ProgramLoadedAt s1 arena.codeBase words ∧
         s1.program = s.program ∧
         r .PC s1 = pcToAddr tgt) →
        ∀ (s2 : ArmState), s2 = run 7 s1 →
        Arm64RegRel { vm with pc := nextPc } s2 ∧
        r (.GPR xCu) s2 = r (.GPR xCu) s ∧
        GuestMemMapped arena vm.mem s2 ∧
        CtxMetadataLoaded arena s2 ∧
        CallStackSynced arena pcToAddr rootLr vm.frames s2 ∧
        ProgramLoadedAt s2 arena.codeBase words ∧
        r .PC s2 = pcToAddr nextPc := by
      intro s1 ⟨hreg1, hcu1, hmap1, hctx1, hcs1, hprogAll1, hs1_prog, hpc1⟩ s2 hs2
      have hexit := emitExit_pop_lnsym_sound arena pcToAddr rootLr vm1 s1 (pcToAddr tgt) words okRel19
        hdisj hpos1 hreg1 hmap1 hctx1 hcs1 hprogAll1 hpc1 (hprogExit.of_program_eq hs1_prog)
      have ⟨hreg2, hcu2, hmap2, hctx2, hcs2, hprogAll2, hpc2⟩ :
          Arm64RegRel
            { (vm1.setReg 6 vm1.frames.back!.savedR6
                |>.setReg 7 vm1.frames.back!.savedR7
                |>.setReg 8 vm1.frames.back!.savedR8
                |>.setReg 9 vm1.frames.back!.savedR9
                |>.setReg 10 vm1.frames.back!.savedR10) with
              frames := vm1.frames.pop, pc := vm1.frames.back!.returnPc } s2 ∧
          r (.GPR xCu) s2 = r (.GPR xCu) s1 ∧
          GuestMemMapped arena vm1.mem s2 ∧
          CtxMetadataLoaded arena s2 ∧
          CallStackSynced arena pcToAddr rootLr vm1.frames.pop s2 ∧
          ProgramLoadedAt s2 arena.codeBase words ∧
          r .PC s2 = pcToAddr vm1.frames.back!.returnPc := by
        rw [hs2]; exact hexit
      have hreg_out : Arm64RegRel { vm with pc := nextPc } s2 := by
        refine ⟨hreg2.1, hreg.2.1, fun reg => ?_⟩
        have h2 := hreg2.2.2 reg
        rw [hback] at h2
        have hg_upd : ∀ (st : Sbpf.VmState) (fs : Array Sbpf.CallFrame) (p : Nat) (r : Sbpf.Reg),
            ({ st with frames := fs, pc := p } : Sbpf.VmState).getReg r = st.getReg r := fun _ _ _ _ => rfl
        rw [hg_upd, hregs_eq reg] at h2
        have hg_lhs : ({ vm with pc := nextPc } : Sbpf.VmState).getReg reg.val.toUInt8 = vm.getReg reg.val.toUInt8 := rfl
        rw [hg_lhs]
        exact h2
      rw [hpop] at hcs2
      rw [hback] at hpc2
      exact ⟨hreg_out, hcu2.trans hcu1, hmap2, hctx2, hcs2, hprogAll2, hpc2⟩
    have hrun_eq : run ((emitCallImmWords ver depthTrapRel19 tgtRel26).length + 7) s =
        run 7 (run (emitCallImmWords ver depthTrapRel19 tgtRel26).length s) :=
      lnsym_run_add (emitCallImmWords ver depthTrapRel19 tgtRel26).length 7 s
    change Arm64RegRel { vm with pc := nextPc } (run ((emitCallImmWords ver depthTrapRel19 tgtRel26).length + 7) s) ∧ _
    rw [hrun_eq]
    exact hcompose (run (emitCallImmWords ver depthTrapRel19 tgtRel26).length s) hcall _ rfl


end CallFrameAndSyscallSim

end Trjitt.Emit.MemAndCallSim
