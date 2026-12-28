-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64SkewWholeTouched
import Trjitt.Backend.X64AbiCall
import Trjitt.Backend.X64ColdFits
import Trjitt.Tactics.OpenPrivate

/-!
# Whole-image x86-64 lazy-read non-vacuity witness

Concrete 2-account non-vacuity witness for `ExportsProved.image_x64_policy_ends`,
`ExportsProved.image_x64_skew_lazy_ends` (at `ReadMap cap`),
`X64SkewWholeTouched.image_x64_skew_lazy_touched`,
`X64SkewWholeTouched.image_x64_skew_lazy_unused_independent`, and
`X64SkewWholeTouched.image_x64_skew_lazy_closed_of_untouched`:

* Program (`24` bytes, sBPF v3; three 1-CU blocks, no cold stepper):
  `0: jeq r0, 1, +1; 1: ldxdw r0, [r1 + 0]; 2: exit`, compiled via `ExportsProved.compileFor 2`.
* Caller return address: realistic non-zero `lazyAbi.retAddr = 0x400000#64` outside `codeBase`.
* Two external accounts, BOTH starting physically soft-closed (`ro_len = 0`, `TRJITT_EXT_REGION_LAZY_READ` = 8):
  - account 0 (`0x600000000`, unread/unwritten, 8 bytes)
  - account 1 (`0x700000000`, read via `r1`, 8 bytes = `0x1122334455667788`)
* Proves:
  1. All hypotheses of `image_x64_skew_lazy_ends` (`ReadMap cap`) and `image_x64_skew_lazy_touched`
     hold with both rows physically at `len = 0#64`, and the escape clause
     `code = .outOfCompute ∧ ¬ vmF.cu ≤ 0` fails.
  2. Whole-image x86-64 execution under the real lazy host `cap` reaches a unique clean return
     `(k, m_ok)` with `exit_code = 0`, `r0 = 0x1122334455667788`, and every `X64TraceTouched`
     recording of that run MUST contain account 1 (`0x700000000#64`).
  3. Without account 1's backing (`truncExt vm0.mem 1`), guest execution faults with `.accessViolation`.
  4. Account 0 is proven unused (`¬ runReads` and `¬ runWrites`):
     - under `cutCap cap (· = 0x600000000#64)`, execution completes uniquely with
       `r0 = 0x1122334455667788` and leaves every row of account 0 physically closed
       (`len = 0#64` and raw `rd64` length word `= 0#64`);
     - under the real lazy host `cap`, replacing account 0's payload with any 8-byte `ByteArray`
       produces the exact same `exit_code`, `r0`, and non-0 memory bytes; and
     - for any `X64TraceTouched` of `m_ok` not touching `0x600000000#64`, every row of account 0
       stays physically `len = 0#64` (`rd64 m_ok.1.1.proc.mm.mem ... = 0#64`) in `m_ok` itself.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace Trjitt.Backend.X64SkewWholeWitness

open BitVec ZellicX86
open Trjitt.Sbpf Trjitt.Ir Trjitt.RunReads Trjitt.SkewReadTouched Trjitt.ExportsProved
open Trjitt.Analysis (sextOff)
open Trjitt.CAbiExports (mkAgaveConfig)
open Trjitt.EndToEnd (mkAgaveConfig_targetWf)
open Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64ServingHost.LazyReader
open Trjitt.Backend.X64EntryLive Trjitt.Backend.X64AdequacyBundle Trjitt.Backend.X64ProgramMem
open Trjitt.Backend.X64DetStep Trjitt.Backend.X64SkewWholeTouched
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64OpSimCall

/-! ## 1. Verified 3-instruction cold-free sBPF v3 program -/

/-- `jeq r0, 1, +1; ldxdw r0, [r1 + 0]; exit` (`24` bytes, sBPF v3; three 1-CU blocks, no cold stepper). -/
def progText : ByteArray := ⟨#[
  0x15, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00,
  0x79, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]⟩

def cfg : AgaveConfig := mkAgaveConfig 0x100000000 1 16 0
def checked := verifyProgramWithConfig .v3 progText 0 cfg
def prog : VerifiedProgram :=
  match verifyProgramWithConfig .v3 progText 0 cfg with
  | .ok p => p
  | .error _ => default

theorem verified : verifyProgramWithConfig .v3 progText 0 cfg = .ok prog := by
  have h : (verifyProgramWithConfig .v3 progText 0 cfg).toOption.isSome = true := by decide +kernel
  unfold prog
  generalize verifyProgramWithConfig .v3 progText 0 cfg = z at h ⊢
  cases z with
  | ok => rfl
  | error => cases h

def T : ExportsProved.Text where
  ver := .v3
  cfg := cfg
  text := progText
  entry := 0
  prog := prog
  ok := verified
  hcfg := mkAgaveConfig_targetWf 0x100000000 1 16 (by decide) (by decide) (by decide)
  small := by decide

def ir : PackedIrProg := cabiOptPass.run (liftVerifiedProgramWithRaw prog progText)
def plan : MachPlan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)

/-- Compiled x86-64 artifact for `T` under `OptPreset.full`. -/
def art : CompiledArtifact := compileFor 2 #[] (T.ir .full) (planFor (T.ir .full))

theorem art_eq_compileX64 : art = X64Emit.compileX64 (T.ir .full) (planFor (T.ir .full)) := by
  show X64Safe.compileIn #[] (T.ir .full) (X64PlannerCover.planOf (T.ir .full)) = _
  rw [X64Safe.compileIn_eq, X64PlannerCover.planIn_empty]

private abbrev inp : X64Stream.Input := drvInp plan

private def D1 : X64Emit.EmitState :=
  let st := blockIn ir inp 1 (hot ir inp 1).1
  let st := (st.markTargetHere (inp.block 1).startPc).withCb fun b => b.markPc (inp.block 1).startPc.toNat
  X64Emit.Meter.emit st (drvMeter ir inp)[1]!

private def withStub (t : X64Emit.EmitState) (m : Std.HashMap X64Emit.SharedStub UInt32) : X64Emit.EmitState :=
  match t with
  | ⟨⟨a, b, c, d, e, f, _, p, l, s⟩, cb⟩ => ⟨⟨a, b, c, d, e, f, m, p, l, s⟩, cb⟩

private theorem stub_singleton_new {t : X64Emit.EmitState} (h : t.sharedStubs = {}) :
    t.stubFor (.singleton false 8) =
      (withStub t.allocTarget.1
        (({} : Std.HashMap X64Emit.SharedStub UInt32).insert (.singleton false 8) t.allocTarget.2),
       t.allocTarget.2) := by
  rcases t with ⟨⟨a, b, c, d, e, f, m, p, l, s⟩, cb⟩
  replace h : m = {} := h; subst h
  unfold X64Emit.EmitState.stubFor X64Emit.EmitState.allocTarget withStub
  simp only [Std.HashMap.getElem?_empty, Bool.or_false]

private def stubBody (p : X64Emit.EmitState × UInt32) : X64Emit.EmitState :=
  let blk := inp.block 1
  let sl := blk.slices[0]!
  let m := (drvMeter ir inp)[1]!
  let sPc := sl.startPc.toNat
  let ePc := sl.endPc.toNat
  let cuBef := sl.cuConsumedBefore.toNat
  let h := X64Xmm.hint (drvXmm ir inp) sPc
  let refund := m.paid - (cuBef + 1)
  let st := p.1.withCb fun b =>
    let fits := decide (-256 ≤ refund) && decide (refund < 768)
    let b := if fits then b else X64CodeBuf.emitAlu64ri32 b .add X64IsaLemmas.x64Cu (Int32.ofInt refund)
    let b := X64EmitOps.emitX64WinStart b Trjitt.Emit.X64Encoder.rdx 1 0
    let b := X64CodeBuf.emitCallFixup
      (X64CodeBuf.emitMov32ri b Trjitt.Emit.X64Encoder.rcx
        (X64Emit.packColdArgs sl.startPc ((if fits then refund else 0) + 256).toNat.toUInt32)) p.2
    if fits then b else X64CodeBuf.emitAlu64ri32 b .sub X64IsaLemmas.x64Cu (Int32.ofInt refund)
  X64Emit.emitX64SliceBody ir (hotPlan inp) (X64Emit.saveWindows st h) sPc ePc m.paid cuBef
    false false false (drvXmm ir inp) (some blk.startPc.toNat)

private def X3 (m : Std.HashMap X64Emit.SharedStub UInt32) : X64Emit.EmitState :=
  (hotNext ir inp 2 (stubBody (withStub D1.allocTarget.1 m, D1.allocTarget.2), none)).1

private def hotOk (s : X64Emit.EmitState) : Bool :=
  decide (s.cb.bytes.size ≤ 2 ^ 19) &&
  (decide (s.exitStubs.size ≤ 2 ^ 16) &&
  (decide (s.faultStubs.size ≤ 2 ^ 16) &&
  (decide (s.faultDescs.size ≤ 2 ^ 16) &&
  (decide (s.coldRawPool.words.size ≤ 2 ^ 19) &&
   decide (s.coldRawPool.refs.size ≤ 2 ^ 19)))))

private theorem hot2_eq : hot ir inp 2 = (stubBody (D1.stubFor (.singleton false 8)), none) := by
  kernel_rfl

private theorem d1_empty : D1.sharedStubs = {} := by kernel_rfl

private theorem hot_eq :
    sHot ir inp = X3 (({} : Std.HashMap X64Emit.SharedStub UInt32).insert (.singleton false 8) D1.allocTarget.2) := by
  have hlen : inp.headers.size = 3 := by decide +kernel
  unfold sHot
  rw [hlen]
  change (hotNext ir inp 2 (hot ir inp 2)).1 = _
  rw [hot2_eq, stub_singleton_new d1_empty]
  rfl

private theorem x3_stubs (m : Std.HashMap X64Emit.SharedStub UInt32) : (X3 m).sharedStubs = m := by kernel_rfl
private theorem x3_deopts (m : Std.HashMap X64Emit.SharedStub UInt32) : (X3 m).coldDeopts.toList = [] := by kernel_rfl
private theorem x3_ok (m : Std.HashMap X64Emit.SharedStub UInt32) : hotOk (X3 m) = true := by kernel_rfl

theorem art_front : X64ColdFits.ColdFront ir plan := by
  let tbl := ({} : Std.HashMap X64Emit.SharedStub UInt32).insert (.singleton false 8) D1.allocTarget.2
  have hok := x3_ok tbl
  rw [← hot_eq] at hok
  simp only [hotOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hcb, hex, hfs, hfd, hpw, hpr⟩ := hok
  have hsh : (sHot ir inp).sharedStubs.size ≤ 2 ^ 8 := by
    rw [hot_eq, x3_stubs]
    exact Nat.le_trans Std.HashMap.size_insert_le (by rw [Std.HashMap.size_empty]; decide)
  have hdep : (sHot ir inp).coldDeopts.toList = [] := by rw [hot_eq, x3_deopts]
  exact X64ColdFits.front_of_hot (by decide +kernel) hcb hsh ⟨hex, hfs, hfd⟩ ⟨hpw, hpr⟩
    (by rw [hdep]; rfl) (by rw [hdep]; decide) (by decide +kernel)

theorem art_size_lt : art.code.size < 2 ^ 27 := by
  have hsz := X64ColdFits.size_of_cold art_front
  have hfits : DriverFits ir plan := X64ColdFits.fits_of_cold art_front
  rw [art_eq_compileX64]
  show (X64Emit.compileX64 ir plan).code.size < 2 ^ 27
  rw [Trjitt.Backend.X64LayoutProofs.compileX64_code]
  have hle := finalize_size_le (wf_compiled hfits) (X64Emit.compileX64CodeBuf ir plan).2
    (X64Emit.mkFixedTargets ir.numSlots).pcTable
  omega

theorem art_fits : 3 * art.code.size < 2 ^ 31 := by
  have := art_size_lt; omega

/-! ## 2. Two soft-closed external accounts (`ro_len = 0`, `flags = 8`) -/

def va0 : UInt64 := 0x600000000
def va1 : UInt64 := 0x700000000
def data0 : ByteArray := ⟨#[0xEF, 0xBE, 0xAD, 0xDE, 0x00, 0x00, 0x00, 0x00]⟩
def data1 : ByteArray := ⟨#[0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11]⟩

def guestMem : GuestMem :=
  { canonicalStackGuestMem .v3 16 with
    extRegions := #[⟨va0, data0, false⟩, ⟨va1, data1, false⟩] }

def vm0 : VmState where
  regs := #[0, va1, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000010]
  pc := 0
  cu := 10
  frames := #[]
  mem := guestMem

def vm1 : VmState :=
  { vm0 with pc := 1, cu := 9 }

def vmF : VmState :=
  { vm0 with
    regs := #[0x1122334455667788, va1, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000010]
    pc := 2
    cu := 7 }

def vm2 : VmState :=
  { vmF with cu := 8 }

def vm1_av : VmState :=
  { vm1 with cu := 8, mem := truncExt guestMem 1, faultVaddr := va1, faultLen := 8, faultKind := 1 }

theorem vm0_starts : T.Starts vm0 :=
  ⟨show 11 ≤ vm0.regs.size by decide, by decide +kernel, rfl⟩

section
deriving instance DecidableEq for MemRegion, GuestMem, VmState, StepOutcome

theorem guest_runs_ok : Sbpf.runFuel T.prog defaultSyscallHandler 10 vm0 = .halt .ok vmF := by
  decide +kernel

theorem guest_runs_cut1_av :
    ∃ v', Sbpf.runFuel T.prog defaultSyscallHandler 10 (withMem vm0 (truncExt vm0.mem 1)) = .halt .accessViolation v' :=
  ⟨vm1_av, by decide +kernel⟩

theorem guest_step0 : stepInsn T.prog defaultSyscallHandler vm0 = .cont vm1 := by
  decide +kernel

theorem guest_step1 : stepInsn T.prog defaultSyscallHandler vm1 = .cont vm2 := by
  decide +kernel

theorem guest_step2 : stepInsn T.prog defaultSyscallHandler vm2 = .halt .ok vmF := by
  decide +kernel
end

theorem guest_reads_acct1 : runReads T.prog emptyView defaultSyscallHandler 10 vm0 (.ext 1 0) := by
  unfold runReads
  right
  rw [guest_step0]
  unfold runReads stepReads
  left
  refine ⟨by decide, by decide +kernel, ?_⟩
  have hins : T.prog.insns[vm1.pc]! = some (.ldx .b8 0 1 0) := by decide +kernel
  rw [hins]
  exact ⟨.ext 1 0, by decide +kernel, 0, by decide, rfl⟩

theorem guest_not_reads_acct0 : ¬ ∃ off, runReads T.prog emptyView defaultSyscallHandler 10 vm0 (.ext 0 off) := by
  rintro ⟨off, hr⟩
  have hi0 : T.prog.insns[vm0.pc]! = some (.jcc64Imm .eq 0 1 1) := by decide +kernel
  have hi1 : T.prog.insns[vm1.pc]! = some (.ldx .b8 0 1 0) := by decide +kernel
  have hi2 : T.prog.insns[vm2.pc]! = some .exit := by decide +kernel
  have hsp1 : spotOf T.prog.cfg vm1.mem MemWidth.b8.bytes (vm1.getReg 1 + sextOff 0) = some (.ext 1 0) := by decide +kernel
  rcases hr with h0 | hr1
  · have h := h0.2.2; rw [hi0] at h; exact h
  · rw [guest_step0] at hr1
    rcases hr1 with h1 | hr2
    · have h := h1.2.2; rw [hi1] at h
      obtain ⟨q, hq, ⟨k, _, he⟩⟩ := h
      rw [hsp1] at hq; cases hq; simp [Spot.plus] at he
    · rw [guest_step1] at hr2
      rcases hr2 with h2 | hr3
      · have h := h2.2.2; rw [hi2] at h; exact h
      · rw [guest_step2] at hr3; exact hr3

theorem guest_not_writes_acct0 : ¬ ∃ off, runWrites T.prog emptyView defaultSyscallHandler 10 vm0 (.ext 0 off) := by
  rintro ⟨off, hw⟩
  have hi0 : T.prog.insns[vm0.pc]! = some (.jcc64Imm .eq 0 1 1) := by decide +kernel
  have hi1 : T.prog.insns[vm1.pc]! = some (.ldx .b8 0 1 0) := by decide +kernel
  have hi2 : T.prog.insns[vm2.pc]! = some .exit := by decide +kernel
  rcases hw with h0 | hw1
  · have h := h0.2.2; rw [hi0] at h; exact h
  · rw [guest_step0] at hw1
    rcases hw1 with h1 | hw2
    · have h := h1.2.2; rw [hi1] at h; exact h
    · rw [guest_step1] at hw2
      rcases hw2 with h2 | hw3
      · have h := h2.2.2; rw [hi2] at h; exact h
      · rw [guest_step2] at hw3; exact hw3

theorem defaultSyscallHandler_metered : SyscallsMetered defaultSyscallHandler :=
  fun _ _ _ h => nomatch h

/-! ## 3. Placement, host layout, and initial x86-64 machine state (parametric in `img`) -/

def tabAt : Addr := BitVec.ofNat 64 (2 ^ 42)
def acct0At : Addr := BitVec.ofNat 64 (2 ^ 43)
def acct1At : Addr := BitVec.ofNat 64 (2 ^ 44)

def lazyAbi : X64Abi :=
  { callAbi 1 with
    retAddr := 0x400000#64
    extPtr := tabAt
    extCount := 2 }

def lazySite : Site := ⟨X64Target.arch, lazyAbi⟩

def cap : Capacity := fun va =>
  if va = va0.toBitVec ∨ va = va1.toBitVec then 8#64 else 0#64

def shutLayout : HostLayout where
  flatPtr := fun rid => match rid with
    | .rodata => lazyAbi.rodataPtr
    | .stack => lazyAbi.stackPtr
    | .heap => lazyAbi.heapPtr
    | .input => lazyAbi.inputPtr
  opened := fun rid => openLen (getRegion guestMem rid) (lazyAbi.opened rid)
  acct := fun i => if i = 0 then acct0At else acct1At
  extPtr := tabAt
  count := 2
  ext := fun i =>
    if i = 0 then ⟨va0.toBitVec, 0#64, acct0At, 8#32⟩
    else ⟨va1.toBitVec, 0#64, acct1At, 8#32⟩
  home := fun i => if i = 0 then .ext 0 else .ext 1

def guestShape : Shape where
  flat r := .of (getRegion guestMem r)
  ext := #[⟨va0.toNat, 8, false⟩, ⟨va1.toNat, 8, false⟩]

theorem shutLayout_ok : ReadMap cap shutLayout guestMem ∧ Regions guestMem := by
  have sh : guestShape.Of guestMem := by
    refine ⟨fun _ => rfl, rfl, fun i hi => ?_⟩
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl
  have hsk := skewTableB_sound (C := cap) (L := shutLayout) sh (by decide +kernel)
  refine ⟨⟨hsk.1, fun k hk hf => ?_⟩, hsk.2⟩
  change k < 2 at hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals exact absurd hf (by decide)

theorem shutLayout_softClosed (i : Nat) (hi : i < 2) : SoftClosedRow shutLayout guestMem i := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · refine ⟨fun k hk hh => ?_, fun j k hjk hk hj hk' => ?_⟩
    · change k < 2 at hk
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact ⟨rfl, rfl⟩
      · simp [shutLayout] at hh
    · change k < 2 at hk
      obtain rfl : j = 0 := by omega
      obtain rfl : k = 1 := by omega
      simp [shutLayout] at hk'
  · refine ⟨fun k hk hh => ?_, fun j k hjk hk hj hk' => ?_⟩
    · change k < 2 at hk
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · simp [shutLayout] at hh
      · exact ⟨rfl, rfl⟩
    · change k < 2 at hk
      obtain rfl : j = 0 := by omega
      simp [shutLayout] at hj

theorem shutLayout_missed_acct1 : ¬ shutLayout.LoadHit guestMem va1 8 := by
  rintro (⟨r, _, h⟩ | ⟨k, c, h⟩)
  · cases r <;> exact absurd h (by decide +kernel)
  · have hk : k < 2 := c.lt
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals exact absurd h (by decide +kernel)

def tabWord (k : Nat) : BitVec 64 :=
  match k with
  | 0 => va0.toBitVec
  | 1 => 0#64
  | 2 => acct0At
  | 3 => 8#64
  | 4 => va1.toBitVec
  | 5 => 0#64
  | 6 => acct1At
  | 7 => 8#64
  | _ => 0#64

def tabByte (i : Nat) : Byte :=
  (tabWord (i / 8) >>> (8 * (i % 8))).setWidth 8

/-- All 10 spans mapped in initial x86-64 memory (7 standard ABI spans + ext table + 2 accounts). -/
def lazySpans : List HostSpan :=
  lazyAbi.spans (.ofMem guestMem) ++ [⟨tabAt, 64⟩, ⟨acct0At, 8⟩, ⟨acct1At, 8⟩]

def lazyContents (img : ByteArray) : List (HostSpan × (Nat → Byte)) :=
  entryContents lazyAbi img vm0 ++
    [ (⟨tabAt, 64⟩, tabByte),
      (⟨acct0At, 8⟩, fun i => (data0.get! i).toBitVec),
      (⟨acct1At, 8⟩, fun i => (data1.get! i).toBitVec) ]

def lazyByte (img : ByteArray) (x : Addr) : Byte :=
  lookupByte (lazyContents img) x

def lazyMem (img : ByteArray) : ZellicX86.Memory where
  map := mapOn (lazySpans.map pageRun) fun p =>
    some (entryMapping (inPages (lazyAbi.codeBase.toNat / 4096) (lazyAbi.codeLen / 4096) p) p.toNat)
  backings := fun i => .priv fun off => lazyByte img (BitVec.ofNat 64 (i * 4096 + off.toNat))
  files := { page := fun _ _ => 0#8, size := fun _ => 0, denyWrite := fun _ => false,
             regular := fun _ => false }
  growsDown := []
  fresh := 2 ^ 52
  cover := lazySpans.map pageRun
  covers := mapOn_covers

def lazyState (img : ByteArray) : ZellicX86.State :=
  { abiEntry lazyAbi img 0 vm0 with proc.mm.mem := lazyMem img }

theorem lazyAbi_wf : AbiWf lazyAbi := by
  have h := callAbi_wf 1 (by decide)
  exact
    { codeAligned := h.codeAligned
      codePages := h.codePages
      codeReach := h.codeReach
      stackAligned := h.stackAligned
      stackRoom := h.stackRoom
      retCanon := by decide
      placed := h.placed }

theorem lazyAbi_placed : Placed lazyAbi (.ofMem guestMem) := by
  have h := callAbi_placed 1 16 (by decide) (by decide)
  have hof : RegionLens.ofMem guestMem = ⟨0, 16, 0, 0⟩ := rfl
  rw [hof]
  exact h

theorem lazySpans_len : lazySpans.length = 10 := by decide

theorem lazySpans_canon : ∀ i (hi : i < lazySpans.length), (lazySpans[i]'hi).canonicalLa48 := by
  have key : ∀ i : Fin 10,
      (lazySpans[i.val]'(Nat.lt_of_lt_of_eq i.isLt lazySpans_len.symm)).base.toNat +
      (lazySpans[i.val]'(Nat.lt_of_lt_of_eq i.isLt lazySpans_len.symm)).len < la48UserLimit := by decide
  intro i hi
  exact key ⟨i, Nat.lt_of_lt_of_eq hi lazySpans_len⟩

theorem lazySpans_disj : ∀ i j (hi : i < lazySpans.length) (hj : j < lazySpans.length),
    i ≠ j → (lazySpans[i]'hi).disjoint (lazySpans[j]'hj) := by
  have key : ∀ i j : Fin 10, i ≠ j →
      (lazySpans[i.val]'(Nat.lt_of_lt_of_eq i.isLt lazySpans_len.symm)).base.toNat +
      (lazySpans[i.val]'(Nat.lt_of_lt_of_eq i.isLt lazySpans_len.symm)).len ≤
      (lazySpans[j.val]'(Nat.lt_of_lt_of_eq j.isLt lazySpans_len.symm)).base.toNat ∨
      (lazySpans[j.val]'(Nat.lt_of_lt_of_eq j.isLt lazySpans_len.symm)).base.toNat +
      (lazySpans[j.val]'(Nat.lt_of_lt_of_eq j.isLt lazySpans_len.symm)).len ≤
      (lazySpans[i.val]'(Nat.lt_of_lt_of_eq i.isLt lazySpans_len.symm)).base.toNat := by decide
  intro i j hi hj hne
  exact key ⟨i, Nat.lt_of_lt_of_eq hi lazySpans_len⟩ ⟨j, Nat.lt_of_lt_of_eq hj lazySpans_len⟩ (fun h => hne (congrArg Fin.val h))

theorem lazyMem_noAlias (img : ByteArray) : X86PrivNoAlias (lazyMem img) := by
  refine ⟨fun p m _ => ⟨_, rfl⟩, fun p1 p2 m1 m2 h1 h2 hb => ?_⟩
  simp only [lazyMem, mapOn] at h1 h2
  split at h1
  · split at h2
    · injection h1 with h1
      injection h2 with h2
      subst h1; subst h2
      exact BitVec.eq_of_toNat_eq hb
    · cases h2
  · cases h1

theorem lazyMem_map (img : ByteArray) (sp : HostSpan) (hmem : sp ∈ lazySpans)
    (hcan : sp.canonicalLa48) (i : Nat) (hi : i < sp.len) :
    (lazyMem img).map (pageOf (Addr.add sp.base i)) =
      some (entryMapping (inPages (lazyAbi.codeBase.toNat / 4096) (lazyAbi.codeLen / 4096) (pageOf (Addr.add sp.base i)))
        (pageOf (Addr.add sp.base i)).toNat) := by
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan
  simp only [lazyMem]
  unfold mapOn
  rw [ite_eq_left]
  refine inRuns_of_mem (List.mem_map_of_mem hmem) ?_
  rw [pageOf_toNat, addr_add_toNat _ _ (by omega)]
  have hne : sp.len ≠ 0 := by omega
  simp only [pageRun, hne, ↓reduceIte]
  omega

theorem lazyMem_readByte (img : ByteArray) (x : Addr) (e : Bool)
    (hmap : (lazyMem img).map (pageOf x) = some (entryMapping e (pageOf x).toNat)) :
    (lazyMem img).readByte x = lazyByte img x := by
  unfold ZellicX86.Memory.readByte
  rw [hmap]
  show lazyByte img (BitVec.ofNat 64 ((pageOf x).toNat * 4096 + (pageOffset x).toNat)) = _
  rw [addr_of_page]

theorem lazyMem_check (feat : Features) (img : ByteArray) (x : Addr) (e : Bool) (n : Nat) (acc : Access)
    (hmap : (lazyMem img).map (pageOf x) = some (entryMapping e n))
    (hfetch : acc = .fetch → e = true) (hwrite : acc = .write → e = false) :
    (lazyMem img).check feat 0#32 acc x = none := by
  have hallow : (entryMapping e n).allows feat acc = true := by
    cases acc <;> cases e <;> simp_all [Mapping.allows, entryMapping]
  unfold ZellicX86.Memory.check
  rw [hmap]
  show (if feat.pku && pkeyDenies 0#32 0#4 acc then some AccessFault.pkey
        else if !(entryMapping e n).allows feat acc then some AccessFault.protection else none) = none
  rw [pkeyDenies_zero, hallow]
  simp

private theorem lookupByte_getElem (l : List (HostSpan × (Nat → Byte))) (k : Nat) (hk : k < l.length)
    {x : Addr}
    (hprev : ∀ j (hj : j < k), ¬ ((l[j]'(Nat.lt_trans hj hk)).1.base.toNat ≤ x.toNat ∧
        x.toNat < (l[j]'(Nat.lt_trans hj hk)).1.base.toNat + (l[j]'(Nat.lt_trans hj hk)).1.len))
    (hcur : (l[k]'hk).1.base.toNat ≤ x.toNat ∧ x.toNat < (l[k]'hk).1.base.toNat + (l[k]'hk).1.len) :
    lookupByte l x = (l[k]'hk).2 (x.toNat - (l[k]'hk).1.base.toNat) := by
  induction l generalizing k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons p tl ih =>
    cases p with
    | mk sp f =>
      cases k with
      | zero => exact lookupByte_cons_eq hcur
      | succ k =>
        have h0 : ¬ (sp.base.toNat ≤ x.toNat ∧ x.toNat < sp.base.toNat + sp.len) :=
          hprev 0 (Nat.zero_lt_succ _)
        rw [lookupByte_cons_ne h0]
        exact ih k (Nat.lt_of_succ_lt_succ hk) (fun j hj => hprev (j + 1) (Nat.succ_lt_succ hj)) hcur

private theorem lazyContents_len (img : ByteArray) : (lazyContents img).length = 10 := rfl

private theorem lazyContents_fst (img : ByteArray) (k : Nat) (hk : k < 10) :
    ((lazyContents img)[k]'(by rw [lazyContents_len]; exact hk)).1 =
      lazySpans[k]'(by rw [lazySpans_len]; exact hk) := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem lazyByte_span (img : ByteArray) (k : Nat) (hk : k < 10) (i : Nat)
    (hi : i < (lazySpans[k]'(by show k < 10; exact hk)).len) :
    lazyByte img (Addr.add (lazySpans[k]'(by show k < 10; exact hk)).base i) =
      ((lazyContents img)[k]'(by show k < 10; exact hk)).2 i := by
  have hc := lazySpans_canon k (by show k < 10; exact hk)
  have hcur : ((lazyContents img)[k]'(by rw [lazyContents_len]; exact hk)).1.base.toNat ≤
        (Addr.add (lazySpans[k]'(by show k < 10; exact hk)).base i).toNat ∧
      (Addr.add (lazySpans[k]'(by show k < 10; exact hk)).base i).toNat <
        ((lazyContents img)[k]'(by rw [lazyContents_len]; exact hk)).1.base.toNat +
        ((lazyContents img)[k]'(by rw [lazyContents_len]; exact hk)).1.len := by
    rw [lazyContents_fst img k hk]
    exact in_span_self hi hc
  have hprev : ∀ j (hj : j < k),
      ¬ (((lazyContents img)[j]'(by rw [lazyContents_len]; omega)).1.base.toNat ≤
          (Addr.add (lazySpans[k]'(by show k < 10; exact hk)).base i).toNat ∧
         (Addr.add (lazySpans[k]'(by show k < 10; exact hk)).base i).toNat <
          ((lazyContents img)[j]'(by rw [lazyContents_len]; omega)).1.base.toNat +
          ((lazyContents img)[j]'(by rw [lazyContents_len]; omega)).1.len) := by
    intro j hj
    rw [lazyContents_fst img j (by omega)]
    exact not_in_span_of_disjoint
      (lazySpans_disj j k (by rw [lazySpans_len]; omega) (by rw [lazySpans_len]; exact hk) (by omega)) hi hc
  refine (lookupByte_getElem (lazyContents img) k (by rw [lazyContents_len]; exact hk) hprev hcur).trans ?_
  have hsub := span_add_sub hi hc
  rw [lazyContents_fst img k hk, hsub]

theorem lazy_data_map (img : ByteArray) (k : Nat) (hk : k < 10) (hk0 : k ≠ 0) (i : Nat)
    (hi : i < (lazySpans[k]'(by show k < 10; exact hk)).len) :
    (lazyMem img).map (pageOf (Addr.add (lazySpans[k]'(by show k < 10; exact hk)).base i)) =
      some (entryMapping false (pageOf (Addr.add (lazySpans[k]'(by show k < 10; exact hk)).base i)).toNat) := by
  have hc := lazySpans_canon k (by show k < 10; exact hk)
  have hmap := lazyMem_map img (lazySpans[k]'(by show k < 10; exact hk)) (List.getElem_mem _) hc i hi
  have he := inPages_data lazyAbi lazyAbi_wf.codeAligned lazyAbi_wf.codePages
    (lazySpans[k]'(by show k < 10; exact hk))
    (lazySpans_disj 0 k (by decide) (by show k < 10; exact hk) hk0.symm) hc i hi
  rw [he] at hmap
  exact hmap

theorem lazy_data_read (img : ByteArray) (k : Nat) (hk : k < 10) (hk0 : k ≠ 0) (i : Nat)
    (hi : i < (lazySpans[k]'(by show k < 10; exact hk)).len) :
    (lazyMem img).readByte (Addr.add (lazySpans[k]'(by show k < 10; exact hk)).base i) =
      ((lazyContents img)[k]'(by show k < 10; exact hk)).2 i := by
  rw [lazyMem_readByte img _ false (lazy_data_map img k hk hk0 i hi)]
  exact lazyByte_span img k hk i hi

theorem lazy_data_perm (feat : Features) (img : ByteArray) (k : Nat) (hk : k < 10) (hk0 : k ≠ 0)
    (i : Nat) (hi : i < (lazySpans[k]'(by show k < 10; exact hk)).len) (acc : Access) (hacc : acc ≠ .fetch) :
    Addr.canonical feat.la57 (Addr.add (lazySpans[k]'(by show k < 10; exact hk)).base i) = true ∧
    (lazyMem img).check feat 0#32 acc (Addr.add (lazySpans[k]'(by show k < 10; exact hk)).base i) = none :=
  ⟨HostSpan.canonicalLa48_implies_x86_canonical (lazySpans_canon k (by show k < 10; exact hk)) feat.la57 hi,
   lazyMem_check feat img _ false _ acc (lazy_data_map img k hk hk0 i hi)
     (fun h => absurd h hacc) (fun _ => rfl)⟩

theorem lazy_span_perm (feat : Features) (img : ByteArray) (k : Nat) (hk : k < 10) (hk0 : k ≠ 0)
    (acc : Access) (hacc : acc ≠ .fetch) :
    X86SpanPerm feat (lazyState img) (lazySpans[k]'(by show k < 10; exact hk)) acc := by
  intro i hi
  exact lazy_data_perm feat img k hk hk0 i hi acc hacc

theorem lazy_code_byte (feat : Features) (img : ByteArray) (i : Nat) (hi : i < lazyAbi.codeLen) :
    Addr.canonical feat.la57 (lazyAbi.codeBase.add i) = true ∧
    (lazyMem img).check feat 0#32 .fetch (lazyAbi.codeBase.add i) = none ∧
    (lazyMem img).check feat 0#32 .read (lazyAbi.codeBase.add i) = none ∧
    (lazyMem img).readByte (lazyAbi.codeBase.add i) = (img.get! i).toBitVec := by
  have hc := lazySpans_canon 0 (by decide)
  have hmap := lazyMem_map img lazyAbi.codeSpan (List.mem_cons_self ..) hc i hi
  change (lazyMem img).map (pageOf (lazyAbi.codeBase.add i)) =
    some (entryMapping (inPages (lazyAbi.codeBase.toNat / 4096) (lazyAbi.codeLen / 4096) (pageOf (lazyAbi.codeBase.add i)))
      (pageOf (lazyAbi.codeBase.add i)).toNat) at hmap
  have he := inPages_code lazyAbi lazyAbi_wf.codeAligned lazyAbi_wf.codePages hc i hi
  rw [he] at hmap
  refine ⟨HostSpan.canonicalLa48_implies_x86_canonical hc feat.la57 hi,
    lazyMem_check feat img _ true _ .fetch hmap (fun _ => rfl) (fun h => by cases h),
    lazyMem_check feat img _ true _ .read hmap (fun h => by cases h) (fun h => by cases h), ?_⟩
  rw [lazyMem_readByte img _ true hmap]
  exact lazyByte_span img 0 (by decide) i hi

theorem lazyState_mapFixed (img : ByteArray) : MapFixed (lazyMem img).map (lazyState img) where
  map := rfl
  noGrow := by
    intro p m hm
    simp only [lazyMem, mapOn] at hm
    split at hm
    · injection hm with hm; subst hm; rfl
    · cases hm
  priv := fun p m hm => (lazyMem_noAlias img).1 p m hm
  noSig := fun _ => rfl
  unkill := rfl
  pend := ⟨rfl, rfl⟩

theorem lazyMem_noExecOutside (img : ByteArray) :
    NoExecOutside X64Target.arch.profile.feat (oracleEnv lazyAbi) (lazyMem img).map := by
  intro pc hout
  simp only [lazyMem, mapOn]
  cases hm : (if inRuns (List.map pageRun lazySpans) (BitVec.toNat (pageOf pc)) = true then
      some (entryMapping (inPages (lazyAbi.codeBase.toNat / 4096) (lazyAbi.codeLen / 4096) (pageOf pc))
        (pageOf pc).toNat)
    else none) with
  | none => trivial
  | some m =>
    split at hm
    · injection hm with hm; subst hm
      have hnot : inPages (lazyAbi.codeBase.toNat / 4096) (lazyAbi.codeLen / 4096) (pageOf pc) = false := by
        unfold inPages
        rw [pageOf_toNat]
        change ¬ (lazyAbi.codeBase.toNat ≤ pc.toNat ∧ pc.toNat < lazyAbi.codeBase.toNat + lazyAbi.codeLen) at hout
        have hal := lazyAbi_wf.codeAligned
        have hpg := lazyAbi_wf.codePages
        exact decide_eq_false (by omega)
      rw [hnot]
      rfl
    · cases hm

theorem lazy_ctx_word (img : ByteArray) {k : Nat} (hk : k < 35) :
    load64 (lazyMem img) (lazyAbi.ctx.add (8 * k)) = ctxWord lazyAbi vm0 k := by
  apply load64_of_bytes
  intro j hj
  rw [addr_add_add]
  have h := lazy_data_read img 1 (by decide) (by decide) (8 * k + j) (show 8 * k + j < 2328 by omega)
  have hd : (8 * k + j) / 8 = k := by omega
  have hm : (8 * k + j) % 8 = j := by omega
  refine h.trans ?_
  show ctxByte lazyAbi vm0 (8 * k + j) = _
  rw [ctxByte, hd, hm]

theorem lazy_tab_word (img : ByteArray) {k : Nat} (hk : k < 8) :
    rd64 (lazyMem img) (tabAt.add (8 * k)) = tabWord k := by
  apply load64_of_bytes
  intro j hj
  rw [addr_add_add]
  have h := lazy_data_read img 7 (by decide) (by decide) (8 * k + j) (show 8 * k + j < 64 by omega)
  have hd : (8 * k + j) / 8 = k := by omega
  have hm : (8 * k + j) % 8 = j := by omega
  refine h.trans ?_
  show tabByte (8 * k + j) = _
  rw [tabByte, hd, hm]

theorem lazy_tab_u32 (img : ByteArray) {k : Nat} (hk : k < 8) :
    rd32 (lazyMem img) (tabAt.add (8 * k)) = (tabWord k).setWidth 32 := by
  have hb : readBytes (lazyMem img) (tabAt.add (8 * k)) 4 = toBytesLE ((tabWord k).setWidth 32) 4 := by
    apply List.ext_getElem
    · simp [readBytes, byteAddrs, toBytesLE]
    · intro j h1 _
      have hj : j < 4 := by simpa [readBytes, byteAddrs] using h1
      simp only [readBytes, byteAddrs, toBytesLE, List.getElem_map, List.getElem_range]
      rw [addr_add_add]
      have h := lazy_data_read img 7 (by decide) (by decide) (8 * k + j) (show 8 * k + j < 64 by omega)
      have hd : (8 * k + j) / 8 = k := by omega
      have hm : (8 * k + j) % 8 = j := by omega
      refine h.trans ?_
      show tabByte (8 * k + j) = _
      rw [tabByte, hd, hm]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hb, show 8 * j + b < 32 by omega]
  unfold rd32
  rw [hb, ofBytesLE_toBytesLE_32]

theorem lazy_mapped (img : ByteArray) :
    GuestMapped .v3 X64Target.arch.profile.feat (oracleEnv lazyAbi) shutLayout guestMem (lazyState img) (ReadMap cap) := by
  have hok := shutLayout_ok
  have w := fun {k : Nat} (hk : k < 35) => lazy_ctx_word img hk
  have ownIdx : ∀ sp, shutLayout.Owns guestMem sp →
      ∃ idx : Nat, 3 ≤ idx ∧ ∃ hi : idx < 10, sp = lazySpans[idx]'(by show idx < 10; exact hi) := by
    intro sp ho
    cases ho with
    | flat r =>
      cases r with
      | rodata => exact ⟨3, by decide, by decide, rfl⟩
      | stack  => exact ⟨4, by decide, by decide, rfl⟩
      | heap   => exact ⟨5, by decide, by decide, rfl⟩
      | input  => exact ⟨6, by decide, by decide, rfl⟩
    | table => exact ⟨7, by decide, by decide, rfl⟩
    | ext i hi =>
      change i < 2 at hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ⟨8, by decide, by decide, rfl⟩
      · exact ⟨9, by decide, by decide, rfl⟩
  refine
    { flat_vaddr := hok.2.flat_vaddr
      flat_size := hok.2.flat_size
      rodata_vaddr := rfl
      rodata_ro := rfl
      rodata_nowrap := by decide
      rodata_low := by decide
      rodata_size := by decide
      leave := fun h => absurd ((w (k := 24) (by decide)).symm.trans h) (by decide)
      flat_ptr := fun rid => by
        cases rid with
        | rodata => exact w (k := 13) (by decide)
        | stack  => exact w (k := 15) (by decide)
        | heap   => exact w (k := 17) (by decide)
        | input  => exact w (k := 19) (by decide)
      flat_len := fun rid => by
        cases rid with
        | rodata => exact w (k := 14) (by decide)
        | stack  => exact w (k := 16) (by decide)
        | heap   => exact w (k := 18) (by decide)
        | input  => exact w (k := 20) (by decide)
      flat_wptr := fun rid hr => by
        cases rid with
        | rodata => exact absurd rfl hr
        | stack  => exact w (k := 25) (by decide)
        | heap   => exact w (k := 27) (by decide)
        | input  => exact w (k := 29) (by decide)
      flat_wlen := fun rid hr => by
        cases rid with
        | rodata => exact absurd rfl hr
        | stack  => exact w (k := 26) (by decide)
        | heap   => exact w (k := 28) (by decide)
        | input  => exact w (k := 30) (by decide)
      flat_sync := fun rid i hi => by
        cases rid with
        | rodata => exact absurd hi (Nat.not_lt_zero _)
        | heap => exact absurd hi (Nat.not_lt_zero _)
        | input => exact absurd hi (Nat.not_lt_zero _)
        | stack => exact lazy_data_read img 4 (by decide) (by decide) i hi
      flat_write := fun rid hw => by
        cases rid with
        | rodata => exact absurd hw (by decide)
        | stack => exact lazy_span_perm _ img 4 (by decide) (by decide) .write (by decide)
        | heap => exact lazy_span_perm _ img 5 (by decide) (by decide) .write (by decide)
        | input => exact lazy_span_perm _ img 6 (by decide) (by decide) .write (by decide)
      ext_count := w (k := 34) (by decide)
      ext_ptr := w (k := 33) (by decide)
      ext_ptr_ne := fun _ => by decide
      ext_at := fun k hk => by
        change k < 2 at hk
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        · refine ⟨?_, ?_, ?_, ?_⟩
          · exact lazy_tab_word img (k := 0) (by decide)
          · rw [addr_add_add]; exact lazy_tab_word img (k := 1) (by decide)
          · rw [addr_add_add]; exact lazy_tab_word img (k := 2) (by decide)
          · rw [addr_add_add]; exact lazy_tab_u32 img (k := 3) (by decide)
        · refine ⟨?_, ?_, ?_, ?_⟩
          · exact lazy_tab_word img (k := 4) (by decide)
          · rw [addr_add_add]; exact lazy_tab_word img (k := 5) (by decide)
          · rw [addr_add_add]; exact lazy_tab_word img (k := 6) (by decide)
          · rw [addr_add_add]; exact lazy_tab_u32 img (k := 7) (by decide)
      ext_ok := hok.1
      policy_ok := inferInstance
      ext_write := fun k hk hf => by
        change k < 2 at hk
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        all_goals exact absurd hf (by decide)
      ext_sync := fun i hi j hj => by
        change i < 2 at hi
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact lazy_data_read img 8 (by decide) (by decide) j hj
        · exact lazy_data_read img 9 (by decide) (by decide) j hj
      ext_sorted := hok.2.ext_sorted
      ext_nowrap := hok.2.ext_nowrap
      ext_flat_disj := hok.2.ext_flat_disj
      owned_canon := fun sp ho => by
        obtain ⟨idx, _, hi, rfl⟩ := ownIdx sp ho
        exact lazySpans_canon idx (by show idx < 10; exact hi)
      owned_read := fun sp ho => by
        obtain ⟨idx, h3, hi, rfl⟩ := ownIdx sp ho
        exact lazy_span_perm _ img idx hi (by omega) .read (by decide)
      owned_sep := fun sp ho => by
        obtain ⟨idx, h3, hi, rfl⟩ := ownIdx sp ho
        exact ⟨lazySpans_disj idx 1 (by show idx < 10; exact hi) (by decide) (by omega),
               lazySpans_disj idx 2 (by show idx < 10; exact hi) (by decide) (by omega),
               lazySpans_disj idx 0 (by show idx < 10; exact hi) (by decide) (by omega)⟩
      owned_nonnull := fun sp ho hne => by
        obtain ⟨idx, _, hi, rfl⟩ := ownIdx sp ho
        have key : ∀ i : Fin 10, (lazySpans[i.val]'(by show i.val < 10; exact i.isLt)).base ≠ 0 := by decide
        exact key ⟨idx, hi⟩
      apart := fun o o' ho ho' hne => by
        let tag : Owner → Nat
          | .flat .rodata => 3 | .flat .stack => 4 | .flat .heap => 5 | .flat .input => 6
          | .table => 7 | .ext 0 => 8 | .ext _ => 9
        have ht : ∀ q : Owner, q.Valid guestMem → ∃ hi : tag q < 10, span shutLayout guestMem q = lazySpans[tag q]'(by show tag q < 10; exact hi) := by
          intro q hq
          cases q with
          | flat r => cases r <;> exact ⟨by decide, rfl⟩
          | table => exact ⟨by decide, rfl⟩
          | ext i =>
            change i < 2 at hq
            obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
            · exact ⟨by decide, rfl⟩
            · exact ⟨by decide, rfl⟩
        have htag_inj : ∀ q q' : Owner, q.Valid guestMem → q'.Valid guestMem → tag q = tag q' → q = q' := by
          intro q q' hq hq' he
          cases q with
          | flat r =>
            cases q' with
            | flat r' => cases r <;> cases r' <;> first | rfl | exact absurd he (by decide)
            | table => cases r <;> exact absurd he (by decide)
            | ext j =>
              change j < 2 at hq'; obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
              all_goals (cases r <;> exact absurd he (by decide))
          | table =>
            cases q' with
            | flat r' => cases r' <;> exact absurd he (by decide)
            | table => rfl
            | ext j =>
              change j < 2 at hq'; obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
              all_goals exact absurd he (by decide)
          | ext i =>
            change i < 2 at hq; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
            all_goals
              cases q' with
              | flat r' => cases r' <;> exact absurd he (by decide)
              | table => exact absurd he (by decide)
              | ext j =>
                change j < 2 at hq'; obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
                all_goals first | rfl | exact absurd he (by decide)
        have hne_tag : tag o ≠ tag o' := fun heq => hne (htag_inj o o' ho ho' heq)
        obtain ⟨hi1, e1⟩ := ht o ho
        obtain ⟨hi2, e2⟩ := ht o' ho'
        rw [e1, e2]
        exact lazySpans_disj (tag o) (tag o') (by show tag o < 10; exact hi1) (by show tag o' < 10; exact hi2) hne_tag }

theorem shutLayout_servable (img : ByteArray) :
    shutLayout.Servable X64Target.arch.profile.feat (oracleEnv lazyAbi) guestMem (lazyState img) := by
  refine ⟨fun _ => ⟨0, 0⟩, fun i _ hpen => ?_, fun i _ _ _ _ hpen _ => ?_⟩
  · obtain ⟨k, hk, _, hf⟩ := hpen
    change k < 2 at hk
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals exact absurd hf (by decide)
  · obtain ⟨k, hk, _, hf⟩ := hpen
    change k < 2 at hk
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals exact absurd hf (by decide)

theorem lazy_abiCall {img : ByteArray} (hs : img.size < lazyAbi.codeLen) :
    AbiCall X64Target.arch.profile lazyAbi img .v3 cfg vm0 (lazyState img) (ReadMap cap) := by
  have hret : load64 (lazyMem img) lazyAbi.callerRsp = lazyAbi.retAddr := by
    apply load64_of_bytes
    intro j hj
    rw [X64Abi.callerRsp, addr_add_add]
    have h := lazy_data_read img 2 (by decide) (by decide) (lazyAbi.stackDepth + j)
      (show lazyAbi.stackDepth + j < lazyAbi.stackDepth + 8 by omega)
    refine h.trans ?_
    show stackByte lazyAbi (lazyAbi.stackDepth + j) = _
    rw [stackByte, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  refine
    { wf := lazyAbi_wf
      room := by show 264 + 112 * 1 + 304 ≤ 112 * 1 + 4088; decide
      pre :=
        { env :=
            { imgFits := Nat.le_of_lt hs
              loaded := fun i hi => by
                obtain ⟨h1, h2, _, h4⟩ := lazy_code_byte X64Target.arch.profile.feat img i (by omega)
                refine ⟨h1, ?_, h4⟩
                change (Memory.check X64Target.arch.profile.feat 0#32 (lazyMem img) .fetch (lazyAbi.codeBase.add i)).isNone = true
                rw [h2]; rfl
              noAlias := lazyMem_noAlias img
              ctxR := lazy_span_perm _ img 1 (by decide) (by decide) .read (by decide)
              ctxW := lazy_span_perm _ img 1 (by decide) (by decide) .write (by decide)
              stackR := lazy_span_perm _ img 2 (by decide) (by decide) .read (by decide)
              stackW := lazy_span_perm _ img 2 (by decide) (by decide) .write (by decide)
              tf := rfl
              ac := rfl
              shstk := rfl }
          rip := rfl
          rdi := rfl
          rsp := rfl
          ret := hret
          rbx := rfl
          rbp := rfl
          r12 := rfl
          r13 := rfl
          r14 := rfl
          r15 := rfl
          ctx := ⟨fun k hk => lazy_ctx_word img hk⟩ }
      df := rfl
      codeR := fun i hi => by
        obtain ⟨h1, _, h3, _⟩ := lazy_code_byte X64Target.arch.profile.feat img i hi
        exact ⟨h1, h3⟩
      placed := lazyAbi_placed
      memory := ⟨shutLayout, ⟨rfl, rfl, rfl, rfl⟩, lazy_mapped img, shutLayout_servable img⟩
      tramp := by
        have ht : (oracleEnv lazyAbi).tramp (lazyMem img) = 0x500000#64 := lazy_ctx_word img (k := 22) (by decide)
        refine ⟨?_, ?_, ?_⟩
        · change (oracleEnv lazyAbi).tramp (lazyMem img) ≠ 0; rw [ht]; decide
        · change Addr.canonical X64Target.arch.profile.feat.la57 ((oracleEnv lazyAbi).tramp (lazyMem img)) = true; rw [ht]; decide
        · change ¬ (lazyAbi.codeBase.toNat ≤ ((oracleEnv lazyAbi).tramp (lazyMem img)).toNat ∧ _); rw [ht]; show ¬ (2 ^ 32 ≤ 0x500000 ∧ _); omega }

/-! ## 4. Concrete whole-image x86-64 non-vacuity witness -/

theorem x64_whole_image_lazy_witness :
    let hfits_len : art.code.size ≤ lazyAbi.codeLen := by
      have := art_size_lt; show art.code.size ≤ 2 ^ 31 - 4096; omega
    let hroom : X64OpSimCall.StackRoom lazyAbi T.cfg := by
      show 264 + 112 * 1 + 304 ≤ 112 * 1 + 4088; decide
    let host := concreteX64Host (s := lazySite) (art := art) (ver := T.ver) (cfg := T.cfg) cap
      defaultSyscallHandler_registerSyscalls.memory lazyAbi_wf hroom hfits_len (fun h => nomatch h)
    let hostCut0 := concreteX64Host (s := lazySite) (art := art) (ver := T.ver) (cfg := T.cfg)
      (cutCap cap (· = va0.toBitVec))
      defaultSyscallHandler_registerSyscalls.memory lazyAbi_wf hroom hfits_len (fun h => nomatch h)
    let m₀ : HostedState := ((lazyState art.code, 0), .of vm0)
    -- (1) Both external account rows start physically closed (ro_len = 0, flags = 8), and account 1 misses fast load:
    rd64 m₀.1.1.proc.mm.mem (tabAt.add 8) = 0#64 ∧
    rd64 m₀.1.1.proc.mm.mem (tabAt.add 40) = 0#64 ∧
    ¬ shutLayout.LoadHit vm0.mem va1 8 ∧
    -- (2) Escape clause fails, and without account 1's lazy backing the guest faults (.accessViolation):
    ¬ (ExitCode.ok = .outOfCompute ∧ ¬ vmF.cu ≤ 0) ∧
    (∃ v', Sbpf.runFuel T.prog defaultSyscallHandler 10 (withMem vm0 (truncExt vm0.mem 1)) = .halt .accessViolation v') ∧
    -- (3) Whole-image compiled execution under `ExportsProved.image_x64_skew_lazy_ends` (`ReadMap cap`)
    --     at realistic non-zero `retAddr = 0x400000` reaches a unique clean return `(k, m_ok)`
    --     with `r0 = 0x1122334455667788` and MUST open read account 1:
    (∃ k m_ok, 1 ≤ k ∧ StepN host.machine k m₀ m_ok ∧
      atCleanReturn lazyAbi m_ok.1.1 ∧
      (∀ k' m', StepN host.machine k' m₀ m' → atCleanReturn lazyAbi m'.1.1 → m' = m_ok ∧ k' = k) ∧
      readExitCode lazyAbi m_ok.1.1 = 0 ∧
      readRetR0 lazyAbi m_ok.1.1 = 0x1122334455667788 ∧
      HostReads lazyAbi vmF.mem m_ok.1.1 (ReadMap cap) ∧ m_ok.2 = .of vmF ∧
      (∃ Touched, X64TraceTouched X64Target.arch cap (oracleEnv lazyAbi) host.call Touched k m₀ m_ok) ∧
      (∀ Touched, X64TraceTouched X64Target.arch cap (oracleEnv lazyAbi) host.call Touched k m₀ m_ok →
        Touched va1.toBitVec) ∧
      -- (3b) Bridge directly to `m_ok`: if `Touched` does not touch unread account 0, row 0
      --      stays physically `len = 0#64` (`rd64 ... = 0#64`) in `m_ok`'s own memory:
      (∀ Touched, X64TraceTouched X64Target.arch cap (oracleEnv lazyAbi) host.call Touched k m₀ m_ok →
        ¬ Touched va0.toBitVec →
        ∃ L_ok,
          AccountsAt (fun k e => e.At m_ok.1.1.proc.mm.mem (Addr.add ((oracleEnv lazyAbi).field64 m_ok.1.1.proc.mm.mem 0x108) (32 * k)))
            m_ok.1.1.proc.mm.mem.readByte ((oracleEnv lazyAbi).field64 m_ok.1.1.proc.mm.mem 0x110) (truncExt vmF.mem 0) L_ok
            (ReadMap (cutCap cap (· = va0.toBitVec))) ∧
          ∀ r, r < L_ok.count → L_ok.home r = .ext 0 →
            (L_ok.ext r).len = 0#64 ∧
            rd64 m_ok.1.1.proc.mm.mem ((Addr.add ((oracleEnv lazyAbi).field64 m_ok.1.1.proc.mm.mem 0x108) (32 * r)).add 8) = 0#64)) ∧
    -- (4a) Under `cutCap` on unused account 0 (derived from `¬ runReads ∧ ¬ runWrites`),
    --      execution completes uniquely with `r0 = 0x1122334455667788` and leaves account 0 physically closed:
    (∃ k₂ m_cut, 1 ≤ k₂ ∧ StepN hostCut0.machine k₂ m₀ m_cut ∧
      atCleanReturn lazyAbi m_cut.1.1 ∧
      readExitCode lazyAbi m_cut.1.1 = 0 ∧
      readRetR0 lazyAbi m_cut.1.1 = 0x1122334455667788 ∧
      ∃ L_cut,
        AccountsAt (fun k e => e.At m_cut.1.1.proc.mm.mem (Addr.add ((oracleEnv lazyAbi).field64 m_cut.1.1.proc.mm.mem 0x108) (32 * k)))
          m_cut.1.1.proc.mm.mem.readByte ((oracleEnv lazyAbi).field64 m_cut.1.1.proc.mm.mem 0x110) (truncExt vmF.mem 0) L_cut
          (ReadMap (cutCap cap (· = va0.toBitVec))) ∧
        ∀ r, r < L_cut.count → L_cut.home r = .ext 0 →
          (L_cut.ext r).len = 0#64 ∧
          rd64 m_cut.1.1.proc.mm.mem ((Addr.add ((oracleEnv lazyAbi).field64 m_cut.1.1.proc.mm.mem 0x108) (32 * r)).add 8) = 0#64) ∧
    -- (4b) Real-host byte-independence: replacing unread account 0's bytes with any 8-byte `bs`
    --      yields the exact same `exitCode`, `r0`, and non-0 memory bytes under the real host `cap`:
    (∀ (bs : ByteArray) (m₀_bs : HostedState),
      bs.size = 8 →
      Entered host (withMem vm0 (replaceExt vm0.mem 0 bs)) m₀_bs →
      ∃ (k_bs : Nat) (m_bs : HostedState) (vmF_bs : VmState), 1 ≤ k_bs ∧ StepN host.machine k_bs m₀_bs m_bs ∧
        atCleanReturn lazyAbi m_bs.1.1 ∧
        readExitCode lazyAbi m_bs.1.1 = 0 ∧
        readRetR0 lazyAbi m_bs.1.1 = 0x1122334455667788 ∧
        HostReads lazyAbi vmF_bs.mem m_bs.1.1 (ReadMap cap) ∧ m_bs.2 = .of vmF ∧
        (∀ p, (∀ o, p ≠ .ext 0 o) → byteAt vmF_bs.mem p = byteAt vmF.mem p) ∧
        (∀ o, byteAt vmF_bs.mem (.ext 0 o) = byteAt (replaceExt vm0.mem 0 bs) (.ext 0 o))) := by
  intro hfits_len hroom host hostCut0 m₀
  have hlt : art.code.size < lazyAbi.codeLen := by
    have := art_size_lt; show art.code.size < 2 ^ 31 - 4096; omega
  have hRetOut : ¬ (lazyAbi.codeBase.toNat ≤ lazyAbi.retAddr.toNat ∧ lazyAbi.retAddr.toNat < lazyAbi.codeBase.toNat + lazyAbi.codeLen) := by
    show ¬ (2 ^ 32 ≤ 0x400000 ∧ _); omega
  have hstack : X64ProgramSim.StackOk T.ver T.cfg vm0 :=
    ⟨rfl, by decide, ⟨by decide, by decide, by decide⟩⟩
  have hunits : UnitsOk vm0 := ⟨by decide, by decide⟩
  have hEnt : Entered host vm0 m₀ :=
    ⟨lazy_abiCall hlt, rfl, hstack, hunits⟩
  obtain ⟨k, m_ok, hk, hstep, hret, huniq, hreads, hHR, hside, hExT, hSound⟩ :=
    image_x64_skew_lazy_touched cap T .full (order := #[]) (s := lazySite)
      hRetOut art_fits
      defaultSyscallHandler_targetWf defaultSyscallHandler_registerSyscalls.memory
      defaultSyscallHandler_metered lazyAbi_wf hroom hfits_len (fun h => nomatch h)
      vm0_starts (lazyState_mapFixed art.code) (lazyMem_noExecOutside art.code)
      hEnt guest_runs_ok
  obtain ⟨⟨k₂, m_cut, hk₂, hstep₂, hret₂, _, hreads₂, _, _, L_cut, hAcc, hZero0⟩, hIndep⟩ :=
    image_x64_skew_lazy_unused_independent cap T .full (order := #[]) (s := lazySite)
      hRetOut art_fits
      defaultSyscallHandler_targetWf defaultSyscallHandler_registerSyscalls.memory
      defaultSyscallHandler_metered lazyAbi_wf hroom hfits_len (fun h => nomatch h)
      vm0_starts (lazyState_mapFixed art.code) (lazyMem_noExecOutside art.code) hEnt
      ⟨rfl, rfl, rfl, rfl⟩ (lazy_mapped art.code) (shutLayout_servable art.code)
      (defaultSyscallHandler_unusedSys 0) defaultSyscallHandler_sysLike
      (by decide) (by decide) (shutLayout_softClosed 0 (by decide))
      guest_runs_ok guest_not_reads_acct0 guest_not_writes_acct0
  refine ⟨?_, ?_, shutLayout_missed_acct1, (fun ⟨h, _⟩ => by cases h), guest_runs_cut1_av,
    ⟨k, m_ok, hk, hstep, hret, huniq, hreads.exit (by decide), hreads.r0 rfl, hHR, hside, hExT,
      fun Touched hTr => ?_, fun Touched hTr hnot => ?_⟩,
    ⟨k₂, m_cut, hk₂, hstep₂, hret₂, hreads₂.exit (by decide), hreads₂.r0 rfl, L_cut, hAcc, hZero0⟩,
    fun bs m₀_bs hbs hEnt_bs => ?_⟩
  · exact lazy_tab_word art.code (k := 1) (by decide)
  · exact lazy_tab_word art.code (k := 5) (by decide)
  · exact hSound Touched hTr shutLayout 1 emptyView ⟨rfl, rfl, rfl, rfl⟩
      (lazy_mapped art.code) (shutLayout_servable art.code)
      (defaultSyscallHandler_truncSys 1) (by decide) (by decide)
      (shutLayout_softClosed 1 (by decide)) ⟨0, guest_reads_acct1⟩
  · exact (image_x64_skew_lazy_closed_of_untouched cap T .full (order := #[]) (s := lazySite)
      hRetOut art_fits
      defaultSyscallHandler_targetWf defaultSyscallHandler_registerSyscalls.memory
      defaultSyscallHandler_metered lazyAbi_wf hroom hfits_len (fun h => nomatch h)
      vm0_starts (lazyState_mapFixed art.code) (lazyMem_noExecOutside art.code) hEnt
      ⟨rfl, rfl, rfl, rfl⟩ (lazy_mapped art.code) (shutLayout_servable art.code)
      (defaultSyscallHandler_unusedSys 0) defaultSyscallHandler_sysLike
      (by decide) (by decide) (shutLayout_softClosed 0 (by decide))
      guest_runs_ok guest_not_reads_acct0 guest_not_writes_acct0 hTr hret hnot).2
  · obtain ⟨k_bs, m_bs, vmF_bs, hk_bs, hs_bs, hr_bs, hre_bs, hHR_bs, hsd_bs, hne_bs, heq_bs⟩ :=
      hIndep bs m₀_bs (hbs.trans (by decide)) hEnt_bs
    exact ⟨k_bs, m_bs, vmF_bs, hk_bs, hs_bs, hr_bs, hre_bs.exit (by decide), hre_bs.r0 rfl, hHR_bs, hsd_bs, hne_bs, heq_bs⟩

#trjitt_verify_axioms x64_whole_image_lazy_witness

end Trjitt.Backend.X64SkewWholeWitness
