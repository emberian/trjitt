-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64SkewWholeTouched
import Trjitt.Backend.Arm64AbiCall
import Trjitt.Backend.Arm64HelperWords
import Trjitt.Backend.Arm64ColdCore
import Trjitt.Backend.Arm64ColdStub
import Trjitt.Tactics.OpenPrivate

/-!
# Whole-image ARM64 lazy-read non-vacuity witness

Concrete 2-account non-vacuity witness for `ExportsProved.image_arm64_skew_lazy_ends`,
`Arm64SkewWholeTouched.image_arm64_skew_lazy_touched`,
`Arm64SkewWholeTouched.image_arm64_skew_lazy_unused_independent`, and
`Arm64SkewWholeTouched.image_arm64_skew_lazy_closed_of_untouched`:

* Program (`24` bytes, sBPF v3): `jeq r0, 1, +1; ldxdw r0, [r1 + 0]; exit`, compiled via `ExportsProved.compileFor 1`.
* Caller return address: realistic non-zero `site.ra = 0x400000#64` outside `env.code`.
* Two external accounts, BOTH starting physically soft-closed (`ro_len = 0`, `TRJITT_EXT_REGION_LAZY_READ` = 8):
  - account 0 (`0x600000000`, unread/unwritten, 8 bytes)
  - account 1 (`0x700000000`, read via `r1`, 8 bytes = `0x1122334455667788`)
* Proves:
  1. All hypotheses of `image_arm64_skew_lazy_ends` and `image_arm64_skew_lazy_touched` hold with
     both rows physically at `len = 0#64`, and the escape clause `code = .outOfCompute ∧ ¬ vmF.cu ≤ 0` fails.
  2. Whole-image execution under the real lazy host `cap` reaches a unique clean return `(k, m_ok)`
     with `exit_code = 0`, `r0 = 0x1122334455667788`, and every `TraceTouched` recording of that
     run MUST contain account 1 (`0x700000000#64`).
  3. Without account 1's backing (`truncExt vm0.mem 1`), guest execution fails with `.accessViolation`.
  4. Account 0 is proven unused (`¬ runReads` and `¬ runWrites`):
     - under `cutCap cap (· = 0x600000000#64)`, execution completes uniquely with
       `r0 = 0x1122334455667788` and leaves every row of account 0 physically closed
       (`len = 0#64` and raw table length word `= 0#64`);
     - under the real lazy host `cap`, replacing account 0's payload with any 8-byte `ByteArray`
       produces the exact same `exit_code`, `r0`, and non-0 memory bytes; and
     - for any `TraceTouched` of `m_ok` not touching `0x600000000#64`, every row of account 0
       stays physically `len = 0#64` (`read_mem_bytes 8 ... m_ok.1 = 0#64`) in `m_ok` itself.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

namespace Trjitt.Backend.Arm64SkewWholeWitness

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Analysis Trjitt.RunReads Trjitt.SkewReadTouched Trjitt.ExportsProved
open Trjitt.CAbiExports (mkAgaveConfig)
open Trjitt.EndToEnd (mkAgaveConfig_targetWf)
open Trjitt.Tactics.LnsymSim
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64MemCallProofs (AtWord imageWords)
open Trjitt.Backend.Arm64Driver (ImageAt)
open Trjitt.Backend.Arm64SlowMem (writeWords_other)
open Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64AdequacyBundle
open Trjitt.Backend.Arm64Adequacy (contextWord writeWords read_writeWords
  writeWords_program r_writeWords)
open Trjitt.Backend.Arm64Call (AbiCall)
open Trjitt.Backend.Arm64SkewWholeTouched
open Trjitt.Backend.X64HostOracle (HostLayout HostSide ExtEntry Capacity SkewTableOk Shape
  skewTableB_sound guestDisjoint)
open Trjitt.Backend.X64Adequacy (openLen)
open Trjitt.Backend.X64AdequacyBundle (stackOk_canonical)
open Trjitt.Backend.Arm64IsaLemmas (xCtx)

/-! ## 1. Verified 2-instruction sBPF v3 program -/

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

/-- Evaluated 3-slot `PackedIrProg` for `T.ir .full` so `Arm64Driver.fin` does not re-reduce the
    optimizer pipeline inside the kernel. -/
private def sameB (p q : PackedIrProg) : Bool :=
  decide (p.version = q.version) && decide (p.cfg = q.cfg) && decide (p.entryPc = q.entryPc) &&
    decide (p.numSlots = q.numSlots) && decide (p.slots = q.slots) &&
    decide (p.leaders.numBits = q.leaders.numBits) && decide (p.leaders.bytes = q.leaders.bytes) &&
    decide (p.rawText = q.rawText)

private theorem same_of {p q : PackedIrProg} (h : sameB p q = true) : p = q := by
  simp only [sameB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  obtain ⟨v, c, e, n, s, ⟨b, l⟩, r⟩ := p
  obtain ⟨v', c', e', n', s', ⟨b', l'⟩, r'⟩ := q
  dsimp only at *
  subst h1 h2 h3 h4 h5 h6 h7 h8; rfl

def irLit : PackedIrProg :=
  { version := .v3, cfg := cfg, entryPc := 0, numSlots := 3, rawText := progText
    leaders := { numBits := 3, bytes := ⟨#[7]⟩ }
    slots := ⟨#[
      11, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
      25, 6, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ }

theorem ir_same : sameB (T.ir .full) irLit = true := by kernel_rfl
theorem ir_eq : T.ir .full = irLit := same_of ir_same

/-- Compiled ARM64 artifact for `T` under `OptPreset.full`. -/
abbrev art : CompiledArtifact := compileFor 1 #[] (T.ir .full) (planFor (T.ir .full))

private def coldLitOk (pl : MachPlan) (c : Arm64Driver.ColdSt) : Bool :=
  decide (pl.version = .v3) && decide (pl.cfg = cfg) &&
  !pl.hasSyscalls && !pl.hasInternalCalls && !pl.hasCallReg &&
  !(irLit.getSlot irLit.entryPc == .empty) &&
  decide (c.buf.bytes.size < 4096) && decide (c.table.size < 4096) &&
  decide (c.pure.size < 4096) && decide (c.deopt.size < 4096) &&
  decide (c.stepN = 0) && decide (c.deoptN = 1) && !c.wr &&
  decide (c.pool.words.size = 16) && decide (c.pool.refs.size = 4)

private theorem cold_lit_ok : coldLitOk (planFor irLit) (Arm64Driver.cold irLit (planFor irLit)) = true := by
  decide +kernel

private theorem helper_words_small :
    (Arm64SlowMem.fastWords false).length < 1024 ∧
    (Arm64SlowMem.fastWords true).length < 1024 ∧
    (Arm64SlowMem.lazyLoadHelperWords .v3).length < 1024 ∧
    (Arm64SlowMem.storeHelperWords .v3).length < 1024 := by
  decide +kernel

private theorem emitByteArray_size (b : Trjitt.Tactics.FrameSpec.CodeBuf) (ba : ByteArray) :
    (b.emitByteArray ba).bytes.size = b.bytes.size + ba.size := by
  cases b; exact ByteArray.size_append

private theorem deoptEntry_len (tbl core : UInt32) :
    Arm64Cold.len (Arm64Cold.deoptEntryL tbl core) = 8 := by kernel_rfl

private theorem coreL_len (n : Nat) (pool tl ts ooc div av : UInt32) :
    Arm64Cold.len (Arm64Cold.coreL n ⟨pool, tl, ts, ooc, div, av, none, 16, false⟩) = 417 := by kernel_rfl

private theorem epilogues_lit_size (pl : MachPlan) (p : Arm64Driver.Cur)
    (hemp : (irLit.getSlot irLit.entryPc == .empty) = false) :
    0 < (Arm64Driver.epilogues irLit pl p).1.bytes.size ∧
    (Arm64Driver.epilogues irLit pl p).1.bytes.size ≤ p.1.bytes.size + 512 := by
  have hnum : irLit.numSlots = 3 := rfl
  unfold Arm64Driver.epilogues Arm64Driver.put
  simp only [hemp, Bool.false_eq_true, ↓reduceIte, hnum,
    Arm64Emit.emitCommonEpilogueToBuf, Arm64Emit.emitStopEntry, Arm64Emit.emitEpEntry,
    Arm64Emit.emitBToTarget, Arm64Emit.emitBcondToTarget,
    Arm64Emit.emitArm64Word_size, Arm64Emit.emitFixupWord_size,
    Arm64Emit.emitMovImm64ToBuf_size]
  have hm : Arm64Emit.measureMovImm64Words (UInt64.ofNat 3) ≤ 4 := by decide
  omega

theorem art_fin_bounds_lit :
    let sz := (Arm64Driver.fin irLit (planFor irLit)).1.bytes.size
    0 < sz ∧ sz < 2 ^ 20 := by
  have hok := cold_lit_ok
  simp only [coldLitOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hver, hcfg⟩, hsys⟩, hcall⟩, hcr⟩, hemp⟩, hbuf⟩, htab⟩, hpure⟩, hdeoptSz⟩, hstep⟩, hdeopt⟩, hwr⟩, hpw⟩, hpr⟩ := hok
  obtain ⟨hf0, hf1, hldw, hstw⟩ := helper_words_small
  dsimp only [Arm64Driver.fin, Arm64Driver.finish]
  generalize planFor irLit = pl at hver hcfg hsys hcall hcr hbuf htab hpure hdeoptSz hstep hdeopt hwr hpw hpr ⊢
  have hg : pl.cfg.enableStackFrameGaps = false := by rw [hcfg]; rfl
  generalize Arm64Driver.cold irLit pl = c at hbuf htab hpure hdeoptSz hstep hdeopt hwr hpw hpr ⊢
  have huses : Arm64Driver.coldUses c = 1 := by
    unfold Arm64Driver.coldUses; rw [hstep, hdeopt]; decide
  have hmid : Arm64Driver.midPool irLit pl c.pool = (c.pool, 0, #[]) := by
    unfold Arm64Driver.midPool; simp [hcr]
  have hmidCfg : Arm64Driver.midCfg irLit pl = none := by
    unfold Arm64Driver.midCfg; simp [hcr]
  have hfix : fixedFrame4K irLit.version pl.cfg = false := by
    rw [hcfg]; decide
  have h0gt : ¬ ((0 : UInt32) > 0) := by decide
  have h1gt : (1 : UInt32) > 0 := by decide
  have hcallx : ∀ e m p, (Arm64Driver.callxTail irLit pl e m p).1.bytes.size = p.1.bytes.size := by
    intro e m p; unfold Arm64Driver.callxTail; simp [hcr]
  have hstep_sz : ∀ p, p.1.bytes.size ≤ (Arm64Driver.stepper irLit pl 1 c.pool p).1.bytes.size ∧
      (Arm64Driver.stepper irLit pl 1 c.pool p).1.bytes.size ≤ p.1.bytes.size + 4 * 417 + 16 + 4 := by
    intro p
    unfold Arm64Driver.stepper Arm64Driver.put
    simp only [h1gt, hcr, Bool.or_false, decide_true, Bool.false_eq_true, ↓reduceIte, hpr,
      show (4 % 4 == 2) = false by decide]
    rw [emitByteArray_size, emitByteArray_size, hpw, hpr]
    have hcore := Arm64Cold.core_eq p.1 (p.2.set! (Arm64Driver.fid pl 25).toNat p.1.bytes.size.toUInt32)
      ⟨Arm64Driver.fid pl 26, Arm64Driver.fid pl 8, Arm64Driver.fid pl 9, Arm64Driver.fid pl 1,
       Arm64Driver.fid pl 2, Arm64Driver.fid pl 3, none, 16, false⟩
    dsimp only at hcore
    rw [hmidCfg, hfix, hcore, Arm64Cold.emitL_size, coreL_len]
    dsimp only
    omega
  have hdeopt_sz : ∀ p, p.1.bytes.size ≤ (Arm64Driver.deoptTable pl c.deoptN c.deopt p).1.bytes.size ∧
      (Arm64Driver.deoptTable pl c.deoptN c.deopt p).1.bytes.size ≤ p.1.bytes.size + 32 + c.deopt.size := by
    intro p; unfold Arm64Driver.deoptTable Arm64Driver.put
    rw [hdeopt, ite_eq_left h1gt]
    dsimp only
    rw [emitByteArray_size, Arm64Cold.deoptEntry_code]
    unfold Arm64Cold.codeOf
    rw [Arm64Cold.emitL_size, deoptEntry_len]
    dsimp only
    omega
  have hstepT_sz : ∀ p, (Arm64Driver.stepTable pl c.stepN c.step p).1.bytes.size = p.1.bytes.size := by
    intro p; unfold Arm64Driver.stepTable; simp [hstep, h0gt]
  have hpure_sz : ∀ p, p.1.bytes.size ≤ (Arm64Driver.pureTable pl c.pureN c.pure p).1.bytes.size ∧
      (Arm64Driver.pureTable pl c.pureN c.pure p).1.bytes.size ≤ p.1.bytes.size + 44 + c.pure.size := by
    intro p; unfold Arm64Driver.pureTable Arm64Driver.put
    split
    · dsimp only
      rw [emitByteArray_size, Arm64ColdStepper.emitArm64OocPureHelper_size]; omega
    · omega
  have hfault_sz : ∀ p, p.1.bytes.size ≤ (Arm64Driver.faultTable pl c.count c.table p).1.bytes.size ∧
      (Arm64Driver.faultTable pl c.count c.table p).1.bytes.size ≤ p.1.bytes.size + 88 + c.table.size := by
    intro p; unfold Arm64Driver.faultTable Arm64Driver.put
    split
    · dsimp only
      rw [emitByteArray_size, Arm64ColdStepper.emitArm64FaultTableHelper_size]; omega
    · omega
  have hws_sz : ∀ p, (Arm64Driver.winStoreHelper pl c.wr p).1.bytes.size = p.1.bytes.size := by
    intro p; unfold Arm64Driver.winStoreHelper; simp [hwr]
  have hwl_sz : ∀ p, p.1.bytes.size ≤ (Arm64Driver.winLoadHelper pl c.ld p).1.bytes.size ∧
      (Arm64Driver.winLoadHelper pl c.ld p).1.bytes.size ≤
        p.1.bytes.size + 4 * (Arm64SlowMem.fastWords false).length + 4 * Arm64ColdStepper.measureArm64ResolveWindowExtWords false := by
    intro p; unfold Arm64Driver.winLoadHelper Arm64Driver.put
    split
    · dsimp only
      rw [Arm64ColdStepper.emitArm64ResolveWindowExtHelper_size, Arm64Driver.fast_emitted,
        Arm64Emit.emitArm64Words_size]
      omega
    · omega
  have hhelp_sz : ∀ p, 0 < (Arm64Driver.helpers irLit pl p).1.bytes.size ∧
      (Arm64Driver.helpers irLit pl p).1.bytes.size ≤
        p.1.bytes.size + 512 + 4 * (Arm64SlowMem.fastWords false).length + 4 * (Arm64SlowMem.lazyLoadHelperWords .v3).length +
          4 * (Arm64SlowMem.fastWords true).length + 4 * (Arm64SlowMem.storeHelperWords .v3).length := by
    intro p
    unfold Arm64Driver.helpers Arm64Driver.returnHelper Arm64Driver.syscallHelper
    simp only [hcall, hcr, hsys, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    unfold Arm64Driver.storeHelper Arm64Driver.loadHelper Arm64Driver.put
    dsimp only
    rw [Arm64Driver.fast_emitted, Arm64Driver.storeWords_emitted _ _ _ hg,
      Arm64Driver.fast_emitted, Arm64Driver.loadWords_emitted _ _ _ hg,
      Arm64Emit.emitArm64Words_size, Arm64Emit.emitArm64Words_size,
      Arm64Emit.emitArm64Words_size, Arm64Emit.emitArm64Words_size, hver]
    have hep := epilogues_lit_size pl p hemp
    omega
  rw [hcallx, huses, hmid]
  have h0 := hstep_sz (Arm64Driver.deoptTable pl c.deoptN c.deopt (Arm64Driver.stepTable pl c.stepN c.step
    (Arm64Driver.pureTable pl c.pureN c.pure (Arm64Driver.faultTable pl c.count c.table
      (Arm64Driver.winStoreHelper pl c.wr (Arm64Driver.winLoadHelper pl c.ld (Arm64Driver.helpers irLit pl (c.buf, c.offs))))))))
  have hd := hdeopt_sz (Arm64Driver.stepTable pl c.stepN c.step
    (Arm64Driver.pureTable pl c.pureN c.pure (Arm64Driver.faultTable pl c.count c.table
      (Arm64Driver.winStoreHelper pl c.wr (Arm64Driver.winLoadHelper pl c.ld (Arm64Driver.helpers irLit pl (c.buf, c.offs)))))))
  have hst := hstepT_sz (Arm64Driver.pureTable pl c.pureN c.pure (Arm64Driver.faultTable pl c.count c.table
    (Arm64Driver.winStoreHelper pl c.wr (Arm64Driver.winLoadHelper pl c.ld (Arm64Driver.helpers irLit pl (c.buf, c.offs))))))
  have h1 := hpure_sz (Arm64Driver.faultTable pl c.count c.table
    (Arm64Driver.winStoreHelper pl c.wr (Arm64Driver.winLoadHelper pl c.ld (Arm64Driver.helpers irLit pl (c.buf, c.offs)))))
  have h2 := hfault_sz (Arm64Driver.winStoreHelper pl c.wr (Arm64Driver.winLoadHelper pl c.ld (Arm64Driver.helpers irLit pl (c.buf, c.offs))))
  have hws := hws_sz (Arm64Driver.winLoadHelper pl c.ld (Arm64Driver.helpers irLit pl (c.buf, c.offs)))
  have h3 := hwl_sz (Arm64Driver.helpers irLit pl (c.buf, c.offs))
  have h4 := hhelp_sz (c.buf, c.offs)
  have hmw : Arm64ColdStepper.measureArm64ResolveWindowExtWords false = 33 := rfl
  dsimp only at h4 ⊢
  omega

private theorem nonempty_of_ir {T : Text} {ir : PackedIrProg} (e : T.ir .full = ir)
    (h1 : 0 < (Arm64Driver.fin ir (planFor ir)).1.bytes.size ∧ (Arm64Driver.fin ir (planFor ir)).1.bytes.size < 2 ^ 20) :
    (compileFor 1 #[] (T.ir .full) (planFor (T.ir .full))).code.size ≠ 0 := by
  subst e
  have hz : (Arm64Emit.compileArm64 (T.ir .full) (planFor (T.ir .full))).code.size =
      (Arm64Driver.fin (T.ir .full) (planFor (T.ir .full))).1.bytes.size := by
    rw [Arm64ProgramWitness.compiled_image]
    unfold Arm64Driver.image
    rw [Arm64Emit.applyArm64Fixups_size]
  have hf := Arm64CoverCheck.outputB_of_small (T.wf .full) (T.canon .full).laid (by rw [hz]; exact h1.2)
  rw [compileFor_arm64]
  show (Arm64TargetCompile.compileLaid (T.ir .full) (planFor (T.ir .full))).code.size ≠ 0
  rw [Arm64TargetCompile.compile_fast hf, hz]
  exact Nat.ne_of_gt h1.1

theorem art_nonempty : art.code.size ≠ 0 :=
  nonempty_of_ir ir_eq art_fin_bounds_lit

private theorem small_of_text (T : Text) :
    (compileFor 1 #[] (T.ir .full) (planFor (T.ir .full))).code.size < 2 ^ 31 := by
  rw [compileFor_arm64]
  exact Arm64TargetCompile.target_small #[] (T.ir .full) (planFor (T.ir .full))

theorem art_small : art.code.size < 2 ^ 31 := small_of_text T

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

/-! ## 3. Symbolic host memory and `AbiCall` state (parametric in `img`) -/

def tabAt : BitVec 64 := 0x280000000000#64
def acct0At : BitVec 64 := 0x300000000000#64
def acct1At : BitVec 64 := 0x310000000000#64

def cap : Capacity := fun va =>
  if va = va0.toBitVec ∨ va = va1.toBitVec then 8#64 else 0#64

def shutLayout : HostLayout where
  flatPtr := fun rid => match rid with
    | .rodata => 0x80000000000#64 | .stack => guestAt | .heap => 0x100000000000#64 | .input => 0x200000000000#64
  opened := fun rid => openLen (getRegion guestMem rid) (2 ^ 32)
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

theorem shutLayout_ok : SkewTableOk cap shutLayout guestMem ∧ X64HostOracle.Regions guestMem := by
  have sh : guestShape.Of guestMem := by
    refine ⟨fun _ => rfl, rfl, fun i hi => ?_⟩
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl
  exact skewTableB_sound (C := cap) (L := shutLayout) sh (by decide +kernel)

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

def lazyBaseMem (img : ByteArray) : Memory := fun x =>
  if codeAt.toNat ≤ x.toNat ∧ x.toNat < codeAt.toNat + img.size then
    (img.get! (x.toNat - codeAt.toNat)).toBitVec
  else if tabAt.toNat ≤ x.toNat ∧ x.toNat < tabAt.toNat + 64 then
    let d := x.toNat - tabAt.toNat
    (tabWord (d / 8) >>> (8 * (d % 8))).setWidth 8
  else if acct0At.toNat ≤ x.toNat ∧ x.toNat < acct0At.toNat + 8 then
    (data0.get! (x.toNat - acct0At.toNat)).toBitVec
  else if acct1At.toNat ≤ x.toNat ∧ x.toNat < acct1At.toNat + 8 then
    (data1.get! (x.toNat - acct1At.toNat)).toBitVec
  else 0#8

def lazyEnv (img : ByteArray) : HostEnv where
  ctx := ctxAt
  code := ⟨codeAt, img.size⟩
  stack := ⟨nativeAt, 80 * 1 + 1216⟩
  image := lazyBaseMem img

def lazyWord (vm : VmState) (k : Nat) : BitVec 64 :=
  if k = 33 then tabAt
  else if k = 34 then 2#64
  else callWord vm k

def callerRa : BitVec 64 := 0x400000#64

def lazyState (img : ByteArray) : ArmState :=
  let s := set_program { ArmState.default with mem := lazyBaseMem img } (wordsToProgram codeAt (imageWords img))
  writeWords ctxAt (lazyWord vm0) 35
    (w .PC codeAt (w (.GPR 31#5) (frameBase 1 + 192#64) (w (.GPR 30#5) callerRa (w (.GPR xCtx) ctxAt s))))

def site : Arm64Site := ⟨codeAt, ctxAt, frameBase 1, callerRa⟩

theorem lazy_wf {img : ByteArray} (hs : img.size < 2 ^ 31) : EnvWf (lazyEnv img) := by
  have e1 : ctxAt.toNat = 0x200000000 := rfl
  have e2 : codeAt.toNat = 0x100000000 := rfl
  have e3 : nativeAt.toNat = 0x10000000000 := rfl
  constructor <;> simp only [HostEnv.ctxSpan, lazyEnv, HostSpan.canonicalLa48, la48UserLimit, HostSpan.disjoint] <;> omega

theorem lazy_mem {img : ByteArray} {x : BitVec 64}
    (h : x.toNat < ctxAt.toNat ∨ ctxAt.toNat + 280 ≤ x.toNat) :
    (lazyState img).mem x = lazyBaseMem img x := by
  unfold lazyState
  dsimp only
  rw [writeWords_other _ _ _ _ (by decide) (by omega)]
  simp only [ArmState.mem_w_eq_mem, set_program]

theorem lazy_field {img : ByteArray} {k : Nat} (hk : k < 35) :
    (lazyEnv img).field64 (lazyState img) (8 * k) = lazyWord vm0 k :=
  read_writeWords ctxAt (lazyWord vm0) 35 k _ hk (by decide)

theorem lazy_image {img : ByteArray} (hs : img.size < 2 ^ 31) : ImageAt (lazyEnv img) codeAt img := by
  refine ⟨rfl, fun k hk => ?_⟩
  have e2 : codeAt.toNat = 0x100000000 := rfl
  have e : (codeAt + BitVec.ofNat 64 k).toNat = codeAt.toNat + k := add_toNat (by omega)
  show lazyBaseMem img _ = _
  unfold lazyBaseMem
  rw [e, ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem lazy_at {img : ByteArray} (hs : img.size < 2 ^ 31) : AtWord codeAt img 0 (lazyState img) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have hl := programLoadedAt_set_program { ArmState.default with mem := lazyBaseMem img } codeAt (imageWords img)
      (by simp only [imageWords, List.length_ofFn]; omega)
    have h := hl i (by simp only [imageWords, List.length_ofFn]; omega)
    simp only [imageWords, List.getElem_ofFn] at h
    unfold fetch_inst at *
    simp only [lazyState, writeWords_program, w_program]
    exact h
  · unfold lazyState
    dsimp only
    rw [r_writeWords, r_of_w_same]
    decide

theorem wordsToProgram_find?_none (base : BitVec 64) (ws : List (BitVec 32))
    (hfit : base.toNat + 4 * ws.length < 2 ^ 64) (pc : BitVec 64)
    (hout : ¬ (base.toNat ≤ pc.toNat ∧ pc.toNat < base.toNat + 4 * ws.length)) :
    (wordsToProgram base ws).find? pc = none := by
  induction ws generalizing base with
  | nil => rfl
  | cons w ws ih =>
    simp only [wordsToProgram, Map.find?]
    have hne : base ≠ pc := fun heq => by
      subst heq
      exact hout ⟨Nat.le_refl _, by simp only [List.length_cons]; omega⟩
    rw [ite_eq_right hne]
    have hadd : (base + 4#64).toNat = base.toNat + 4 := add_toNat (by simp only [List.length_cons] at hfit; omega)
    exact ih (base + 4#64) (by simp only [List.length_cons] at hfit; omega)
      (by intro ⟨h1, h2⟩; apply hout; simp only [List.length_cons]; omega)

theorem lazy_prog_outside {img : ByteArray} (hs : img.size < 2 ^ 31) :
    ProgOutsideNone (lazyEnv img) (lazyState img).program := by
  intro pc hout
  have hpr : (lazyState img).program = wordsToProgram codeAt (imageWords img) := by
    simp [lazyState, writeWords_program, w_program, set_program]
  rw [hpr]
  have hlen : (imageWords img).length = img.size / 4 := by simp [imageWords]
  have e2 : codeAt.toNat = 0x100000000 := rfl
  refine wordsToProgram_find?_none codeAt (imageWords img) (by rw [hlen, e2]; omega) pc ?_
  intro ⟨h1, h2⟩
  apply hout
  exact ⟨h1, by rw [hlen] at h2; show pc.toNat < codeAt.toNat + img.size; omega⟩

theorem read_tab_word {img : ByteArray} (hs : img.size < 2 ^ 31) {k : Nat} (hk : k < 8) :
    read_mem_bytes 8 (tabAt + BitVec.ofNat 64 (8 * k)) (lazyState img) = tabWord k := by
  have e1 : ctxAt.toNat = 0x200000000 := rfl
  have e2 : codeAt.toNat = 0x100000000 := rfl
  have et : tabAt.toNat = 0x280000000000 := rfl
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.getLsbD_read_bytes (by omega)]
  have hadd : (tabAt + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 (j / 8)).toNat = tabAt.toNat + 8 * k + j / 8 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, add_toNat (by omega)]; omega
  rw [lazy_mem (.inr (by omega))]
  unfold lazyBaseMem
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have hd : tabAt.toNat + 8 * k + j / 8 - tabAt.toNat = 8 * k + j / 8 := by omega
  rw [hadd, hd]
  have hdiv : (8 * k + j / 8) / 8 = k := by omega
  have hmod : (8 * k + j / 8) % 8 = j / 8 := by omega
  dsimp only
  rw [hdiv, hmod]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  have hlt8 : j % 8 < 8 := Nat.mod_lt j (by decide)
  have hmul : 8 * (j / 8) + j % 8 = j := by omega
  simp [hj, hlt8, hmul]

theorem read_tab_u32 {img : ByteArray} (hs : img.size < 2 ^ 31) {k : Nat} (hk : k < 8) :
    read_mem_bytes 4 (tabAt + BitVec.ofNat 64 (8 * k)) (lazyState img) = (tabWord k).setWidth 32 := by
  have e1 : ctxAt.toNat = 0x200000000 := rfl
  have e2 : codeAt.toNat = 0x100000000 := rfl
  have et : tabAt.toNat = 0x280000000000 := rfl
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.getLsbD_read_bytes (by omega)]
  have hadd : (tabAt + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 (j / 8)).toNat = tabAt.toNat + 8 * k + j / 8 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, add_toNat (by omega)]; omega
  rw [lazy_mem (.inr (by omega))]
  unfold lazyBaseMem
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have hd : tabAt.toNat + 8 * k + j / 8 - tabAt.toNat = 8 * k + j / 8 := by omega
  rw [hadd, hd]
  have hdiv : (8 * k + j / 8) / 8 = k := by omega
  have hmod : (8 * k + j / 8) % 8 = j / 8 := by omega
  dsimp only
  rw [hdiv, hmod]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  have hlt8 : j % 8 < 8 := Nat.mod_lt j (by decide)
  have hmul : 8 * (j / 8) + j % 8 = j := by omega
  simp [hj, hlt8, hmul]

theorem lazy_mapped {img : ByteArray} (hs : img.size < 2 ^ 31) :
    GuestMapped .v3 (lazyEnv img) shutLayout guestMem (lazyState img) (SkewTableOk cap) := by
  have e1 : ctxAt.toNat = 0x200000000 := rfl
  have e2 : codeAt.toNat = 0x100000000 := rfl
  have e3 : nativeAt.toNat = 0x10000000000 := rfl
  have e4 : guestAt.toNat = 0x40000000000 := rfl
  have et : tabAt.toNat = 0x280000000000 := rfl
  have ea0 : acct0At.toNat = 0x300000000000 := rfl
  have ea1 : acct1At.toNat = 0x310000000000 := rfl
  have hok := shutLayout_ok
  have w := fun {k : Nat} (hk : k < 35) => lazy_field (img := img) hk
  have own : ∀ sp, shutLayout.Owns guestMem sp →
      sp = ⟨0x80000000000#64, 0⟩ ∨ sp = ⟨guestAt, 16⟩ ∨ sp = ⟨0x100000000000#64, 0⟩ ∨
      sp = ⟨0x200000000000#64, 0⟩ ∨ sp = ⟨tabAt, 64⟩ ∨ sp = ⟨acct0At, 8⟩ ∨ sp = ⟨acct1At, 8⟩ := by
    intro sp ho
    cases ho with
    | flat r =>
      cases r with
      | rodata => exact .inl rfl
      | stack  => exact .inr (.inl rfl)
      | heap   => exact .inr (.inr (.inl rfl))
      | input  => exact .inr (.inr (.inr (.inl rfl)))
    | table => exact .inr (.inr (.inr (.inr (.inl rfl))))
    | ext i hi =>
      change i < 2 at hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
  refine
    { flat_vaddr := hok.2.flat_vaddr
      flat_size := hok.2.flat_size
      rodata_vaddr := rfl
      rodata_ro := rfl
      rodata_nowrap := by decide
      rodata_low := by decide
      rodata_size := by decide
      leave := fun h => absurd (Eq.trans (show (0#64 : BitVec 64) = _ from rfl) ((w (k := 24) (by decide)).symm.trans h))
        (show ¬ (0#64 = X64HostOracle.memLeaveWord) by decide)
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
        | stack =>
          have hi16 : i < 16 := hi
          have hadd : (guestAt + BitVec.ofNat 64 i).toNat = guestAt.toNat + i := add_toNat (by omega)
          change (lazyState img).mem (guestAt + BitVec.ofNat 64 i) = _
          rw [lazy_mem (.inr (by omega))]
          unfold lazyBaseMem
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          show 0#8 = ((canonicalStackGuestMem .v3 16).stack.data.get! i).toBitVec
          rw [canonicalStackGuestMem_stack_data, ArenaSlabs.zeroByteArray_get!]; rfl
      ext_count := w (k := 34) (by decide)
      ext_ptr := w (k := 33) (by decide)
      ext_ptr_ne := fun _ => by decide
      ext_at := fun k hk => by
        change k < 2 at hk
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        · refine ⟨?_, ?_, ?_, ?_⟩
          · exact read_tab_word hs (k := 0) (by decide)
          · rw [BitVec.add_assoc]; exact read_tab_word hs (k := 1) (by decide)
          · rw [BitVec.add_assoc]; exact read_tab_word hs (k := 2) (by decide)
          · rw [BitVec.add_assoc]; exact read_tab_u32 hs (k := 3) (by decide)
        · refine ⟨?_, ?_, ?_, ?_⟩
          · exact read_tab_word hs (k := 4) (by decide)
          · rw [BitVec.add_assoc]; exact read_tab_word hs (k := 5) (by decide)
          · rw [BitVec.add_assoc]; exact read_tab_word hs (k := 6) (by decide)
          · rw [BitVec.add_assoc]; exact read_tab_u32 hs (k := 7) (by decide)
      ext_ok := hok.1
      policy_ok := inferInstance
      ext_sync := fun i j hi hj => by
        change i < 2 at hi
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · have hj8 : j < 8 := hj
          have hadd : (acct0At + BitVec.ofNat 64 j).toNat = acct0At.toNat + j := add_toNat (by omega)
          change (lazyState img).mem (acct0At + BitVec.ofNat 64 j) = _
          rw [lazy_mem (.inr (by omega))]
          unfold lazyBaseMem
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hadd, Nat.add_sub_cancel_left]
          rfl
        · have hj8 : j < 8 := hj
          have hadd : (acct1At + BitVec.ofNat 64 j).toNat = acct1At.toNat + j := add_toNat (by omega)
          change (lazyState img).mem (acct1At + BitVec.ofNat 64 j) = _
          rw [lazy_mem (.inr (by omega))]
          unfold lazyBaseMem
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hadd, Nat.add_sub_cancel_left]
          rfl
      ext_sorted := hok.2.ext_sorted
      ext_nowrap := hok.2.ext_nowrap
      ext_flat_disj := hok.2.ext_flat_disj
      owned_canon := fun sp ho => by
        rcases own sp ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [HostSpan.canonicalLa48, la48UserLimit, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
            e4, et, ea0, ea1]; omega)
      owned_sep := fun sp ho => by
        rcases own sp ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by simp only [lazyEnv, HostSpan.disjoint, HostEnv.ctxSpan, BitVec.toNat_ofNat, Nat.reducePow,
                      Nat.reduceMod, e1, e4, et, ea0, ea1]; omega,
                 by simp only [lazyEnv, HostSpan.disjoint, BitVec.toNat_ofNat, Nat.reducePow,
                      Nat.reduceMod, e3, e4, et, ea0, ea1]; omega⟩
      owned_code := fun sp ho => by
        rcases own sp ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [lazyEnv, HostSpan.disjoint, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
            e2, e4, et, ea0, ea1]; omega)
      owned_nonnull := fun sp ho hne => by
        rcases own sp ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide
      apart := fun o o' ho ho' hne => by
        have casesO : ∀ q : X64HostOracle.Owner, q.Valid guestMem →
            (∃ r, q = .flat r) ∨ q = .table ∨ q = .ext 0 ∨ q = .ext 1 := by
          intro q hq
          cases q with
          | flat r => exact .inl ⟨r, rfl⟩
          | table => exact .inr (.inl rfl)
          | ext i =>
            change i < 2 at hq
            obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
            · exact .inr (.inr (.inl rfl))
            · exact .inr (.inr (.inr rfl))
        unfold HostSpan.disjoint
        rcases casesO o ho with ⟨r, rfl⟩ | rfl | rfl | rfl <;>
          rcases casesO o' ho' with ⟨r', rfl⟩ | rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hne
          | (cases r <;> cases r' <;> first | exact absurd rfl hne | decide)
          | (cases r <;> decide)
          | (cases r' <;> decide)
          | decide }

theorem lazy_abiCall {img : ByteArray} (hs : img.size < 2 ^ 31) :
    AbiCall .v3 (lazyEnv img) (frameBase 1) callerRa vm0 (lazyState img) (SkewTableOk cap) := by
  have e1 : ctxAt.toNat = 0x200000000 := rfl
  have e2 : codeAt.toNat = 0x100000000 := rfl
  have e3 : nativeAt.toNat = 0x10000000000 := rfl
  have hb := call_base (D := 1) (by decide)
  have reg : ∀ f, r f (lazyState img) = r f (w .PC codeAt (w (.GPR 31#5) (frameBase 1 + 192#64) (w (.GPR 30#5) callerRa
      (w (.GPR xCtx) ctxAt (set_program { ArmState.default with mem := lazyBaseMem img } (wordsToProgram codeAt (imageWords img))))))) :=
    fun f => by unfold lazyState; exact r_writeWords _ _ _ _ _
  refine
    { err := by
        rw [reg, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
        with_unfolding_all rfl
      ctx := by
        rw [reg, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]; rfl
      link := by
        rw [reg, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]
      sp := by
        rw [reg, r_of_w_different (by decide), r_of_w_same]
      align := by
        unfold Aligned
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.extractLsb, BitVec.extractLsb'_toNat, hb, e3, Nat.shiftRight_zero, BitVec.toNat_ofNat]
        show _ = 0; omega
      wf := lazy_wf hs
      room := by show nativeAt.toNat + 192 ≤ _ ∧ _ ≤ nativeAt.toNat + (80 * 1 + 1216); omega
      regs := ⟨fun i => by
        have h := lazy_field (img := img) (k := i.val) (by omega)
        refine h.trans ?_
        unfold lazyWord callWord contextWord
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left i.isLt],
        by exact lazy_field (img := img) (k := 11) (by decide)⟩
      memory := ⟨shutLayout, lazy_mapped hs⟩
      ready := ⟨by
        have h22 : (lazyEnv img).tramp (lazyState img) = 0x500000#64 := lazy_field (k := 22) (by decide)
        rw [h22]; decide,
        by
        have h22 : (lazyEnv img).tramp (lazyState img) = 0x500000#64 := lazy_field (k := 22) (by decide)
        rw [h22]; show ¬ (codeAt.toNat ≤ _ ∧ _); rw [e2]; exact fun h => absurd h.1 (by decide),
        fun x h1 h2 => by
          have h1 : codeAt.toNat ≤ x.toNat := h1
          have h2 : x.toNat < codeAt.toNat + img.size := h2
          exact lazy_mem (.inl (by omega))⟩ }

/-! ## 4. Concrete whole-image non-vacuity witness -/

theorem arm64_whole_image_lazy_witness :
    let env := lazyEnv art.code
    let hw := lazy_wf art_small
    let host := concreteArm64Host (s := site) (art := art) (ver := T.ver) (cfg := T.cfg) cap env hw defaultSyscallHandler_registerSyscalls.memory
      (fun e => absurd e (by decide)) rfl (lazy_image art_small)
      (by have := call_base (D := 1) (by decide); show (frameBase 1).toNat + 192 ≤ nativeAt.toNat + (80 * 1 + 1216); omega)
      (by have := call_base (D := 1) (by decide); show nativeAt.toNat + 192 + 80 * 1 ≤ (frameBase 1).toNat; omega)
      ⟨by decide, by decide⟩
    let hostCut0 := concreteArm64Host (s := site) (art := art) (ver := T.ver) (cfg := T.cfg) (cutCap cap (· = va0.toBitVec)) env hw defaultSyscallHandler_registerSyscalls.memory
      (fun e => absurd e (by decide)) rfl (lazy_image art_small)
      (by have := call_base (D := 1) (by decide); show (frameBase 1).toNat + 192 ≤ nativeAt.toNat + (80 * 1 + 1216); omega)
      (by have := call_base (D := 1) (by decide); show nativeAt.toNat + 192 + 80 * 1 ≤ (frameBase 1).toNat; omega)
      ⟨by decide, by decide⟩
    let m₀ : ArmHostedState := (lazyState art.code, .of vm0)
    -- (1) Both external account rows start physically closed (ro_len = 0, flags = 8), and account 1 misses fast load:
    read_mem_bytes 8 (tabAt + 8#64) m₀.1 = 0#64 ∧
    read_mem_bytes 8 (tabAt + 40#64) m₀.1 = 0#64 ∧
    ¬ shutLayout.LoadHit vm0.mem va1 8 ∧
    -- (2) Escape clause fails, and without account 1's lazy backing the guest faults (.accessViolation):
    ¬ (ExitCode.ok = .outOfCompute ∧ ¬ vmF.cu ≤ 0) ∧
    (∃ v', Sbpf.runFuel T.prog defaultSyscallHandler 10 (withMem vm0 (truncExt vm0.mem 1)) = .halt .accessViolation v') ∧
    -- (3) Whole-image compiled execution under the real lazy host `cap` at realistic non-zero
    --     `site.ra = 0x400000` reaches a unique clean return with `r0 = 0x1122334455667788`
    --     and MUST open read account 1:
    (∃ k m_ok, 1 ≤ k ∧ StepN host.machine k m₀ m_ok ∧
      atCleanReturn site m_ok ∧
      (∀ k' m', StepN host.machine k' m₀ m' → atCleanReturn site m' → m' = m_ok ∧ k' = k) ∧
      readExitCode site m_ok = 0 ∧
      readRetR0 site m_ok = 0x1122334455667788 ∧
      HostReads env vmF.mem m_ok.1 (SkewTableOk cap) ∧ m_ok.2 = .of vmF ∧
      (∃ Touched, TraceTouched cap env host.call Touched k m₀ m_ok) ∧
      (∀ Touched, TraceTouched cap env host.call Touched k m₀ m_ok → Touched va1.toBitVec) ∧
      -- (3b) Bridge directly to `m_ok`: if `Touched` does not touch unread account 0, row 0
      --      stays physically `len = 0#64` in `m_ok`'s own memory:
      (∀ Touched, TraceTouched cap env host.call Touched k m₀ m_ok → ¬ Touched va0.toBitVec →
        ∃ L_ok,
          X64HostOracle.AccountsAt (fun k e => EntryAt e m_ok.1 (env.field64 m_ok.1 0x108 + BitVec.ofNat 64 (32 * k)))
            m_ok.1.mem (env.field64 m_ok.1 0x110) (truncExt vmF.mem 0) L_ok (SkewTableOk (cutCap cap (· = va0.toBitVec))) ∧
          ∀ r, r < L_ok.count → L_ok.home r = .ext 0 →
            (L_ok.ext r).len = 0#64 ∧
            read_mem_bytes 8 (env.field64 m_ok.1 0x108 + BitVec.ofNat 64 (32 * r) + 8#64) m_ok.1 = 0#64)) ∧
    -- (4a) Under `cutCap` on unused account 0 (derived from `¬ runReads ∧ ¬ runWrites`),
    --      execution completes uniquely with `r0 = 0x1122334455667788` and leaves account 0 physically closed:
    (∃ k₂ m_cut, 1 ≤ k₂ ∧ StepN hostCut0.machine k₂ m₀ m_cut ∧
      atCleanReturn site m_cut ∧
      readExitCode site m_cut = 0 ∧
      readRetR0 site m_cut = 0x1122334455667788 ∧
      ∃ L_cut,
        X64HostOracle.AccountsAt (fun k e => EntryAt e m_cut.1 (env.field64 m_cut.1 0x108 + BitVec.ofNat 64 (32 * k)))
          m_cut.1.mem (env.field64 m_cut.1 0x110) (truncExt vmF.mem 0) L_cut (SkewTableOk (cutCap cap (· = va0.toBitVec))) ∧
        ∀ r, r < L_cut.count → L_cut.home r = .ext 0 →
          (L_cut.ext r).len = 0#64 ∧
          read_mem_bytes 8 (env.field64 m_cut.1 0x108 + BitVec.ofNat 64 (32 * r) + 8#64) m_cut.1 = 0#64) ∧
    -- (4b) Real-host byte-independence: replacing unread account 0's bytes with any 8-byte `bs`
    --      yields the exact same `exitCode`, `r0`, and non-0 memory bytes under the real host `cap`:
    (∀ (bs : ByteArray) (m₀_bs : ArmHostedState),
      bs.size = 8 →
      Entered host (withMem vm0 (replaceExt vm0.mem 0 bs)) m₀_bs →
      ∃ (k_bs : Nat) (m_bs : ArmHostedState) (vmF_bs : VmState), 1 ≤ k_bs ∧ StepN host.machine k_bs m₀_bs m_bs ∧
        atCleanReturn site m_bs ∧
        readExitCode site m_bs = 0 ∧
        readRetR0 site m_bs = 0x1122334455667788 ∧
        HostReads env vmF_bs.mem m_bs.1 (SkewTableOk cap) ∧ m_bs.2 = .of vmF ∧
        (∀ p, (∀ o, p ≠ .ext 0 o) → byteAt vmF_bs.mem p = byteAt vmF.mem p) ∧
        (∀ o, byteAt vmF_bs.mem (.ext 0 o) = byteAt (replaceExt vm0.mem 0 bs) (.ext 0 o))) := by
  intro env hw host hostCut0 m₀
  have hRaOut : ¬ (env.code.base.toNat ≤ site.ra.toNat ∧ site.ra.toNat < env.code.base.toNat + env.code.len) := by
    show ¬ (codeAt.toNat ≤ callerRa.toNat ∧ _)
    have h1 : codeAt.toNat = 0x100000000 := rfl
    have h2 : callerRa.toNat = 0x400000 := rfl
    omega
  have hroom : site.fb.toNat + 192 ≤ env.stack.base.toNat + env.stack.len := by
    have := call_base (D := 1) (by decide)
    show (frameBase 1).toNat + 192 ≤ nativeAt.toNat + (80 * 1 + 1216); omega
  have hSpTop : env.stack.base.toNat + env.stack.len < site.fb.toNat + 192 + 16 := by
    have := call_base (D := 1) (by decide)
    show nativeAt.toNat + (80 * 1 + 1216) < (frameBase 1).toNat + 192 + 16; omega
  have hdeep : env.stack.base.toNat + 192 + 80 * T.cfg.maxCallDepth ≤ site.fb.toNat := by
    have := call_base (D := 1) (by decide)
    show nativeAt.toNat + 192 + 80 * 1 ≤ (frameBase 1).toNat; omega
  have hEnt : Entered host vm0 m₀ :=
    ⟨lazy_abiCall art_small, lazy_at art_small, rfl, fun _ => ⟨rfl, by decide, ⟨by decide, by decide, by decide⟩⟩⟩
  obtain ⟨k, m_ok, hk, hstep, hret, huniq, hreads, hHR, hside, hExT, hSound⟩ :=
    image_arm64_skew_lazy_touched cap T .full (order := #[]) (site := site) hw hRaOut art_nonempty
      defaultSyscallHandler_targetWf defaultSyscallHandler_registerSyscalls.memory
      defaultSyscallHandler_metered (fun e => absurd e (by decide)) rfl (lazy_image art_small)
      hroom hSpTop hdeep ⟨by decide, by decide⟩ vm0_starts (lazy_prog_outside art_small) hEnt guest_runs_ok
  obtain ⟨⟨k₂, m_cut, hk₂, hstep₂, hret₂, _, hreads₂, _, _, L_cut, hAcc, hZero0⟩, hIndep⟩ :=
    image_arm64_skew_lazy_unused_independent cap T .full (order := #[]) (site := site) hw hRaOut art_nonempty
      defaultSyscallHandler_targetWf defaultSyscallHandler_registerSyscalls.memory
      defaultSyscallHandler_metered (fun e => absurd e (by decide)) rfl (lazy_image art_small)
      hroom hSpTop hdeep ⟨by decide, by decide⟩ vm0_starts (lazy_prog_outside art_small) hEnt
      (lazy_mapped art_small) (defaultSyscallHandler_unusedSys 0) defaultSyscallHandler_sysLike
      (by decide) (by decide) (shutLayout_softClosed 0 (by decide))
      guest_runs_ok guest_not_reads_acct0 guest_not_writes_acct0
  refine ⟨?_, ?_, shutLayout_missed_acct1, (fun ⟨h, _⟩ => by cases h), guest_runs_cut1_av,
    ⟨k, m_ok, hk, hstep, hret, huniq, hreads.exit (by decide), hreads.r0 rfl, hHR, hside, hExT,
      fun Touched hTr => ?_, fun Touched hTr hnot => ?_⟩,
    ⟨k₂, m_cut, hk₂, hstep₂, hret₂, hreads₂.exit (by decide), hreads₂.r0 rfl, L_cut, hAcc, hZero0⟩,
    fun bs m₀_bs hbs hEnt_bs => ?_⟩
  · exact read_tab_word art_small (k := 1) (by decide)
  · exact read_tab_word art_small (k := 5) (by decide)
  · exact hSound Touched hTr shutLayout 1 emptyView (lazy_mapped art_small)
      (defaultSyscallHandler_truncSys 1) (by decide) (by decide)
      (shutLayout_softClosed 1 (by decide)) ⟨0, guest_reads_acct1⟩
  · exact (image_arm64_skew_lazy_closed_of_untouched cap T .full (order := #[]) (site := site) hw hRaOut art_nonempty
      defaultSyscallHandler_targetWf defaultSyscallHandler_registerSyscalls.memory
      defaultSyscallHandler_metered (fun e => absurd e (by decide)) rfl (lazy_image art_small)
      hroom hSpTop hdeep ⟨by decide, by decide⟩ vm0_starts (lazy_prog_outside art_small) hEnt
      (lazy_mapped art_small) (defaultSyscallHandler_unusedSys 0) defaultSyscallHandler_sysLike
      (by decide) (by decide) (shutLayout_softClosed 0 (by decide))
      guest_runs_ok guest_not_reads_acct0 guest_not_writes_acct0 hTr hret hnot).2
  · obtain ⟨k_bs, m_bs, vmF_bs, hk_bs, hs_bs, hr_bs, hre_bs, hHR_bs, hsd_bs, hne_bs, heq_bs⟩ :=
      hIndep bs m₀_bs (hbs.trans (by decide)) hEnt_bs
    exact ⟨k_bs, m_bs, vmF_bs, hk_bs, hs_bs, hr_bs, hre_bs.exit (by decide), hre_bs.r0 rfl, hHR_bs, hsd_bs, hne_bs, heq_bs⟩

#trjitt_verify_axioms arm64_whole_image_lazy_witness

end Trjitt.Backend.Arm64SkewWholeWitness
