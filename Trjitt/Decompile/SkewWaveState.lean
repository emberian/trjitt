-- SPDX-License-Identifier: Apache-2.0
import Trjitt.SkewSpan
import Trjitt.Ir.SkewMeter
import Trjitt.Ir.SkewElide
import Trjitt.Decompile.EarlyKernelSound
import Trjitt.Decompile.KindHandover
import Trjitt.ExportsProved

/-!
# Multi-tile out-of-order speculative block replay (`Trjitt.Decompile.SkewWaveState`)

`SkewWindow.lean` stacked one serial transaction driver over one syscall-free path image on whole-account private copies.
A production validator executes across many parallel tiles whose speculative runs overlap across both transaction and block
boundaries, call real host syscalls, hand cold branches over mid-execution from merged trace graphs to compiled native images,
and commit selectively through four validation tiers without stopping in-flight sibling tiles.

This module composes the three skew primitives into one end-to-end block and cross-block stream adequacy proof:

1. **Per-tile stitched execution (`TileStitchedExec`, `tileStitchedNative_sound`)**:
   Composes `KindHandover` (`HGraph` partial trace graphs with `.handover` cut-points, `SkewSpan.KindHandoverStitch`) with
   `SlotSpecialize.resumeBase` and `ExportsProved.image_on` (`X64Safe.target` and `Arm64Safe.target`), supporting arbitrary
   `TargetSyscallWf` host syscalls rather than `quiet = true` syscall-free tapes.
2. **Out-of-order multi-tile `parallelSkew` fleet & zero-stall Frontier barriers (`fleetSelectiveFlush_sound`)**:
   Tiles advance independently in `SkewSpan.parallelSkew` (`stackToParallelLeg` / `parallelToStackLeg`), allowing Frontier
   commit layers to lead on one tile while speculative execution leads on sibling tiles. At each commit turn,
   `SkewSpan.selectiveObserveWithin` flushes only the committing tile within `K` steps while every sibling in-flight tile
   executes `stay` (`0` stall steps, `ComponentFlushed.idle`).
3. **Four-tier `EarlyKernel` validation & selective chunk/balance commit (`TieredAccountPlan`, `tieredCommit_turn_sound`)**:
   Connects selectively observed speculative runs to the live Frontier `Bank` across all four proved `EarlyKernelSound` tiers:
   - Tier 0 (`verOk` / `overlay_`): `O(1)` version match or uncommitted overlay / predicted sysvar witness (`changedOv`),
   - Tier 1 (`unreadDataOk`): unread `account.data` write-lock severing with `[lamLo, lamHi]` lamport shift,
   - Tier 2 (`roomOk`, `leastEnd`, `mostEnd`, `balance`, `dataWord`): non-wrapping `[least, most]` balance shifts on both
     account `lamports` and 64-bit in-data accumulators (`splTokenAmountOff = 64`),
   - Tier 3 (`chunksOk`, `chunkMergeOk`, `mergeAccountChunks`): 64-bit chunk-disjoint validation and selective whole-chunk merge,
   with in-turn fallback (`FramedTurn.inTurn`) whenever `accountTier = 0`.
4. **Cross-block `stream_guess` multi-block replay adequacy (`waveState_stream_replay_sound`, `waveState_twoBlock_stream_guess_sound`)**:
   Proves that out-of-order multi-tile execution—including speculative tiles leading in block `N + 1` against uncommitted
   block-`N` overlays and predicted `N + 1` sysvars while Frontier tiles commit block `N`—produces the exact `Bank` state and
   `List Receipt` of sequential Solana `serial` replay across the concatenated block stream.
-/

set_option autoImplicit false

namespace Trjitt.Decompile.SkewWaveState

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Ir.SlotSpecialize
open Trjitt.Backend
open Trjitt.ExportsProved
open Trjitt.SkewSpan
open Trjitt.SkewSpan.KindHandoverStitch
open Trjitt.Decompile.PathWindow
open Trjitt.Decompile.EarlyRun
open Trjitt.Decompile.EarlyKernel
open Trjitt.Decompile.Kind

/-! ## 1. Per-tile stitched execution (`KindHandover ▷ ExportsProved` with syscalls) -/

/-- Native target execution of a verified sBPF program `T : ExportsProved.Text` on any `VerifiedTarget`
(`X64Safe.target` on x86-64 or `Arm64Safe.target` on ARM64), supporting arbitrary `TargetSyscallWf` syscalls. -/
theorem tileNativeImage_sound {Arch MState : Type}
    (vt : VerifiedTarget Arch MState packedSemantics)
    (T : Text) (o : OptPreset) {s : Arch}
    (hcode : vt.codeFits s (vt.compile s (T.ir o) (planFor (T.ir o))))
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : vt.Host s (vt.compile s (T.ir o) (planFor (T.ir o))) (T.ir o).version (T.ir o).cfg sys)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : MState}
    (hvm : T.Starts vm) (hm : vt.adequacy.abiEntryRel host vm m)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    (∃ k m', 1 ≤ k ∧ StepN (vt.hostMachine host) k m m' ∧ vt.adequacy.atCleanReturn s m' ∧
      Reads (vt.adequacy.readExitCode s m') (vt.adequacy.readRemCu s m')
        (vt.adequacy.readHaltPc s m') (vt.adequacy.readRetR0 s m') code vmF) ∨
    (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  ExportsProved.image_on vt T o hcode hsys host hvm hm hrun

/-- **Unified per-tile `Sbpf.runFuel` `←` `SkewElide` `←` `SkewMeter` `←` `VerifiedTarget` native execution (`tileMeterElideNative_sound`).**
On every tile and any `VerifiedTarget` (`X64Safe.target` on x86-64 or `Arm64Safe.target` on ARMv8-A):
1. `SkewElide.skewElidePass` reindexes `.fastWin*` across affine `r0..r10` + `.alu64Imm .sub` RPO dominator chains while
   preserving `TargetIrWf` and `CanonicalPlanWf`, and `SkewElide.elideRunFuel` with `0%` cold-block bloat agrees with `T.ir o`;
2. `SkewMeter.checkedMeter` places Knuth spanning-tree potentials (`MeterOk`, `behind = 0` at every `.callSyscall` and `.exit`)
   on `irE := SkewElide.skewElidePass.run (T.ir o)`, preserving exact `YieldObsEq` (`.outOfCompute` vs `.syscallAbort`);
3. `vt.compile` executes natively to a clean ABI return reading back `ExportsProved.Reads` of `Sbpf.runFuel T.prog sys fuel vm`. -/
theorem tileMeterElideNative_sound {Arch MState : Type}
    [vt : VerifiedTarget Arch MState packedSemantics]
    (T : Text) (o : OptPreset) (callee : Nat → Bool) {s : Arch}
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    (host : vt.Host s
      (vt.compile s (SkewElide.skewElidePass.run (T.ir o)) (planFor (SkewElide.skewElidePass.run (T.ir o))))
      (SkewElide.skewElidePass.run (T.ir o)).version (SkewElide.skewElidePass.run (T.ir o)).cfg sys)
    (hfit : vt.codeFits s
      (vt.compile s (SkewElide.skewElidePass.run (T.ir o)) (planFor (SkewElide.skewElidePass.run (T.ir o)))))
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {ms : MState}
    (hvm : T.Starts vm)
    (habi : vt.adequacy.abiEntryRel host vm ms)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    let ir := T.ir o
    let irE := SkewElide.skewElidePass.run ir
    let planE := planFor irE
    let meterE := SkewMeter.checkedMeter irE planE.blocks callee
    SkewMeter.MeterOk irE planE.blocks callee meterE ∧
    (∃ vmIr,
      SkewElide.elideRunFuel ir (SkewElide.checkedElide ir) sys fuel vm = .halt code vmIr ∧
      OutcomeObsEq (SkewMeter.runChordStitchedFuel irE planE.blocks meterE sys fuel vm).2 (.halt code vmIr) ∧
      SkewMeter.YieldObsEq
        (SkewMeter.runChordStitchedFuel irE planE.blocks meterE sys fuel vm)
        (SkewMeter.runPackedYieldsFuel irE sys fuel vm) ∧
      Trjitt.EndToEnd.VmExitObsEq code vmIr vmF) ∧
    ((∃ k ms', 1 ≤ k ∧ StepN (vt.hostMachine host) k ms ms' ∧ vt.adequacy.atCleanReturn s ms' ∧
      Reads (vt.adequacy.readExitCode s ms') (vt.adequacy.readRemCu s ms')
        (vt.adequacy.readHaltPc s ms') (vt.adequacy.readRetR0 s ms') code vmF) ∨
     (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0)) := by
  intro ir irE planE meterE
  have hir : TargetIrWf ir := T.wf o
  have hirE : TargetIrWf irE := SkewElide.skewElidePass_targetIrWf ir hir
  have hplanE := SkewElide.skewElidePass_canonPlanWf ir hir
  have hmeter : SkewMeter.MeterOk irE planE.blocks callee meterE :=
    SkewMeter.canonicalPlan_checkedMeter_ok callee hirE hplanE
  obtain ⟨v, hv, obs⟩ := T.runs o hsys hvm hrun
  have helide : SkewElide.elideRunFuel ir (SkewElide.checkedElide ir) sys fuel vm = .halt code v := by
    rw [SkewElide.elideRunFuel_eq_packedRunFuel]; exact hv
  have hvE : packedSemantics.runFuel irE sys fuel vm = .halt code v := by
    unfold PackedSemantics.runFuel at hv ⊢
    rw [winReindexRel_runState_eq (SkewElide.skewElidePass_rel ir) sys fuel { vm := vm }
      (packedIrStateValid_init vm)]
    exact hv
  have hchord := SkewMeter.chord_syscall_yieldObsEq_sound irE planE.blocks callee meterE sys hmeter fuel vm
  have hchordObs : OutcomeObsEq (SkewMeter.runChordStitchedFuel irE planE.blocks meterE sys fuel vm).2
      (.halt code v) := by
    have h2 := hchord.2.2
    rwa [hvE] at h2
  refine ⟨hmeter, ⟨v, helide, hchordObs, hchord.2.1, obs⟩, ?_⟩
  let CS := SkewElide.skewElideTargetCompose vt s ir hir sys hsys host hfit
  rcases SkewElide.skewElide_target_sound (vt := vt) s ir hir sys hsys host hfit
      (T.entry_state o hvm) habi helide with
    ⟨_, g, ms', hk, _, _, hsteps, hclean, hreads⟩ | ⟨hc, hncu⟩
  · exact .inl ⟨(CS.down.run g).1, ms', hk, hsteps, hclean, Reads.of_obs hreads obs⟩
  · exact .inr ⟨hc, by rw [← obs.2.1]; exact hncu⟩

/-- **Per-tile `KindHandover ▷ SlotSpecialize.resumeBase` stitched execution with syscalls (`tileKindStitch_sound`).**
Either `hrun` finishes the program directly inside the merged trace graph (`.done o`), or it flushes at a verified
mid-execution cut-point (`.handover hs`) and crosses via `SkewSpan.KindHandoverStitch` (`Skew.stitchSkew`) to
`resumeBase (liftVerifiedProgram P) hs.pc` with exact `OutcomeObsEq` at every continuation fuel `e`. -/
theorem tileKindStitch_sound {P : VerifiedProgram} {L : Lims} {S : CallSpec} {sys : SyscallHandler}
    (hS : Obeys sys S) {G : HGraph} {A : Array KSt} {F_bound : Nat}
    (hC : FollowsH P L S G A F_bound)
    (hlift : LiftExact P)
    (hag : ∀ i, i < (liftVerifiedProgram P).numSlots →
      DirectEntries.agrees (liftVerifiedProgram P) i = true)
    {p : VmState} (hp : Starts P L p) {f n : Nat} (hf : f * F_bound < 2 ^ 62) (hcu : 0 ≤ p.cu.toInt)
    {out : HOutcome}
    (hh : hrun P.version sys G f n 0 #[p.regs[2]!, p.cu.toUInt64] p.mem p.returnData p.returnProgramId = some out)
    (ho : out.unitsOk) :
    match out with
    | .done o =>
      ∃ k z, (∀ e, runFuel P sys (k + e) p = .halt .ok z) ∧
        z.getReg 0 = o.r0 ∧ z.cu.toUInt64 = o.units ∧
        z.returnData = o.returnData ∧ z.returnProgramId = o.returnProgramId ∧
        SameAccounts z.mem o.mem
    | .handover hs =>
      ∃ (c : (kindHandoverInterface P L sys G f n).Cross)
        (gFast : (kindFastSkew P L sys G f n).B.Run
          ((kindFastSkew P L sys G f n).realizeAt ⟨p, hp, hcu⟩)
          ((kindFastSkew P L sys G f n).observeAt ((kindHandoverInterface P L sys G f n).src c))),
        c.1.1 = p ∧ c.1.2.2 = hs ∧
        ∀ e, OutcomeObsEq
          (packedSemantics.runFuel (resumeBase (liftVerifiedProgram P) hs.pc) sys e c.1.2.1)
          (runFuel P sys (gFast.1.1 + e) p) := by
  cases out with
  | done o =>
    exact hC.sound hS hp hf hcu hh ho
  | handover hs =>
    exact kindHandover_stitch_sound hS hC hlift hag hp hf hcu hh

/-! ## 2. Multi-tile out-of-order `parallelSkew` fleet & zero-stall Frontier barriers -/

section MultiTileFleet
variable {numTiles : Nat}
variable {TileA TileM TileC : Fin numTiles → Comp}

/-- **Multi-tile stacked skew fleet (`tileFleetStack`).**
Each tile `i : Fin numTiles` stacks an upper speculative transaction bridge `U i` over a lower stitched/native machine
bridge `L i`. Because `stackToParallelLeg` and `parallelToStackLeg` are mutually inverse, opposite layers may lead on
different tiles at the same instant (e.g. Frontier committing block `N` on tile `i` while Wavefront leads in block `N + 1`
on tile `j`). -/
def tileFleetStack (U : ∀ i, Skew (TileA i) (TileM i)) (L : ∀ i, Skew (TileM i) (TileC i))
    (tr to : ∀ i, Test (TileM i)) :
    Skew (parallelComp TileA) (parallelComp TileC) :=
  parallelSkew fun i => Skew.compose (U i) (L i) (tr i) (to i)

theorem tileFleet_commutes_with_compose
    (U : ∀ i, Skew (TileA i) (TileM i)) (L : ∀ i, Skew (TileM i) (TileC i))
    (x : (Skew.both (parallelSkew U) (parallelSkew L)).State)
    (y : (parallelComp fun i => Skew.both (U i) (L i)).State) :
    (parallelToStackLeg U L).at_ ((stackToParallelLeg U L).at_ x) = x ∧
    (stackToParallelLeg U L).at_ ((parallelToStackLeg U L).at_ y) = y :=
  ⟨stackToParallel_left_inv U L x, stackToParallel_right_inv U L y⟩

/-- **Single-tile Frontier barrier flush (`fleetSelectiveFlush_sound`).**
When the Frontier needs the speculative result executing on tile `commitTile : Fin numTiles`, flushing with selector
`fun i => decide (i = commitTile)` brings `commitTile` to an observation point within `K` concrete steps while every
other speculative tile `i ≠ commitTile` incurs `0` steps (`ComponentFlushed.idle`). -/
theorem fleetSelectiveFlush_sound
    {U : ∀ i, Skew (TileA i) (TileM i)} {L : ∀ i, Skew (TileM i) (TileC i)}
    {tr to : ∀ i, Test (TileM i)} {S : ∀ i, Test (TileC i)}
    {cost : ∀ i {x y}, (TileC i).Run x y → Nat} {K : Nat}
    (commitTile : Fin numTiles)
    (hU : (U commitTile).Observes (to commitTile))
    (hL : (L commitTile).Observes (fun k => S commitTile k ∧ cost commitTile k ≤ K))
    (hStayZero : ∀ i (x : (TileC i).State), cost i ((TileC i).stay x) = 0)
    (r : ∀ i, (Skew.compose (U i) (L i) (tr i) (to i)).RealizePt)
    {z : ∀ i, (TileC i).State}
    (f : ∀ i, (TileC i).Run ((Skew.compose (U i) (L i) (tr i) (to i)).down.at_
      ((Skew.compose (U i) (L i) (tr i) (to i)).realizeAt (r i))) (z i)) :
    ∃ (z' : ∀ i, (TileC i).State) (k : ∀ i, (TileC i).Run (z i) (z' i)),
      cost commitTile (k commitTile) ≤ K ∧
      (∀ i, i ≠ commitTile → cost i (k i) = 0) ∧
      (∀ i, ComponentFlushed (Skew.compose (U i) (L i) (tr i) (to i)) (S i) (r i) (f i)
        (decide (i = commitTile)) (z' i) (k i)) := by
  have hObs : ∀ i, decide (i = commitTile) = true →
      (Skew.compose (U i) (L i) (tr i) (to i)).Observes (fun k => S i k ∧ cost i k ≤ K) := by
    intro i hi
    have heq : i = commitTile := of_decide_eq_true hi
    subst heq
    exact Skew.compose_observes hU hL
  obtain ⟨z', k, hle, hzero, hfl⟩ :=
    selectiveObserveWithin (I := fun i => Skew.compose (U i) (L i) (tr i) (to i))
      (S := S) (cost := cost) (K := K) (fun i => decide (i = commitTile)) hObs hStayZero r f
  exact ⟨z', k, hle commitTile, fun i hne => hzero i (decide_eq_false hne), hfl⟩

end MultiTileFleet

/-! ## 3. Four-tier `EarlyKernel` validation & selective chunk/balance commit -/

/-- Per-account validation and selective-merge metadata recorded by a speculative `WaveState` run on snapshot `snap`
and checked at Frontier commit turn against live committed bank `B`. -/
structure AccountCommitMeta where
  seenVer          : UInt64
  curVer           : UInt64
  ovEq             : Bool
  hdrSame          : Bool
  dataReadTouched  : Bool
  postLam          : UInt64
  lamLo            : UInt64
  lamHi            : UInt64
  readChunks       : UInt64
  writtenChunks    : UInt64
  fullWrittenChunks : UInt64
  dirtyChunksSince : UInt64
  chunkShift       : UInt64
  useChunkMerge    : Bool
  checks           : List Check

/-- Account-level selective commit function used by the Frontier:
    - When `useChunkMerge = true` (Tier 3 selective chunk path), merges only `writtenChunks` from the early post-image
      and shifts `lamports` by `balance (snap g).lam postLam (B g).lam`.
    - Otherwise applies the exact marked write/move delta `c.on moved B g` (covering Tier 0 version/overlay match,
      Tier 1 unread-data write-lock severing, and Tier 2 `[least, most]` balance shifts). -/
def commitAccount (snap B : Bank) (c : Change) (moved : Moves) (m : Nat → AccountCommitMeta) (g : Nat) : AcctSt :=
  let mg := m g
  if mg.useChunkMerge then
    mergeAccountChunks mg.writtenChunks mg.chunkShift (c.on moved snap g) (B g)
      (balance (snap g).lam mg.postLam (B g).lam)
  else
    c.on moved B g

/-- Soundness invariants for a speculative early run `q` of transaction `t` on snapshot/overlay bank `snap`
validated against live Frontier bank `B`. -/
structure WaveCommitValid (t : Tx) (q : Look (Option (Change × Receipt)))
    (snap B : Bank) (c : Change) (r : Receipt) (m : Nat → AccountCommitMeta) : Prop where
  runs    : Runs t q
  early   : (q.run snap fun _ => 0).val = some (c, r)
  tierWit : ∀ g, t.names g = true →
    TierWitness q snap B g (m g).seenVer (m g).curVer (m g).ovEq (m g).hdrSame (m g).dataReadTouched
      (m g).postLam (m g).lamLo (m g).lamHi (m g).readChunks (m g).dirtyChunksSince (m g).chunkShift (m g).checks
  tierOk  : ∀ g, t.names g = true →
    accountTier (m g).seenVer (m g).curVer (m g).ovEq (m g).hdrSame (m g).dataReadTouched
      (m g).lamLo (m g).lamHi (B g).lam (m g).readChunks (m g).dirtyChunksSince ≠ 0
  chunkOk : ∀ g, (m g).useChunkMerge = true →
    t.names g = true ∧
    roomOk (m g).lamLo (m g).lamHi (B g).lam = true ∧
    c.wr g .lam = false ∧
    c.wr g .len = false ∧
    (∀ j, c.wr g (.owner j) = false) ∧
    (∀ o, c.wr g (.data o) = true → ((m g).writtenChunks &&& chunkBit o.toUInt64 (m g).chunkShift) ≠ 0) ∧
    (∀ o, ((m g).fullWrittenChunks &&& chunkBit o.toUInt64 (m g).chunkShift) ≠ 0 → c.wr g (.data o) = true) ∧
    chunkMergeOk (m g).writtenChunks (m g).fullWrittenChunks (m g).dirtyChunksSince = true

/-- **Four-tier `WaveState` selective commit theorem (`tieredCommit_turn_sound`).**
Whenever every named account of `t` passes `accountTier` (Tier 0 version/overlay `verOk`, Tier 1 unread-data severing
`unreadDataOk`, or Tier 3 64-bit `chunksOk` + `[lamLo, lamHi]` balance rooms) and any account opting into whole-chunk
selective merge passes `chunkMergeOk`, `commitAccount` produces the exact byte-for-byte state of running `t` directly
on the live Frontier bank `B`, yielding a valid `FramedTurn Tx.run`. -/
theorem tieredCommit_turn_sound {t : Tx} {q : Look (Option (Change × Receipt))}
    {snap B : Bank} {c : Change} {r : Receipt} {m : Nat → AccountCommitMeta}
    (hv : WaveCommitValid t q snap B c r m) :
    let moved := (q.run snap fun _ => 0).moved
    let B' := commitAccount snap B c moved m
    t.run B = some (B', r) ∧
    FramedTurn Tx.run t B B' r ∧
    Turn t B (B', r) := by
  intro moved B'
  have htake : t.run B = some (c.on moved B, r) :=
    accountTier_take_sound hv.runs hv.early hv.tierWit hv.tierOk
  have hEq : B' = c.on moved B := by
    funext g
    unfold B' commitAccount
    dsimp only
    cases hcm : (m g).useChunkMerge with
    | false => rfl
    | true =>
      obtain ⟨hname, hroom, hwLam, hwLen, hwOwn, hwrCov, hfull, hmOk⟩ := hv.chunkOk g hcm
      have hw := hv.tierWit g hname
      exact chunkMergeOk_commit_sound hw.noted hroom hwLam hwLen hwOwn hwrCov hfull hw.dirty hmOk
  have hsnap : t.run snap = some (c.on moved snap, r) := by
    rw [hv.runs.run snap, hv.early]; rfl
  have hrunB : t.run B = some (B', r) := by
    rw [hEq]; exact htake
  exact ⟨hrunB,
    by
      have hf : FramedTurn Tx.run t B (commitAccount snap B c moved m) r :=
        FramedTurn.rebased (fun X => commitAccount snap X c moved m) hsnap hrunB
      exact hf,
    .runs hrunB⟩

/-- **Tier 2 SPL-Token `u64 amount` (`offset = 64`) & lamport non-wrapping shift soundness (`splToken_room_shift_sound`).**
Within any closed `[leastEnd, mostEnd]` balance room, shifting an account's `dataWord` at `splTokenAmountOff` (`64`)
never wraps mod `2^64`, applies the exact integer delta `post - seen`, and preserves every byte outside `64..72`. -/
theorem splToken_room_shift_sound (a : AcctSt) (lo hi seen post : UInt64)
    (h : roomOk (leastEnd lo seen post) (mostEnd hi seen post) (dataWord a splTokenAmountOff) = true) :
    let a' := writeDataWord a splTokenAmountOff (balance seen post (dataWord a splTokenAmountOff))
    0 ≤ ((dataWord a splTokenAmountOff).toNat : Int) + ((post.toNat : Int) - (seen.toNat : Int)) ∧
    ((dataWord a splTokenAmountOff).toNat : Int) + ((post.toNat : Int) - (seen.toNat : Int)) < 2 ^ 64 ∧
    ((dataWord a' splTokenAmountOff).toNat : Int) =
      ((dataWord a splTokenAmountOff).toNat : Int) + ((post.toNat : Int) - (seen.toNat : Int)) ∧
    ∀ p, (∀ k < 8, p ≠ .data (splTokenAmountOff + k)) → a'.at p = a.at p :=
  dataWord_shift_sound a splTokenAmountOff lo hi seen post h

/-! ## 4. Multi-tile `WaveState` & cross-block `stream_guess` block-replay adequacy -/

/-- One Frontier commit decision for transaction `t` on live bank `B` in a multi-tile `WaveState` schedule:
    - `specCommit`: tile `tileIdx` was selectively flushed (leaving sibling tiles `j ≠ tileIdx` running untouched) and its
      speculative run on snapshot/overlay `snap` (possibly fed by uncommitted predecessors or cross-block `stream_guess`
      predicted sysvars via `seenVer = overlay_`) passed 4-tier `WaveCommitValid` and committed selectively;
    - `conflictRerun`: `accountTier = 0` detected a true read/write or sysvar-prediction conflict, so the Frontier ran `t`
      in-turn on `B`. -/
inductive WaveTurn (numTiles : Nat) (t : Tx) (B : Bank) : Bank → Receipt → Prop
  | specCommit (tileIdx : Fin numTiles)
      {q : Look (Option (Change × Receipt))} {snap : Bank} {c : Change} {r : Receipt}
      {m : Nat → AccountCommitMeta} :
      WaveCommitValid t q snap B c r m →
      WaveTurn numTiles t B (commitAccount snap B c (q.run snap fun _ => 0).moved m) r
  | conflictRerun {B' : Bank} {r : Receipt} :
      t.run B = some (B', r) →
      WaveTurn numTiles t B B' r

theorem WaveTurn.toFramedTurn {numTiles : Nat} {t : Tx} {B B' : Bank} {r : Receipt}
    (h : WaveTurn numTiles t B B' r) :
    FramedTurn Tx.run t B B' r := by
  cases h with
  | specCommit _ hv => exact (tieredCommit_turn_sound hv).2.1
  | conflictRerun hrun => exact .inTurn hrun

/-- An out-of-order multi-tile `WaveState` commit schedule over a list of transactions `ts`. -/
inductive WaveSchedule (numTiles : Nat) : List Tx → Bank → Bank → List Receipt → Prop
  | nil (B : Bank) : WaveSchedule numTiles [] B B []
  | cons {t : Tx} {ts : List Tx} {B B₁ B₂ : Bank} {r : Receipt} {rs : List Receipt} :
      WaveTurn numTiles t B B₁ r →
      WaveSchedule numTiles ts B₁ B₂ rs →
      WaveSchedule numTiles (t :: ts) B B₂ (r :: rs)

theorem WaveSchedule.toFramedCourse {numTiles : Nat} {ts : List Tx} {B B' : Bank} {rs : List Receipt}
    (h : WaveSchedule numTiles ts B B' rs) :
    FramedCourse Tx.run ts B B' rs := by
  induction h with
  | nil B => exact .nil B
  | cons ht _ ih => exact .cons ht.toFramedTurn ih

theorem WaveSchedule.append {numTiles : Nat} {xs ys : List Tx} {B₀ B₁ B₂ : Bank} {rs₁ rs₂ : List Receipt}
    (h₁ : WaveSchedule numTiles xs B₀ B₁ rs₁)
    (h₂ : WaveSchedule numTiles ys B₁ B₂ rs₂) :
    WaveSchedule numTiles (xs ++ ys) B₀ B₂ (rs₁ ++ rs₂) := by
  induction h₁ with
  | nil _ => exact h₂
  | cons ht _ ih => exact .cons ht (ih h₂)

/-- `SkewSpan.replayWorld Tx.run` agrees identically with `PathWindow.serial`. -/
theorem replayWorld_eq_serial : ∀ (ts : List Tx) (B : Bank),
    replayWorld Tx.run ts B = serial ts B
  | [], _ => rfl
  | t :: ts, B => by
    unfold replayWorld serial
    cases t.run B with
    | none => rfl
    | some br =>
      obtain ⟨B₁, r⟩ := br
      simp only [Option.bind_some, replayWorld_eq_serial ts B₁]

/-- Sequential `serial` replay splits cleanly across block boundaries (`blockN ++ blockN1`). -/
theorem serial_append : ∀ (xs ys : List Tx) (B₀ : Bank),
    serial (xs ++ ys) B₀ =
      (serial xs B₀).bind fun (B₁, rs₁) =>
        (serial ys B₁).map fun (B₂, rs₂) => (B₂, rs₁ ++ rs₂)
  | [], ys, B₀ => by
    simp only [List.nil_append, serial, Option.bind_some]
    cases serial ys B₀ with
    | none => rfl
    | some p => cases p; rfl
  | t :: xs, ys, B₀ => by
    simp only [List.cons_append, serial]
    cases t.run B₀ with
    | none => rfl
    | some p =>
      rcases p with ⟨B₁, r⟩
      simp only [Option.bind_some, serial_append xs ys B₁]
      cases serial xs B₁ with
      | none => rfl
      | some q =>
        rcases q with ⟨B₂, rs₁⟩
        simp only [Option.map_some, Option.bind_some]
        cases serial ys B₂ with
        | none => rfl
        | some w =>
          rcases w with ⟨B₃, rs₂⟩
          rfl

/-- **End-to-end multi-tile `WaveState` block-stream replay adequacy (`waveState_stream_replay_sound`).**
Any multi-tile out-of-order speculative schedule `WaveSchedule` (combining 4-tier `EarlyKernel` commits, uncommitted
overlays, and conflict fallbacks across `numTiles` parallel tiles) produces the exact `Bank` and `List Receipt` of
sequential Solana `serial` execution. -/
theorem waveState_stream_replay_sound {numTiles : Nat} {ts : List Tx} {B₀ B' : Bank} {rs : List Receipt}
    (h : WaveSchedule numTiles ts B₀ B' rs) :
    serial ts B₀ = some (B', rs) := by
  rw [← replayWorld_eq_serial]
  exact framedReplay_sound Tx.run h.toFramedCourse

/-- **Unified cross-block `stream_guess` + `parallelSkew` + `KindHandover` two-block adequacy (`waveState_twoBlock_stream_guess_sound`).**
Suppose `numTiles` tiles run concurrently in `parallelSkew`:
1. While Frontier commits `blockN` from `B₀` to `(B₁, rsN)` (`hBlockN`), Wavefront tiles execute `blockN1` early against
   uncommitted overlays and predicted `N + 1` sysvars (`seenVer = overlay_`), committing `(B₂, rsN1)` once Frontier crosses
   the block boundary (`hBlockN1`),
2. At every tile flush `commitTile`, `fleetSelectiveFlush_sound` bounds `commitTile`'s observation slack by `K` steps while
   every sibling speculative tile `i ≠ commitTile` incurs `0` stall steps (`ComponentFlushed.idle`).
Then the combined two-block execution equals exact sequential Solana replay of `blockN` followed by `blockN1`:
`serial blockN B₀ = some (B₁, rsN)`, `serial blockN1 B₁ = some (B₂, rsN1)`, and
`serial (blockN ++ blockN1) B₀ = some (B₂, rsN ++ rsN1)`. -/
theorem waveState_twoBlock_stream_guess_sound
    {numTiles : Nat}
    {TileA TileM TileC : Fin numTiles → Comp}
    {U : ∀ i, Skew (TileA i) (TileM i)} {L : ∀ i, Skew (TileM i) (TileC i)}
    {tr to : ∀ i, Test (TileM i)} {S : ∀ i, Test (TileC i)}
    {cost : ∀ i {x y}, (TileC i).Run x y → Nat} {K : Nat}
    (commitTile : Fin numTiles)
    (hU : (U commitTile).Observes (to commitTile))
    (hL : (L commitTile).Observes (fun k => S commitTile k ∧ cost commitTile k ≤ K))
    (hStayZero : ∀ i (x : (TileC i).State), cost i ((TileC i).stay x) = 0)
    (r : ∀ i, (Skew.compose (U i) (L i) (tr i) (to i)).RealizePt)
    {z : ∀ i, (TileC i).State}
    (f : ∀ i, (TileC i).Run ((Skew.compose (U i) (L i) (tr i) (to i)).down.at_
      ((Skew.compose (U i) (L i) (tr i) (to i)).realizeAt (r i))) (z i))
    {blockN blockN1 : List Tx} {B₀ B₁ B₂ : Bank} {rsN rsN1 : List Receipt}
    (hBlockN : WaveSchedule numTiles blockN B₀ B₁ rsN)
    (hBlockN1 : WaveSchedule numTiles blockN1 B₁ B₂ rsN1) :
    serial blockN B₀ = some (B₁, rsN) ∧
    serial blockN1 B₁ = some (B₂, rsN1) ∧
    serial (blockN ++ blockN1) B₀ = some (B₂, rsN ++ rsN1) ∧
    ∃ (z' : ∀ i, (TileC i).State) (k : ∀ i, (TileC i).Run (z i) (z' i)),
      cost commitTile (k commitTile) ≤ K ∧
      (∀ i, i ≠ commitTile → cost i (k i) = 0) ∧
      (∀ i, ComponentFlushed (Skew.compose (U i) (L i) (tr i) (to i)) (S i) (r i) (f i)
        (decide (i = commitTile)) (z' i) (k i)) :=
  ⟨waveState_stream_replay_sound hBlockN,
   waveState_stream_replay_sound hBlockN1,
   waveState_stream_replay_sound (hBlockN.append hBlockN1),
   fleetSelectiveFlush_sound commitTile hU hL hStayZero r f⟩

/-! ## 5. Concrete 3-tile cross-block `WaveState` + `stream_guess` witness -/

namespace MultiTileWitness

/-- Accounts in the 3-tile 2-block witness:
    - Account `0`: shared fee payer (shifted via Tier 2 `[least, most]` balance room!),
    - Account `1`: hot write-locked authority/oracle account (`data[0]` overwritten by Tx `(N, 0)`, write-lock severed by
      Tx `(N, 1)` via **Tier 1 `unreadDataOk`** because Tx `(N, 1)` never reads `account.data`!),
    - Account `2`: shared DeFi pool account (`192` bytes = three 64-byte chunks at `shift = 6`:
      Tx `(N, 0)` writes chunk `0` (`offset 0`), while Tx `(N, 1)` reads & writes chunk `2` (`offset 128`) concurrently via
      **Tier 3 `chunksOk` + `chunkMergeOk` + `mergeAccountChunks`**!),
    - Account `3`: `Clock` sysvar predicted across the `N → N + 1` slot boundary for Tx `(N + 1, 0)` via **Tier 0 `overlay_`**
      (`stream_guess` cross-block execution on Tile 2!). -/
def mkWitnessAcct (lam : UInt64) (b0 b128 : UInt8) : AcctSt where
  lam := lam
  owner _ := 0
  len := 192
  data o := if o = 0 then b0 else if o = 128 then b128 else 0

def initBank : Bank
  | 0 => mkWitnessAcct 1000 0 0
  | 1 => mkWitnessAcct 500 10 0
  | 2 => mkWitnessAcct 2000 7 41
  | 3 => mkWitnessAcct 1 99 0     -- Slot N Clock sysvar (`data[0] = 99`, rotates to `100` at Slot N+1!)
  | _ => .gone

/-- End-of-Block-N sysvar rotation (`Clock` advances from slot `99` to slot `100` as Tx `(N, 1)` or slot boundary updates it). -/
def txN0Look : Look (Option (Change × Receipt)) :=
  .atLeast 0 10 fun ok =>
    if ok then
      .move 0 (-10) (.move 1 10
        (.done (some (
          ⟨fun g p => decide ((g = 1 ∧ p = .data 0) ∨ (g = 2 ∧ p = .data 0) ∨ (g = 3 ∧ p = .data 0)),
           fun g =>
             if g = 1 then mkWitnessAcct 0 77 0
             else if g = 2 then mkWitnessAcct 0 55 0
             else mkWitnessAcct 0 100 0⟩,
          ⟨12, none⟩))))
    else
      .done none

def txN0 : Tx where
  run B := (txN0Look.run B fun _ => 0).val.map fun (c, r) => (c.on (txN0Look.run B fun _ => 0).moved B, r)
  names g := decide (g < 4)
  path := none

/-- Tx `(N, 1)` runs speculatively on Tile 1 against `initBank` BEFORE `txN0` commits:
    - Checks fee payer `0` has `≥ 20` and `≥ 100`, debits `20` to account `1` (Tier 2 balance room `[100, none_]`),
    - Touches write-locked authority account `1` ONLY by moving `+20` lamports without reading `1.data` (Tier 1 `unreadDataOk`!),
    - Reads `2.data[128]` (chunk 2 at `shift = 6`) and writes `v + 1` to `2.data[128]` (Tier 3 `chunksOk` + `chunkMergeOk`
      disjoint from `txN0`'s write to chunk 0 `2.data[0]`!). -/
def txN1Look : Look (Option (Change × Receipt)) :=
  .atLeast 0 20 fun feeOk =>
    if feeOk then
      .move 0 (-20) (.atLeast 0 80 fun roomOk =>
        if roomOk then
          .move 1 20 (.read 2 (.data 128) fun v =>
            .done (some (
              ⟨fun g p => decide (g = 2 ∧ p = .data 128),
               fun _ => mkWitnessAcct 0 0 (v + 1).toNat.toUInt8⟩,
              ⟨18, none⟩)))
        else .done none)
    else .done none

def txN1 : Tx where
  run B := (txN1Look.run B fun _ => 0).val.map fun (c, r) => (c.on (txN1Look.run B fun _ => 0).moved B, r)
  names g := decide (g < 3)
  path := none

theorem txN1_runs : Runs txN1 txN1Look where
  run _ := rfl
  asks B a ha := by
    revert ha
    simp only [txN1Look, Look.run]
    cases decide (20 - (0 : Int) ≤ ((B 0).lam.toNat : Int))
    · simp only [Look.run, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      rintro rfl; rfl
    · simp only [Look.run, ↓reduceIte]
      cases decide (80 - ((0 : Int) + -20) ≤ ((B 0).lam.toNat : Int))
      · simp only [Look.run, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl) <;> rfl
      · simp only [Look.run, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl | rfl) <;> rfl
  stores B c r hr g hg := by
    have hg3 : 3 ≤ g := by simpa [txN1] using hg
    have g0 : g ≠ 0 := by omega
    have g1 : g ≠ 1 := by omega
    have g2 : g ≠ 2 := by omega
    revert hr
    simp only [txN1Look, Look.run]
    cases decide (20 - (0 : Int) ≤ ((B 0).lam.toNat : Int))
    · simp [Look.run]
    · simp only [Look.run, ↓reduceIte]
      cases decide (80 - ((0 : Int) + -20) ≤ ((B 0).lam.toNat : Int))
      · simp [Look.run]
      · simp only [Look.run, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
        rintro ⟨rfl, rfl⟩
        exact ⟨fun p => by simp [g2], by simp [g0, g1]⟩

/-- Cross-block `stream_guess` transaction Tx `(N + 1, 0)` running early on Tile 2 against predicted Slot `N + 1` overlay
(`Clock.data[0] = 100` and uncommitted pool state `2.data[128] = 42` via Tier 0 `seenVer = overlay_`). -/
def txN1_0Look : Look (Option (Change × Receipt)) :=
  .read 3 (.data 0) fun slotByte =>
    .read 2 (.data 128) fun poolByte =>
      .done (some (
        ⟨fun g p => decide (g = 2 ∧ p = .data 128),
         fun _ => mkWitnessAcct 0 0 (slotByte + poolByte).toNat.toUInt8⟩,
        ⟨9, none⟩))

def txN1_0 : Tx where
  run B := (txN1_0Look.run B fun _ => 0).val.map fun (c, r) => (c.on (txN1_0Look.run B fun _ => 0).moved B, r)
  names g := decide (g = 2 ∨ g = 3)
  path := none

theorem txN1_0_runs : Runs txN1_0 txN1_0Look where
  run _ := rfl
  asks B a ha := by
    revert ha
    simp only [txN1_0Look, Look.run, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl) <;> rfl
  stores B c r hr g hg := by
    have hg' : g ≠ 2 ∧ g ≠ 3 := by
      simpa [txN1_0] using hg
    revert hr
    simp only [txN1_0Look, Look.run, Option.some.injEq, Prod.mk.injEq]
    rintro ⟨rfl, rfl⟩
    exact ⟨fun p => by simp [hg'.1], trivial⟩

/-- Bank after Tx `(N, 0)` commits on Tile 0 (`0.lam = 990`, `1.lam = 510`, `1.data[0] = 77`, `2.data[0] = 55`, `3.data[0] = 100`). -/
def afterTxN0 : Bank :=
  let r0 := txN0Look.run initBank fun _ => 0
  let c0 : Change :=
    ⟨fun g p => decide ((g = 1 ∧ p = .data 0) ∨ (g = 2 ∧ p = .data 0) ∨ (g = 3 ∧ p = .data 0)),
     fun g =>
       if g = 1 then mkWitnessAcct 0 77 0
       else if g = 2 then mkWitnessAcct 0 55 0
       else mkWitnessAcct 0 100 0⟩
  c0.on r0.moved initBank

/-- Predicted cross-block `stream_guess` overlay snapshot seen by Tile 2 when running Tx `(N + 1, 0)` early! -/
def streamGuessSnap : Bank
  | 0 => mkWitnessAcct 970 0 0
  | 1 => mkWitnessAcct 530 77 0
  | 2 => mkWitnessAcct 2000 55 42
  | 3 => mkWitnessAcct 1 100 0
  | _ => .gone

/-- Per-account 4-tier metadata validating Tile 1's early run of `txN1` (on `initBank`) against `afterTxN0`:
    - Account `0` (fee payer): Tier 1 (`unreadDataOk` with `lamLo = 100, lamHi = none_`, `afterTxN0 0` has `990 ∈ [100, none_]`)!
    - Account `1` (hot authority): Tier 1 (`unreadDataOk` severing `1.data[0]` mutation `10 → 77`, `510 ∈ [0, none_ - 20]`)!
    - Account `2` (shared pool): Tier 3 (`chunksOk`: `readChunks = chunkBit 128 6`, `dirtyChunksSince = chunkBit 0 6`, disjoint!)! -/
def metaTxN1 : Nat → AccountCommitMeta
  | 0 =>
    { seenVer := 1, curVer := 2, ovEq := false, hdrSame := true, dataReadTouched := false
      postLam := 980, lamLo := 100, lamHi := none_,
      readChunks := 0, writtenChunks := 0, fullWrittenChunks := 0, dirtyChunksSince := 0,
      chunkShift := 6, useChunkMerge := false,
      checks := [(1000, 20), (980, 80), (980, 0)] }
  | 1 =>
    { seenVer := 1, curVer := 2, ovEq := false, hdrSame := true, dataReadTouched := false
      postLam := 520, lamLo := 0, lamHi := none_ - 20,
      readChunks := 0, writtenChunks := 0, fullWrittenChunks := 0, dirtyChunksSince := chunkBit 0 6,
      chunkShift := 6, useChunkMerge := false,
      checks := [(500, 0 - 20), (520, 0)] }
  | 2 =>
    { seenVer := 1, curVer := 2, ovEq := false, hdrSame := true, dataReadTouched := true
      postLam := 2000, lamLo := 0, lamHi := none_,
      readChunks := chunkBit 128 6, writtenChunks := chunkBit 128 6, fullWrittenChunks := 0,
      dirtyChunksSince := chunkBit 0 6,
      chunkShift := 6, useChunkMerge := true,
      checks := [(2000, 0)] }
  | _ =>
    { seenVer := 1, curVer := 1, ovEq := false, hdrSame := true, dataReadTouched := false
      postLam := 0, lamLo := 0, lamHi := none_,
      readChunks := 0, writtenChunks := 0, fullWrittenChunks := 0, dirtyChunksSince := 0,
      chunkShift := 6, useChunkMerge := false,
      checks := [] }

/-- Per-account Tier 0 `overlay_` metadata validating Tile 2's cross-block `stream_guess` run of `txN1_0`
    (on `streamGuessSnap`) once Block `N` finishes committing! -/
def metaTxN1_0 : Nat → AccountCommitMeta := fun g =>
  { seenVer := overlay_, curVer := 9, ovEq := true, hdrSame := true, dataReadTouched := true
    postLam := (streamGuessSnap g).lam, lamLo := 0, lamHi := none_,
    readChunks := chunkBit 0 6 ||| chunkBit 128 6,
    writtenChunks := 0, fullWrittenChunks := 0, dirtyChunksSince := 0,
    chunkShift := 6, useChunkMerge := false,
    checks := [((streamGuessSnap g).lam, 0)] }

private theorem on_data (c : Change) (m : Moves) (X : Bank) (g o : Nat) :
    (c.on m X g).data o = if c.wr g (.data o) then (c.vals g).data o else (X g).data o := by
  apply UInt8.toNat_inj.mp
  have h := on_at c m X g (pl := .data o) nofun
  cases hw : c.wr g (.data o) <;> simpa [AcctSt.at, hw] using h

/-- **Concrete 3-tile 2-block `WaveState` + `stream_guess` witness theorem (`twoBlock_waveState_witness_sound`).**
Exercises Tier 0 `overlay_` (cross-block `stream_guess` predicted `Clock` sysvar + uncommitted pool output on Tile 2),
Tier 1 `unreadDataOk` (severing `1.data[0]` write-lock on Tile 1), Tier 2 `[least, most]` shifted fee-payer lamports,
and Tier 3 64-bit `chunksOk` + `chunkMergeOk` + `mergeAccountChunks` (`chunk 2` vs `chunk 0` on shared pool account `2`),
proving exact agreement with 2-block sequential Solana `serial ([txN0, txN1] ++ [txN1_0]) initBank`
(`0.lam = 970`, `1.lam = 530`, `2.data[0] = 55`, `2.data[128] = 142`). -/
theorem twoBlock_waveState_witness_sound :
    ∃ B₁ B₂,
      WaveSchedule 3 [txN0, txN1] initBank B₁ [⟨12, none⟩, ⟨18, none⟩] ∧
      WaveSchedule 3 [txN1_0] B₁ B₂ [⟨9, none⟩] ∧
      serial ([txN0, txN1] ++ [txN1_0]) initBank =
        some (B₂, [⟨12, none⟩, ⟨18, none⟩, ⟨9, none⟩]) ∧
      (B₂ 0).lam = 970 ∧ (B₂ 1).lam = 530 ∧
      (B₂ 2).data 0 = 55 ∧ (B₂ 2).data 128 = 142 := by
  have hRun0 : txN0.run initBank = some (afterTxN0, ⟨12, none⟩) := rfl
  let c1 : Change :=
    ⟨fun g p => decide (g = 2 ∧ p = .data 128), fun _ => mkWitnessAcct 0 0 42⟩
  have hEarly1 : (txN1Look.run initBank fun _ => 0).val = some (c1, ⟨18, none⟩) := rfl
  have hSeen1 : (txN1Look.run initBank fun _ => 0).seen =
      [.least 0 20 true, .least 0 100 true, .place 2 (.data 128) 41] := rfl
  have hValid1 : WaveCommitValid txN1 txN1Look initBank afterTxN0 c1 ⟨18, none⟩ metaTxN1 := by
    refine ⟨txN1_runs, hEarly1, ?_, ?_, ?_⟩
    · intro g hg
      have hg3 : g = 0 ∨ g = 1 ∨ g = 2 := by
        have : g < 3 := of_decide_eq_true hg
        omega
      rcases hg3 with rfl | rfl | rfl
      · exact
          { verEq := fun _ h => nomatch h
            ovMatch := fun h => nomatch h
            hdr := fun _ => ⟨fun _ => rfl, rfl⟩
            unread := fun _ o v hm => by rw [hSeen1] at hm; simp at hm
            noted :=
              { all := fun y yes hm => by
                  rw [hSeen1] at hm
                  simp only [List.mem_cons, Ask.least.injEq, reduceCtorEq, List.not_mem_nil, or_false, true_and] at hm
                  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact ⟨(1000, 20), by simp [metaTxN1], by decide, by decide⟩
                  · exact ⟨(980, 80), by simp [metaTxN1], by decide, by decide⟩
                least := by decide +kernel
                most := by decide +kernel
                read := fun v hm => by rw [hSeen1] at hm; simp at hm
                remains := by decide
                last := by simp [metaTxN1] }
            reads := fun h => nomatch h
            dirty := fun o hne => absurd rfl hne }
      · exact
          { verEq := fun _ h => nomatch h
            ovMatch := fun h => nomatch h
            hdr := fun _ => ⟨fun _ => rfl, rfl⟩
            unread := fun _ o v hm => by rw [hSeen1] at hm; simp at hm
            noted :=
              { all := fun y yes hm => by rw [hSeen1] at hm; simp at hm
                least := by decide +kernel
                most := by decide +kernel
                read := fun v hm => by rw [hSeen1] at hm; simp at hm
                remains := by decide
                last := by simp [metaTxN1] }
            reads := fun h => nomatch h
            dirty := fun o hne => by
              by_cases ho : o = 0
              · subst ho; decide
              · exfalso; apply hne
                unfold afterTxN0
                rw [on_data]
                simp [ho] }
      · exact
          { verEq := fun _ h => nomatch h
            ovMatch := fun h => nomatch h
            hdr := fun _ => ⟨fun _ => rfl, rfl⟩
            unread := fun h => nomatch h
            noted :=
              { all := fun y yes hm => by rw [hSeen1] at hm; simp at hm
                least := by decide +kernel
                most := by decide +kernel
                read := fun v hm => by rw [hSeen1] at hm; simp at hm
                remains := by decide
                last := by simp [metaTxN1] }
            reads := fun _ o v hm => by
              rw [hSeen1] at hm
              simp only [List.mem_cons, reduceCtorEq, Ask.place.injEq, Place.data.injEq,
                List.not_mem_nil, or_false, false_or] at hm
              obtain ⟨_, rfl, _⟩ := hm
              decide
            dirty := fun o hne => by
              by_cases ho : o = 0
              · subst ho; decide
              · exfalso; apply hne
                unfold afterTxN0
                rw [on_data]
                simp [ho] }
    · intro g hg
      have hg3 : g = 0 ∨ g = 1 ∨ g = 2 := by
        have : g < 3 := of_decide_eq_true hg
        omega
      rcases hg3 with rfl | rfl | rfl <;> decide
    · intro g hg
      cases g with
      | zero => cases hg
      | succ n =>
        cases n with
        | zero => cases hg
        | succ m =>
          cases m with
          | zero =>
            refine ⟨by decide, by decide +kernel, rfl, rfl, fun _ => rfl,
              fun o hcw => ?_, fun o hf => ?_, by decide +kernel⟩
            · have ho : o = 128 := (of_decide_eq_true hcw).2 |> Place.data.inj
              subst ho; decide
            · exact absurd UInt64.zero_and hf
          | succ _ => cases hg
  let B₁ := commitAccount initBank afterTxN0 c1 (txN1Look.run initBank fun _ => 0).moved metaTxN1
  have hSchedN : WaveSchedule 3 [txN0, txN1] initBank B₁ [⟨12, none⟩, ⟨18, none⟩] :=
    .cons (.conflictRerun hRun0) (.cons (.specCommit ⟨1, by decide⟩ hValid1) (.nil B₁))
  let c2 : Change :=
    ⟨fun g p => decide (g = 2 ∧ p = .data 128), fun _ => mkWitnessAcct 0 0 142⟩
  have hEarly2 : (txN1_0Look.run streamGuessSnap fun _ => 0).val = some (c2, ⟨9, none⟩) := rfl
  have hSeen2 : (txN1_0Look.run streamGuessSnap fun _ => 0).seen =
      [.place 3 (.data 0) 100, .place 2 (.data 128) 42] := rfl
  have hB1_eq_2 : B₁ 2 = streamGuessSnap 2 := by
    refine acct_ext fun pl => ?_
    cases pl with
    | lam | len => rfl
    | owner _ => rfl
    | data o =>
      apply congrArg UInt8.toNat
      by_cases h0 : o = 0
      · subst h0
        show (commitAccount initBank afterTxN0 c1 (txN1Look.run initBank fun _ => 0).moved metaTxN1 2).data 0 = 55
        decide +kernel
      · by_cases h128 : o = 128
        · subst h128
          show (commitAccount initBank afterTxN0 c1 (txN1Look.run initBank fun _ => 0).moved metaTxN1 2).data 128 = 42
          decide +kernel
        · change (if (chunkBit 128 6 &&& chunkBit o.toUInt64 6) != 0
                  then (c1.on (txN1Look.run initBank fun _ => 0).moved initBank 2).data o
                  else (afterTxN0 2).data o) = (streamGuessSnap 2).data o
          split
          · rw [on_data]; simp [c1, initBank, streamGuessSnap, mkWitnessAcct, h0, h128]
          · unfold afterTxN0; rw [on_data]
            simp [initBank, streamGuessSnap, mkWitnessAcct, h0, h128]
  have hB1_eq_3 : B₁ 3 = streamGuessSnap 3 := by
    refine acct_ext fun pl => ?_
    cases pl with
    | lam | len => rfl
    | owner _ => rfl
    | data o =>
      apply congrArg UInt8.toNat
      by_cases h0 : o = 0
      · subst h0; rfl
      · change (c1.on (txN1Look.run initBank fun _ => 0).moved afterTxN0 3).data o = (streamGuessSnap 3).data o
        rw [on_data]
        unfold afterTxN0; rw [on_data]
        simp [c1, initBank, streamGuessSnap, mkWitnessAcct, h0]
  have hValid2 : WaveCommitValid txN1_0 txN1_0Look streamGuessSnap B₁ c2 ⟨9, none⟩ metaTxN1_0 := by
    refine ⟨txN1_0_runs, hEarly2, ?_, ?_, fun _ hg => by cases hg⟩
    · intro g hg
      have hg23 : g = 2 ∨ g = 3 := of_decide_eq_true hg
      rcases hg23 with rfl | rfl
      · have hEq := hB1_eq_2
        exact
          { verEq := fun hne _ => absurd rfl hne
            ovMatch := fun _ _ => hEq
            hdr := fun _ => ⟨fun j => by rw [hEq], by rw [hEq]⟩
            unread := fun h => nomatch h
            noted :=
              { all := fun y yes hm => by rw [hSeen2] at hm; simp at hm
                least := by decide +kernel
                most := by decide +kernel
                read := fun v hm => by rw [hSeen2] at hm; simp at hm
                remains := by decide
                last := by simp [metaTxN1_0] }
            reads := fun _ o v hm => by
              rw [hSeen2] at hm
              simp only [List.mem_cons, Ask.place.injEq, Place.data.injEq,
                List.not_mem_nil, or_false] at hm
              rcases hm with ⟨h23, _, _⟩ | ⟨_, rfl, _⟩
              · cases h23
              · decide
            dirty := fun o hne => by rw [hEq] at hne; exact absurd rfl hne }
      · have hEq := hB1_eq_3
        exact
          { verEq := fun hne _ => absurd rfl hne
            ovMatch := fun _ _ => hEq
            hdr := fun _ => ⟨fun j => by rw [hEq], by rw [hEq]⟩
            unread := fun h => nomatch h
            noted :=
              { all := fun y yes hm => by rw [hSeen2] at hm; simp at hm
                least := by decide +kernel
                most := by decide +kernel
                read := fun v hm => by rw [hSeen2] at hm; simp at hm
                remains := by decide
                last := by simp [metaTxN1_0] }
            reads := fun _ o v hm => by
              rw [hSeen2] at hm
              simp only [List.mem_cons, reduceCtorEq, Ask.place.injEq, Place.data.injEq,
                List.not_mem_nil, or_false] at hm
              rcases hm with ⟨_, rfl, _⟩ | ⟨h32, _, _⟩
              · decide
              · cases h32
            dirty := fun o hne => by rw [hEq] at hne; exact absurd rfl hne }
    · intro g hg
      have hg23 : g = 2 ∨ g = 3 := of_decide_eq_true hg
      rcases hg23 with rfl | rfl <;> decide
  let B₂ := commitAccount streamGuessSnap B₁ c2 (txN1_0Look.run streamGuessSnap fun _ => 0).moved metaTxN1_0
  have hSchedN1 : WaveSchedule 3 [txN1_0] B₁ B₂ [⟨9, none⟩] :=
    .cons (.specCommit ⟨2, by decide⟩ hValid2) (.nil B₂)
  refine ⟨B₁, B₂, hSchedN, hSchedN1,
    waveState_stream_replay_sound (hSchedN.append hSchedN1),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end MultiTileWitness

#trjitt_verify_axioms tileNativeImage_sound
#trjitt_verify_axioms tileMeterElideNative_sound
#trjitt_verify_axioms tileKindStitch_sound
#trjitt_verify_axioms tileFleet_commutes_with_compose
#trjitt_verify_axioms fleetSelectiveFlush_sound
#trjitt_verify_axioms tieredCommit_turn_sound
#trjitt_verify_axioms splToken_room_shift_sound
#trjitt_verify_axioms replayWorld_eq_serial
#trjitt_verify_axioms serial_append
#trjitt_verify_axioms waveState_stream_replay_sound
#trjitt_verify_axioms waveState_twoBlock_stream_guess_sound
#trjitt_verify_axioms MultiTileWitness.twoBlock_waveState_witness_sound

end Trjitt.Decompile.SkewWaveState
