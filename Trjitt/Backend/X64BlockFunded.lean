import Trjitt.Backend.X64BlockCompiled

/-!
# The parts of a compiled block's run

`slots_run` takes the host over the slots of a block of a guest that can pay, and `tail_run` from behind the last slot to the label of
the block's end. `X64BlockHead` takes it over what the meter has at the block's head. They speak of any
plan with the facts of a planned one; `X64BlockEntry` supplies those.
-/

namespace Trjitt.Backend.X64BlockRun
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64SlowSite Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64RunSlots Trjitt.Backend.X64OpSimFused

/-! ## The end of a block -/

/-- **Behind a block's last slot**, in front of the next block: its emission is right there, or a jump leads to its label. -/
theorem tail_front {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {a : X64Arch} {L : X64Site} {top F : Nat}
    {fast : Bool} {ir : PackedIrProg} {p : MachPlan} (h : DriverFits ir p) (hsw : StartsWf ir (drvInp p)) {i : Nat} {d : Int}
    (hi : i < (drvInp p).headers.size) {e : EmitState}
    (hfall : blockEndsUnconditional ir ((drvInp p).block i) = false)
    (w0 : Walk (fixedIds ir (drvInp p)) (blockS0 ir p i) e)
    (htail : (hot ir (drvInp p) (i + 1)).1 = blockTail ir p i e) {st : PackedIrState} {ms : X64Arch.MachineState}
    (C : HostAt ver cfg a.profile.feat env L top fast F (compileX64 ir p).code
      (x64RemapOff (compileX64CodeBuf ir p).1 (compileX64CodeBuf ir p).2 e.cb.bytes.size) d
      st ms.1) :
    ∃ mt k, StepN a.machine k ms mt ∧ (HostAt ver cfg a.profile.feat env L top fast F (compileX64 ir p).code
      (finalAt ir p (jumpId ir ((drvInp p).block i).endPc.toNat)) d st mt.1 ∨
      (mt = ms ∧ (i + 1 < (drvInp p).headers.size ∧ ((drvInp p).block (i + 1)).startPc.toNat = ((drvInp p).block i).endPc.toNat ∧
        proIdAt ir (drvInp p) (i + 1) = none) ∧
        HostAt ver cfg a.profile.feat env L top fast F (compileX64 ir p).code (x64RemapOff (compileX64CodeBuf ir p).1
          (compileX64CodeBuf ir p).2 (est ir (drvInp p) (i + 1)).cb.bytes.size) d st mt.1)) := by
  have P := placed_block h hsw hi
  have wt : Walk (fixedIds ir (drvInp p)) e (hot ir (drvInp p) (i + 1)).1 := by
    rw [htail]; unfold blockTail; infer_instance
  unfold blockTail at htail
  rw [hfall, Bool.or_false] at htail
  split at htail
  · rename_i hnx
    have hnx := beq_iff_eq.mp hnx
    have hnx' := hnx
    unfold nextPcAt at hnx'
    split at hnx'
    · rename_i hcond
      have hk : i + 1 < (drvInp p).headers.size := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1
      have hnp : proIdAt ir (drvInp p) (i + 1) = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hcond).2
      have hk' : i + 1 < p.blocks.size := by rw [← ofPlan_headers_size]; exact hk
      have hstart : ((drvInp p).block (i + 1)).startPc.toNat = ((drvInp p).block i).endPc.toNat := by
        have h1 := Option.some.inj hnx'
        rw [ofPlan_header p (i + 1) hk'] at h1
        rw [ofPlan_block p (i + 1) hk']; exact h1
      have hcb : (est ir (drvInp p) (i + 1)).cb = e.cb := by
        unfold est blockIn
        split
        · rw [allocTarget_cb, htail]
        · rw [htail]
      exact ⟨ms, 0, .zero _, .inr ⟨rfl, ⟨hk, hstart, hnp⟩, by rw [hcb]; exact C⟩⟩
    · cases hnx'
  · have hT := P.target w0 wt ((drvInp p).block i).endPc.toNat
    have hext := P.ext
    rw [htail, withCb_cb] at hext
    obtain ⟨mu, s1, C2⟩ := C.jump (P.good_at w0 wt).wf (wf_compiled h) h.bytes h.image hext hT
    refine ⟨mu, 1, s1, .inl ?_⟩
    rw [w0.targets, P.targets, jumpId_eq h rfl] at C2
    exact C2

/-- **Behind the last slot.** The host goes on to the label bound to the block's end: the
    next block's code is right there, or a jump leads to it. `hfall` is what `run_block` says of a run that
    came through: its last slot is no unconditional transfer. -/
theorem tail_run {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {a : X64Arch} {L : X64Site} {top F : Nat}
    {fast : Bool} {ir : PackedIrProg} {p : MachPlan} (h : DriverFits ir p) (hsw : StartsWf ir (drvInp p)) {i : Nat} {d : Int}
    (hi : i < (drvInp p).headers.size) {e : EmitState}
    (hnext : nextPcAt ir (drvInp p) i = some ((drvInp p).block i).endPc.toNat → clearAt ir (drvInp p) (i + 1) = 0)
    (hfall : blockEndsUnconditional ir ((drvInp p).block i) = false)
    (w0 : Walk (fixedIds ir (drvInp p)) (blockS0 ir p i) e)
    (htail : (hot ir (drvInp p) (i + 1)).1 = blockTail ir p i e) {st : PackedIrState} {ms : X64Arch.MachineState}
    (C : HostAt ver cfg a.profile.feat env L top fast F (compileX64 ir p).code
      (x64RemapOff (compileX64CodeBuf ir p).1 (compileX64CodeBuf ir p).2 e.cb.bytes.size) d
      st ms.1) :
    ∃ mt k, StepN a.machine k ms mt ∧ HostAt ver cfg a.profile.feat env L top fast F (compileX64 ir p).code
      (finalAt ir p (jumpId ir ((drvInp p).block i).endPc.toNat)) d st mt.1 := by
  obtain ⟨mt, k, s1, C1 | ⟨-, ⟨hk, hstart, hnp⟩, C1⟩⟩ := tail_front h hsw hi hfall w0 htail C
  · exact ⟨mt, k, s1, C1⟩
  · refine ⟨mt, k, s1, ?_⟩
    have hlt := hsw.lt (i + 1) hk
    rw [hstart] at hlt
    have hnx : nextPcAt ir (drvInp p) i = some ((drvInp p).block i).endPc.toNat := by
      unfold nextPcAt
      have hcond : (decide (i + 1 < (drvInp p).headers.size) && (proIdAt ir (drvInp p) (i + 1)).isNone) = true := by
        rw [hnp]; simp [hk]
      rw [ite_eq_left hcond, ← hstart]
      have hk' : i + 1 < p.blocks.size := by rw [← ofPlan_headers_size]; exact hk
      rw [ofPlan_header p (i + 1) hk', ofPlan_block p (i + 1) hk']; rfl
    have ej : jumpId ir ((drvInp p).block i).endPc.toNat = ((drvInp p).block i).endPc.toNat := by
      unfold jumpId; exact ite_eq_left hlt
    have L1 := compiled_block h hsw hk
    rw [hstart, labelSt_eq ir (drvInp p) (hnext hnx) hnp] at L1
    rw [ej]; unfold finalAt; rw [L1.offset]; exact C1

/-! ## From the first slot to a label -/

/-- The trap stubs of a block are still listed when the stubs are written. -/
theorem hot_tasks_exit (ir : PackedIrProg) (p : MachPlan) {i : Nat} (hi : i < (drvInp p).headers.size) :
    TasksLe (hot ir (drvInp p) (i + 1)).1 (sExit ir (drvInp p)) := by
  have h1 := (hotW ir (drvInp p) (i + 1) ((drvInp p).headers.size - (i + 1))).tasks
  rw [Nat.add_sub_cancel' hi] at h1
  exact (h1.trans (deoptW ir (drvInp p)).tasks).trans (exitW ir (drvInp p)).tasks

/-- The slots of a block and what follows them, for a guest that can pay, over any plan with the block's facts. -/
theorem slots_run {ver : Version} {env : HostEnv} {a : X64Arch} {sys : SyscallHandler}
    {H : HostCallContract ver a.profile env sys} {L : X64Site} {top F : Nat} {fast : Bool} {ir : PackedIrProg}
    {p : MachPlan} (h : DriverFits ir p) (hsw : StartsWf ir (drvInp p)) {i : Nat}
    (hi : i < (drvInp p).headers.size)
    (hnext : nextPcAt ir (drvInp p) i = some ((drvInp p).block i).endPc.toNat → clearAt ir (drvInp p) (i + 1) = 0)
    (X : BlockCtx ver ir L (drvTargets ir (drvInp p)) (meterAt ir p i).paid)
    (hc : (meterAt ir p i).paid.natAbs + ((drvInp p).block i).blockMaxCu.toNat < 2 ^ 30)
    (I : ImageOk a H ir.cfg (compileX64CodeBuf ir p).1 (compileX64CodeBuf ir p).2
      (mkFixedTargets ir.numSlots).pcTable (drvTargets ir (drvInp p)) (fixedIds ir (drvInp p)) (dynEnd ir p))
    {s e : EmitState} {len : Nat} (hl0 : 0 < len)
    (hslots : Slots ir (hotPlan (drvInp p)) (meterAt ir p i).paid false false
      (InBlock fast F (drvXmm ir (drvInp p)) ((drvInp p).block i).endPc.toNat) s ((drvInp p).block i).startPc.toNat 0 e
      ((drvInp p).block i).endPc.toNat ((drvInp p).block i).blockMaxCu.toNat len)
    (w0 : Walk (fixedIds ir (drvInp p)) (blockS0 ir p i) s)
    (htail : (hot ir (drvInp p) (i + 1)).1 = blockTail ir p i e)
    {st : PackedIrState} {ms : X64Arch.MachineState} {g : HostSide} {β : Int}
    (C : Cursor ver ir.cfg a.profile.feat env L top fast F (compileX64 ir p).code
      (x64RemapOff (compileX64CodeBuf ir p).1 (compileX64CodeBuf ir p).2 s.cb.bytes.size)
      ((meterAt ir p i).paid + β) ((drvInp p).block i).blockMaxCu.toNat ((drvInp p).block i).startPc.toNat st ms.1) :
    ∃ (n : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), GPath ir sys n st st' ∧
      StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
      ((∃ pc' c, ((∃ q, BranchTo q pc' (ir.getSlot q)) ∨ pc' = ((drvInp p).block i).endPc.toNat) ∧
          Cursor ver ir.cfg a.profile.feat env L top fast F (compileX64 ir p).code
            (finalAt ir p (jumpId ir pc')) ((meterAt ir p i).paid - n + β) c pc' st' mt.1) ∨
        RunHalt a H ir.cfg L top (sExit ir (drvInp p)) (compileX64CodeBuf ir p).1
          (compileX64CodeBuf ir p).2 (mkFixedTargets ir.numSlots).pcTable ir β st' mt g ∨
        RunLost a H ir.cfg L top (sExit ir (drvInp p)) (compileX64CodeBuf ir p).1
          (compileX64CodeBuf ir p).2 (mkFixedTargets ir.numSlots).pcTable ir β st' mt g) := by
  have P := placed_block h hsw hi
  have wt : Walk (fixedIds ir (drvInp p)) e (hot ir (drvInp p) (i + 1)).1 := by
    rw [htail]; unfold blockTail; infer_instance
  obtain ⟨n, st', mt, k, p1, p2, p3⟩ := run_block (g := g) X I P hslots hc (Nat.le_refl _) w0 wt β 0 st ms (by
    rw [show (meterAt ir p i).paid - ((0 : Nat) : Int) + β = (meterAt ir p i).paid + β by omega, Nat.sub_zero, Nat.zero_add]; exact C)
  rcases p3 with ⟨hn, C1, hfall⟩ | ⟨q, tgt, hn, hbr, C1⟩ | hh | hl
  · have hfl := falls_not_unconditional (ir := ir) (blk := (drvInp p).block i)
      (hfall _ _ (fun h0 => by omega) (Nat.lt_succ_self _))
    obtain ⟨mu, k', s1, C2⟩ := tail_run h hsw hi hnext hfl (w0.trans (hslots.walk _)) htail C1.host
    rw [Nat.sub_zero] at hn
    subst hn
    exact ⟨_, st', mu, _, p1, p2.trans (X64Arch.stepN_oracle_of_machine a H g s1),
      .inl ⟨_, _, .inr rfl, C1.pc, C1.cold, C1.fund, C2.rel, C2.at_, C2.inv⟩⟩
  · refine ⟨n, st', mt, _, p1, p2, .inl ⟨tgt, 0 + (((drvInp p).block i).blockMaxCu.toNat - 0) - n, .inl ⟨q, hbr⟩, ?_⟩⟩
    rw [jumpId_eq h rfl, Int.natCast_zero, Int.zero_add] at C1
    exact C1
  · exact ⟨n, st', mt, _, p1, p2, .inr (.inl (hh.mono (hot_tasks_exit ir p hi)))⟩
  · exact ⟨n, st', mt, _, p1, p2, .inr (.inr (hl.mono (hot_tasks_exit ir p hi)))⟩

#trjitt_verify_axioms tail_front
#trjitt_verify_axioms tail_run
#trjitt_verify_axioms slots_run
#trjitt_verify_axioms hot_tasks_exit

end Trjitt.Backend.X64BlockRun
