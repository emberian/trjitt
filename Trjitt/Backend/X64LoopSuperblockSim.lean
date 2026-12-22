import Trjitt.Backend.X64LoopSuperblockStep

/-!
# An unrolled loop, from its door

`loop_run`: the host enters the loop at the block's door. If the guest can pay for four rounds the host runs up to four copies and is
back at the door, or behind the loop as soon as a latch does not jump. If the guest cannot, the host runs the copy that pays for
itself until the latch does not jump or the guest cannot pay for one more round; then it is at the block's cold descriptor. The four
ways out are `LoopOut`.
-/

namespace Trjitt.Backend.X64BlockRun

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.X64ReturnSites
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64SlowSite Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64RunSlots Trjitt.Backend.X64OpSimFused
open Trjitt.Backend.LoopSuperblock (threshold threshold_exact)

/-- **A block that is emitted as an unrolled loop**: plain slots and a latch that jumps to the block's start. -/
structure SpinBlock (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (i : Nat) (t : LoopSuperblock.Tail) (ooc : UInt32) : Prop where
  inside : ((drvInp plan).block i).endPc.toNat ≤ ir.numSlots
  small  : ((drvInp plan).block i).blockMaxCu ≤ 0x1fffffff
  cost   : 0 < ((drvInp plan).block i).blockMaxCu.toNat
  chain  : LoopSuperblock.Chain ir .plain false ((drvInp plan).block i).endPc.toNat t ((drvInp plan).block i).startPc.toNat
    ((drvInp plan).block i).blockMaxCu.toNat
  back   : t.target = ((drvInp plan).block i).startPc.toNat
  slots  : ∀ q, Reach.Strides ir ((drvInp plan).block i).startPc.toNat q → q < ((drvInp plan).block i).endPc.toNat →
    LoopSlot fast ir.cfg.stackFrameSize #[] q (ir.getSlot q)
  tail   : (hot ir (drvInp plan) (i + 1)).1 =
    blockTail ir plan i (loopEnd ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t ooc (doorSt ir (drvInp plan) i))

section Sim
variable {ver : Version} {env : HostEnv} {a : X64Arch} {sys : SyscallHandler} {H : HostCallContract ver a.profile env sys}
  {L : X64Site} {top F : Nat} {fast : Bool} {ir : PackedIrProg} {plan : MachPlan} {i j : Nat} {t : LoopSuperblock.Tail}

/-- The host stands at `off` with `n` units held, and the guest in front of slot `pc`. -/
structure Rest0 (ver : Version) (ir : PackedIrProg) (plan : MachPlan) (a : X64Arch) (env : HostEnv) (L : X64Site) (top : Nat) (fast : Bool)
    (off n pc : Nat) (st : PackedIrState) (s : State) : Prop where
  pc   : st.vm.pc = pc
  cold : st.coldMidBlock = false
  host : HostAt ver ir.cfg a.profile.feat env L top fast ir.cfg.stackFrameSize (compileX64 ir plan).code off n st s

/-- **The ways out of the loop**: at the door again, behind the loop, at the cold descriptor `ooc` with the guest unable to pay, or
    at the trap stub of a slot. -/
def LoopOut (H : HostCallContract ver a.profile env sys) (L : X64Site) (top : Nat) (fast : Bool) (ir : PackedIrProg) (plan : MachPlan)
    (i : Nat) (t : LoopSuperblock.Tail) (ooc : UInt32) (st : PackedIrState) (m : X64Arch.MachineState × HostSide) : Prop :=
  ∃ (n k : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState), LPath ir sys n st st' ∧ StepN (a.oracleMachine H) k m (mt, m.2) ∧
    ((0 < n ∧ Rest0 ver ir plan a env L top fast (doorAt ir plan i) 0 ((drvInp plan).block i).startPc.toNat st' mt.1) ∨
     (0 < n ∧ Rest0 ver ir plan a env L top fast
        (offAt ir plan (loopEnd ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t ooc (doorSt ir (drvInp plan) i))) 0
        ((drvInp plan).block i).endPc.toNat st' mt.1) ∨
     (1 ≤ k ∧ st'.vm.cu.toInt < ((drvInp plan).block i).blockMaxCu.toNat ∧ Rest0 ver ir plan a env L top fast (finalAt ir plan ooc.toNat)
        ((drvInp plan).block i).blockMaxCu.toNat ((drvInp plan).block i).startPc.toNat st' mt.1) ∨
     LoopOp (ir.getSlot st'.vm.pc) ∧ st'.coldMidBlock = false ∧ RunHalt a H ir.cfg L top (hot ir (drvInp plan) (i + 1)).1 (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
        (mkFixedTargets ir.numSlots).pcTable ir st' mt m.2)

theorem LoopOut.before {ooc : UInt32} {st st1 : PackedIrState} {g : HostSide} {ms m1 : X64Arch.MachineState} {n k : Nat} (p : LPath ir sys n st st1)
    (r : StepN (a.oracleMachine H) k (ms, g) (m1, g)) (h : LoopOut H L top fast ir plan i t ooc st1 (m1, g)) :
    LoopOut H L top fast ir plan i t ooc st (ms, g) := by
  obtain ⟨n', k', st', mt, p', r', h⟩ := h
  refine ⟨_, _, st', mt, p.trans p', r.trans r', ?_⟩
  rcases h with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ | h
  · exact .inl ⟨by omega, h⟩
  · exact .inr (.inl ⟨by omega, h⟩)
  · exact .inr (.inr (.inl ⟨by omega, h⟩))
  · exact .inr (.inr (.inr h))

/-- A host step that touches flags and the meter alone. -/
theorem runInv_quiet {cfg : AgaveConfig} {st : PackedIrState} {s s' : State} (hq : X64Frame a.profile.feat defaultZoneMap hotMask 0 s s')
    (h : RunInv ver cfg a.profile.feat env L top fast F st s) : RunInv ver cfg a.profile.feat env L top fast F st s' := by
  obtain ⟨⟨HL, hM⟩, hF⟩ := h
  exact ⟨⟨HL, memInv_quiet (st' := st) ⟨hq, rfl, rfl, rfl⟩ hM⟩, hF⟩

section Pieces
variable (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (hi : i < (drvInp plan).headers.size)
  {s : EmitState} (w0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
include h hs hi w0

/-- **The check of the meter.** -/
theorem gate_run {blk : MachBlock} {D x : EmitState} (hsm : blk.blockMaxCu ≤ 0x1fffffff) (e : armSt D = s)
    (w1 : Walk (fixedIds ir (drvInp plan)) (gateSt blk D) (hot ir (drvInp plan) (i + 1)).1) (S : LoopLabel ir plan (scalarId D) x)
    {pc : Nat} {st : PackedIrState} {ms : X64Arch.MachineState} (C : Rest0 ver ir plan a env L top fast (offAt ir plan s) 0 pc st ms.1) :
    ∃ mt, StepN a.machine 2 ms mt ∧ ((st.vm.cu.toInt < (threshold blk.blockMaxCu).toNat ∧
        Rest0 ver ir plan a env L top fast (offAt ir plan x) 0 pc st mt.1) ∨
      ((threshold blk.blockMaxCu).toNat ≤ st.vm.cu.toInt ∧ Rest0 ver ir plan a env L top fast (offAt ir plan (gateSt blk D)) 0 pc st mt.1)) := by
  subst e
  have P := placed_block h hs hi
  have ws : Walk (fixedIds ir (drvInp plan)) (armSt D) (gateSt blk D) := by unfold gateSt; infer_instance
  have G := (P.good_at w0 (ws.trans w1)).wf
  have ext := P.ext_at (w0.trans ws) w1
  have ec : (gateSt blk D).cb = emitJccRelaxFixup (emitAlu64ri32 (armSt D).cb .cmp x64Cu (Int32.ofUInt32 (threshold blk.blockMaxCu))) .l (scalarId D) := by
    unfold gateSt; rw [withCb_cb]
  rw [ec] at ext
  have hpure := pure_alu64ri32 (armSt D).cb .cmp x64Cu (Int32.ofUInt32 (threshold blk.blockMaxCu))
  have hw1 := G.of_appendBytes hpure.1 hpure.2
  obtain ⟨mt, r, hR, hA, hq⟩ := X64LoopGuardSim.sim_loopGuard a env.code.base (st := st) (tid := (mkFixedTargets ir.numSlots).pcTable)
    blk.blockMaxCu hsm G (wf_compiled h) ext h.bytes (jccSite .l hw1 (wf_compiled h) ext S.lt S.valid) S.inside h.image C.host.rel C.host.at_
  have hI := runInv_quiet hq C.host.inv
  refine ⟨mt, r, ?_⟩
  by_cases hu : st.vm.cu.toInt < (threshold blk.blockMaxCu).toNat
  · rw [ite_eq_left hu] at hA
    exact .inl ⟨hu, C.pc, C.cold, hR, by rw [← S.at_]; exact hA, hI⟩
  · rw [ite_eq_right hu] at hA
    exact .inr ⟨by omega, C.pc, C.cold, hR, by unfold offAt; rw [ec]; exact hA, hI⟩

/-- **The debit of a copy** the check has paid for. -/
theorem paid_run {blk : MachBlock} (hc : blk.blockMaxCu.toNat < 2 ^ 31)
    (w1 : Walk (fixedIds ir (drvInp plan)) (paidSt blk s) (hot ir (drvInp plan) (i + 1)).1)
    {pc : Nat} {st : PackedIrState} {ms : X64Arch.MachineState} (hf : (blk.blockMaxCu.toNat : Int) ≤ st.vm.cu.toInt)
    (C : Rest0 ver ir plan a env L top fast (offAt ir plan s) 0 pc st ms.1) :
    ∃ mt, StepN a.machine 1 ms mt ∧ Cursor ver ir.cfg a.profile.feat env L top fast ir.cfg.stackFrameSize (compileX64 ir plan).code
      (offAt ir plan (paidSt blk s)) blk.blockMaxCu.toNat pc st mt.1 := by
  have P := placed_block h hs hi
  have ws : Walk (fixedIds ir (drvInp plan)) s (paidSt blk s) := inferInstance
  have ext := P.ext_at (w0.trans ws) w1
  have ec : (paidSt blk s).cb = emitAlu64ri32 s.cb .sub x64Cu (Int32.ofUInt32 blk.blockMaxCu) := by unfold paidSt; rw [withCb_cb]
  rw [ec] at ext
  obtain ⟨mt, r, hR, hA, hq⟩ := X64LoopGuardSim.sim_copyDebit a env.code.base (st := st) (tid := (mkFixedTargets ir.numSlots).pcTable)
    blk.blockMaxCu hc (P.good_at w0 (ws.trans w1)).wf (wf_compiled h) ext C.host.rel C.host.at_
  exact ⟨mt, r, C.pc, C.cold, hf, hR, by unfold offAt; rw [ec]; exact hA, runInv_quiet hq C.host.inv⟩

/-- **The debit with its own check.** -/
theorem checked_run {blk : MachBlock} (hc : blk.blockMaxCu.toNat < 2 ^ 31) (hj : j < plan.coldOocDescs.size)
    (w1 : Walk (fixedIds ir (drvInp plan)) (debit s blk.blockMaxCu (oocId ir (drvInp plan) j)) (hot ir (drvInp plan) (i + 1)).1)
    {pc : Nat} {st : PackedIrState} {ms : X64Arch.MachineState} (C : Rest0 ver ir plan a env L top fast (offAt ir plan s) 0 pc st ms.1) :
    ∃ mt, StepN a.machine 2 ms mt ∧ ((st.vm.cu.toInt < blk.blockMaxCu.toNat ∧
        Rest0 ver ir plan a env L top fast (finalAt ir plan (oocId ir (drvInp plan) j).toNat) blk.blockMaxCu.toNat pc st mt.1) ∨
      Cursor ver ir.cfg a.profile.feat env L top fast ir.cfg.stackFrameSize (compileX64 ir plan).code
        (offAt ir plan (debit s blk.blockMaxCu (oocId ir (drvInp plan) j))) blk.blockMaxCu.toNat pc st mt.1) := by
  have P := placed_block h hs hi
  have LO := compiled_ooc h (i := j) hj
  have ws : Walk (fixedIds ir (drvInp plan)) s (debit s blk.blockMaxCu (oocId ir (drvInp plan) j)) := inferInstance
  have ext := P.ext_at (w0.trans ws) w1
  have ec : (debit s blk.blockMaxCu (oocId ir (drvInp plan) j)).cb =
      emitJccRelaxFixup (emitAlu64ri32 s.cb .sub x64Cu (Int32.ofUInt32 blk.blockMaxCu)) .l (oocId ir (drvInp plan) j) := by
    unfold debit; rw [withCb_cb]
  rw [ec] at ext
  obtain ⟨mt, r, hR, hA, hq, -⟩ := sim_header_emitted a env.code.base (st := st) (ptid := (mkFixedTargets ir.numSlots).pcTable)
    blk.blockMaxCu hc (P.good_at w0 (ws.trans w1)).wf (wf_compiled h) ext h.bytes LO.lt LO.valid LO.inside h.image C.host.rel C.host.at_
  have hI := runInv_quiet hq C.host.inv
  refine ⟨mt, r, ?_⟩
  by_cases hu : st.vm.cu.toInt < blk.blockMaxCu.toNat
  · rw [ite_eq_left hu] at hA
    exact .inl ⟨hu, C.pc, C.cold, hR, hA, hI⟩
  · rw [ite_eq_right hu] at hA
    exact .inr ⟨C.pc, C.cold, by omega, hR, by unfold offAt; rw [ec]; exact hA, hI⟩

/-- **The way out behind the last copy.** -/
theorem leave_run {id : UInt32} {x : EmitState} (S : LoopLabel ir plan id x)
    (w1 : Walk (fixedIds ir (drvInp plan)) (s.withCb fun b => emitJmpRelaxFixup b id) (hot ir (drvInp plan) (i + 1)).1)
    {pc : Nat} {st : PackedIrState} {ms : X64Arch.MachineState} (C : Rest0 ver ir plan a env L top fast (offAt ir plan s) 0 pc st ms.1) :
    ∃ mt, StepN a.machine 1 ms mt ∧ Rest0 ver ir plan a env L top fast (offAt ir plan x) 0 pc st mt.1 := by
  have P := placed_block h hs hi
  have ws : Walk (fixedIds ir (drvInp plan)) s (s.withCb fun b => emitJmpRelaxFixup b id) := inferInstance
  have ext := P.ext_at (w0.trans ws) w1
  have ej : ∀ b, emitLocalBranch b none id 0 = emitJmpRelaxFixup b id := fun b => by
    have : shortBackEdge 0 b.bytes.size = false := by
      cases e : shortBackEdge 0 b.bytes.size with
      | false => rfl
      | true => exact absurd rfl ((shortBackEdge_range _ _).mp e).1
    unfold emitLocalBranch; rw [this]; rfl
  rw [withCb_cb, ← ej] at ext
  obtain ⟨mt, r, C'⟩ := C.host.jump (ptid := (mkFixedTargets ir.numSlots).pcTable) (P.good_at w0 (ws.trans w1)).wf (wf_compiled h) h.bytes h.image ext
    ⟨S.lt, S.valid, fun start hs => absurd rfl ((shortBackEdge_range _ _).mp hs).1, S.inside⟩
  exact ⟨mt, r, C.pc, C.cold, by rw [← S.at_]; exact C'⟩

end Pieces

/-- **An unrolled loop**, from the block's door. -/
theorem loop_run (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (hi : i < (drvInp plan).headers.size) (hj : j < plan.coldOocDescs.size)
    (I : ImageOk a H ir.cfg (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) (dynEnd ir plan))
    (X : BlockCtx ver ir L (drvTargets ir (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat)
    (S : SpinBlock ir plan fast i t (oocId ir (drvInp plan) j)) {st : PackedIrState} {m : X64Arch.MachineState × HostSide}
    (C : Rest0 ver ir plan a env L top fast (doorAt ir plan i) 0 ((drvInp plan).block i).startPc.toNat st m.1.1) :
    LoopOut H L top fast ir plan i t (oocId ir (drvInp plan) j) st m := by
  obtain ⟨ms, g⟩ := m
  have P := placed_block h hs hi
  have LP := loop_place h hs hi S.tail
  obtain ⟨thr, -⟩ := threshold_exact _ S.small
  have hc := X.bmax
  have hpos := S.cost
  have hT := S.back
  have ht := S.tail
  unfold doorAt at C
  -- names
  have e4 : loopEnd ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t (oocId ir (drvInp plan) j) (doorSt ir (drvInp plan) i) =
    (lastSt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t (oocId ir (drvInp plan) j) (doorSt ir (drvInp plan) i)).markTargetHere
      (finishId (doorSt ir (drvInp plan) i)) := rfl
  have eEnd : offAt ir plan (loopEnd ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t (oocId ir (drvInp plan) j) (doorSt ir (drvInp plan) i)) =
      offAt ir plan (lastSt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t (oocId ir (drvInp plan) j) (doorSt ir (drvInp plan) i)) := by
    rw [e4]; unfold offAt; rw [markTargetHere_cb]
  obtain ⟨LB, LS, LF, wA, wE, wT, eA⟩ := LP
  -- walks
  have wLast : Walk (fixedIds ir (drvInp plan)) (scalarSt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t (doorSt ir (drvInp plan) i))
      (hot ir (drvInp plan) (i + 1)).1 := by
    refine Walk.trans ?_ wT; unfold lastSt; infer_instance
  have wLv := wE.trans wLast
  have wG : Walk (fixedIds ir (drvInp plan)) (armSt (doorSt ir (drvInp plan) i)) (gateSt ((drvInp plan).block i) (doorSt ir (drvInp plan) i)) := by
    unfold gateSt; infer_instance
  -- one round
  have round : ∀ {s : EmitState} {id : UInt32} {inv : Bool} {x : EmitState}, Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s →
      Walk (fixedIds ir (drvInp plan)) (emitIteration ir (hotPlan (drvInp plan)) s ((drvInp plan).block i) t (some (id, inv))) (hot ir (drvInp plan) (i + 1)).1 →
      LoopLabel ir plan id x → ∀ {st : PackedIrState} {ms : X64Arch.MachineState},
      Cursor ver ir.cfg a.profile.feat env L top fast ir.cfg.stackFrameSize (compileX64 ir plan).code (offAt ir plan s)
        ((drvInp plan).block i).blockMaxCu.toNat ((drvInp plan).block i).startPc.toNat st ms.1 →
      ∃ (n k : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState), LPath ir sys n st st' ∧ StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
        ((n = ((drvInp plan).block i).blockMaxCu.toNat ∧ ∃ tkn : Bool, Rest0 ver ir plan a env L top fast
            (if (tkn != inv) then offAt ir plan x
             else offAt ir plan (emitIteration ir (hotPlan (drvInp plan)) s ((drvInp plan).block i) t (some (id, inv)))) 0
            (if tkn then ((drvInp plan).block i).startPc.toNat else ((drvInp plan).block i).endPc.toNat) st' mt.1) ∨
          LoopOp (ir.getSlot st'.vm.pc) ∧ st'.coldMidBlock = false ∧ RunHalt a H ir.cfg L top (hot ir (drvInp plan) (i + 1)).1 (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
            (mkFixedTargets ir.numSlots).pcTable ir st' mt g) := by
    intro s id inv x w0 w1 lab st ms C
    obtain ⟨n, st', mt, k, p, r, q⟩ := iter_run (g := g) X I P S.inside S.chain S.slots w0 w1 lab.lt lab.valid lab.inside C
    refine ⟨n, k, st', mt, p, r, q.imp_left fun ⟨e, tkn, C'⟩ => ⟨e, tkn, C'.pc.trans (by rw [hT]), C'.cold, ?_⟩⟩
    have := C'.host
    rw [show x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (compileX64CodeBuf ir plan).2[id.toNat]!.toNat = offAt ir plan x from lab.at_] at this
    exact this
  -- the copy that pays for itself
  have scalar : ∀ (N : Nat) (st : PackedIrState) (ms : X64Arch.MachineState), st.vm.cu.toInt ≤ N →
      Rest0 ver ir plan a env L top fast (offAt ir plan (leaveSt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t (doorSt ir (drvInp plan) i))) 0
        ((drvInp plan).block i).startPc.toNat st ms.1 → LoopOut H L top fast ir plan i t (oocId ir (drvInp plan) j) st (ms, g) := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro st ms hN C
      have w0 := (wA.trans (walk_leave (ir := ir) (p := hotPlan (drvInp plan)) (blk := (drvInp plan).block i) (t := t))).trans wE
      have w1 : Walk (fixedIds ir (drvInp plan)) (debit (scalarSt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t (doorSt ir (drvInp plan) i))
          ((drvInp plan).block i).blockMaxCu (oocId ir (drvInp plan) j)) (hot ir (drvInp plan) (i + 1)).1 := by
        refine Walk.trans ?_ wT; unfold lastSt; infer_instance
      have eS : offAt ir plan (scalarSt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t (doorSt ir (drvInp plan) i)) =
          offAt ir plan (leaveSt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t (doorSt ir (drvInp plan) i)) := by
        unfold offAt scalarSt; rw [markTargetHere_cb]
      obtain ⟨m1, r1, C1⟩ := checked_run h hs hi w0 hc hj w1 (by rw [eS]; exact C)
      have r1 := X64Arch.stepN_oracle_of_machine a H g r1
      rcases C1 with ⟨hu, C1⟩ | C1
      · exact ⟨0, 2, st, m1, .refl _, r1, .inr (.inr (.inl ⟨by omega, hu, C1⟩))⟩
      · have hf := C1.fund
        obtain ⟨n, k, st', mt, p, r, q⟩ := round (w0.trans inferInstance) wT LS C1
        rcases q with ⟨e, tkn, C2⟩ | hh
        · have hd := p.debit
          cases tkn with
          | true => exact LoopOut.before p (r1.trans r) (ih (N - ((drvInp plan).block i).blockMaxCu.toNat) (by omega) st' mt (by omega) C2)
          | false => exact ⟨n, _, st', mt, p, r1.trans r, .inr (.inl ⟨by omega, by rw [eEnd]; exact C2⟩)⟩
        · exact ⟨n, _, st', mt, p, r1.trans r, .inr (.inr (.inr hh))⟩
  -- one paid copy
  have copy : ∀ {s : EmitState} {id : UInt32} {inv : Bool} {x : EmitState}, Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s →
      Walk (fixedIds ir (drvInp plan)) (copySt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t id inv s) (hot ir (drvInp plan) (i + 1)).1 →
      LoopLabel ir plan id x → ∀ {st : PackedIrState} {ms : X64Arch.MachineState}, (((drvInp plan).block i).blockMaxCu.toNat : Int) ≤ st.vm.cu.toInt →
      Rest0 ver ir plan a env L top fast (offAt ir plan s) 0 ((drvInp plan).block i).startPc.toNat st ms.1 →
      ∃ (n k : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState), LPath ir sys n st st' ∧ StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
        ((n = ((drvInp plan).block i).blockMaxCu.toNat ∧ ∃ tkn : Bool, Rest0 ver ir plan a env L top fast
            (if (tkn != inv) then offAt ir plan x
             else offAt ir plan (copySt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t id inv s)) 0
            (if tkn then ((drvInp plan).block i).startPc.toNat else ((drvInp plan).block i).endPc.toNat) st' mt.1) ∨
          LoopOp (ir.getSlot st'.vm.pc) ∧ st'.coldMidBlock = false ∧ RunHalt a H ir.cfg L top (hot ir (drvInp plan) (i + 1)).1 (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
            (mkFixedTargets ir.numSlots).pcTable ir st' mt g) := by
    intro s id inv x w0 w1 lab st ms hf C
    obtain ⟨m1, r1, C1⟩ := paid_run h hs hi w0 (blk := (drvInp plan).block i) hc (Walk.trans (by unfold copySt; infer_instance) w1) hf C
    obtain ⟨n, k, st', mt, p, r, q⟩ := round (w0.trans inferInstance) w1 lab C1
    exact ⟨n, _, st', mt, p, (X64Arch.stepN_oracle_of_machine a H g r1).trans r, q⟩
  -- the check
  obtain ⟨m0, r0, C0⟩ := gate_run h hs hi wA (blk := (drvInp plan).block i) S.small rfl
    (Walk.trans (by unfold leaveSt copy4 copy3 copy2 copy1; infer_instance) wLv) LS (by unfold offAt; rw [eA]; exact C)
  have r0 := X64Arch.stepN_oracle_of_machine a H g r0
  rcases C0 with ⟨-, C0⟩ | ⟨hf, C0⟩
  · exact LoopOut.before (.refl _) r0 (scalar st.vm.cu.toInt.toNat st m0 (by omega) C0)
  rw [thr, show LoopSuperblock.copies.length = 4 from rfl] at hf
  -- the four copies
  have w1 := wA.trans wG
  have w2 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) (copy1 ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t (doorSt ir (drvInp plan) i)) :=
    w1.trans (by unfold copy1; infer_instance)
  have w3 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) (copy2 ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t (doorSt ir (drvInp plan) i)) :=
    w2.trans (by unfold copy2; infer_instance)
  have w4 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) (copy3 ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t (doorSt ir (drvInp plan) i)) :=
    w3.trans (by unfold copy3; infer_instance)
  have w5 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) (copy4 ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t (doorSt ir (drvInp plan) i)) :=
    w4.trans (by unfold copy4; infer_instance)
  have v5 : Walk (fixedIds ir (drvInp plan)) (copy4 ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t (doorSt ir (drvInp plan) i)) (hot ir (drvInp plan) (i + 1)).1 :=
    Walk.trans (by unfold leaveSt; infer_instance) wLv
  have v4 : Walk (fixedIds ir (drvInp plan)) (copy3 ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t (doorSt ir (drvInp plan) i)) (hot ir (drvInp plan) (i + 1)).1 :=
    Walk.trans (by unfold copy4; infer_instance) v5
  have v3 : Walk (fixedIds ir (drvInp plan)) (copy2 ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t (doorSt ir (drvInp plan) i)) (hot ir (drvInp plan) (i + 1)).1 :=
    Walk.trans (by unfold copy3; infer_instance) v4
  have v2 : Walk (fixedIds ir (drvInp plan)) (copy1 ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t (doorSt ir (drvInp plan) i)) (hot ir (drvInp plan) (i + 1)).1 :=
    Walk.trans (by unfold copy2; infer_instance) v3
  refine LoopOut.before (.refl _) r0 ?_
  obtain ⟨n1, k1, s1, m1, p1, r1, q1⟩ := copy w1 v2 LF (by omega) C0
  have d1 := p1.debit
  rcases q1 with ⟨e1, tkn, C1⟩ | hh
  rotate_left
  · exact ⟨n1, _, s1, m1, p1, r1, .inr (.inr (.inr hh))⟩
  cases tkn with
  | false => exact ⟨n1, _, s1, m1, p1, r1, .inr (.inl ⟨by omega, by rw [eEnd]; exact C1⟩)⟩
  | true =>
  refine LoopOut.before p1 r1 ?_
  obtain ⟨n2, k2, s2, m2, p2, r2, q2⟩ := copy w2 v3 LF (by omega) C1
  have d2 := p2.debit
  rcases q2 with ⟨e2, tkn, C2⟩ | hh
  rotate_left
  · exact ⟨n2, _, s2, m2, p2, r2, .inr (.inr (.inr hh))⟩
  cases tkn with
  | false => exact ⟨n2, _, s2, m2, p2, r2, .inr (.inl ⟨by omega, by rw [eEnd]; exact C2⟩)⟩
  | true =>
  refine LoopOut.before p2 r2 ?_
  obtain ⟨n3, k3, s3, m3, p3, r3, q3⟩ := copy w3 v4 LF (by omega) C2
  have d3 := p3.debit
  rcases q3 with ⟨e3, tkn, C3⟩ | hh
  rotate_left
  · exact ⟨n3, _, s3, m3, p3, r3, .inr (.inr (.inr hh))⟩
  cases tkn with
  | false => exact ⟨n3, _, s3, m3, p3, r3, .inr (.inl ⟨by omega, by rw [eEnd]; exact C3⟩)⟩
  | true =>
  refine LoopOut.before p3 r3 ?_
  obtain ⟨n4, k4, s4, m4, p4, r4, q4⟩ := copy w4 v5 LB (by omega) C3
  rcases q4 with ⟨e4, tkn, C4⟩ | hh
  rotate_left
  · exact ⟨n4, _, s4, m4, p4, r4, .inr (.inr (.inr hh))⟩
  cases tkn with
  | true => exact ⟨n4, _, s4, m4, p4, r4, .inl ⟨by omega, C4⟩⟩
  | false =>
    obtain ⟨m5, r5, C5⟩ := leave_run h hs hi w5 LF wLv C4
    exact ⟨n4, _, s4, m5, p4, r4.trans (X64Arch.stepN_oracle_of_machine a H g r5), .inr (.inl ⟨by omega, by rw [eEnd]; exact C5⟩)⟩

end Sim

#trjitt_verify_axioms loop_run

end Trjitt.Backend.X64BlockRun
