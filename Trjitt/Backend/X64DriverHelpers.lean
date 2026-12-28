import Trjitt.Backend.X64DriverTotal

/-!
# The shared helpers of a compiled program

Each fixed helper id is bound in the final target table to the cursor its code was emitted at,
that code is in the pass-one buffer, and the label relaxes to an offset inside the image
(`LabelAt`): the overrun stub, the epilogue, the fault dispatcher, both entries of the pure
out-of-compute stub, the window-table refresh, the translation helpers and the syscall
trampoline.
-/

namespace Trjitt.Backend.X64DriverTotal
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

section Compiled

variable {ir : PackedIrProg} {plan : MachPlan}

/-! ### Shared helpers -/

/-- A phase that binds helper `k` at `s` and emits `f` behind it. -/
theorem label_phase (h : DriverFits ir plan) {ks : List Nat} {s t : EmitState} {k : Nat}
    (hk : k < 21) (hks : k ∉ ks) (hst : Stage ir (drvInp plan) s)
    (T : Tail ir (drvInp plan) ks t) (hg : Grew s.cb t.cb)
    (hbind : s.targets.skip = 0 → (ir.numSlots + k).toUInt32.toNat < s.targetOffs.size →
      t.targetOffs.size = s.targetOffs.size ∧
      t.targetOffs[(ir.numSlots + k).toUInt32.toNat]! = s.cb.bytes.size.toUInt32)
    (hin : x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
        s.cb.bytes.size < (compileX64 ir plan).code.size) :
    LabelAt ir plan (ir.numSlots + k) s.cb t.cb := by
  have hn := fixed_toNat ir (drvInp plan) (fixedIds_lt h) hk
  have hsz : ir.numSlots + k < s.targetOffs.size := by
    have := hst.base; unfold fixedIds at this; omega
  rw [hn] at hbind
  obtain ⟨b1, b2⟩ := hbind hst.skip hsz
  refine label_mk h hst.tab.wf hg T.reach.tab.cb ?_ ?_ (Or.inl (Nat.le_add_right _ _))
    fun e => by rw [e]; exact hin
  · have := T.reach.tab.size; omega
  · rw [tail_keep T (by omega) (not_at_ne hks), b2]

/-- `label_phase` for a plain label-and-code phase. -/
theorem label_code (h : DriverFits ir plan) {ks : List Nat} {s t : EmitState} {k : Nat}
    {tid : UInt32} {f : CodeBuf → CodeBuf} (ht : t = (s.markTargetHere tid).withCb f)
    (htid : tid = (ir.numSlots + k).toUInt32) (hk : k < 21) (hks : k ∉ ks)
    (hst : Stage ir (drvInp plan) s) (T : Tail ir (drvInp plan) ks t) (hg : Grew s.cb t.cb)
    (hin : x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
        s.cb.bytes.size < (compileX64 ir plan).code.size) :
    LabelAt ir plan (ir.numSlots + k) s.cb (f s.cb) := by
  have L := label_phase h hk hks hst T hg (fun hs hlt => by
    subst ht htid
    rw [withCb_tasks, mark_size, mark_get hs hlt]
    exact ⟨rfl, rfl⟩) hin
  have hcb : t.cb = f s.cb := by rw [ht, withCb_cb, markTargetHere_cb]
  rwa [hcb] at L

/-- Keep the code up to its terminator. The trailing NOPs belong to no
    target and need no execution rule. -/
theorem LabelAt.unpad {tid origin alignment ahead gap : Nat} {b body : CodeBuf}
    (L : LabelAt ir plan tid b (alignCodeBuf body origin alignment ahead gap))
    (g : Grew b body) (h : DriverFits ir plan) : LabelAt ir plan tid b body := by
  have pad : Grew body (alignCodeBuf body origin alignment ahead gap) := inferInstance
  have hs := Nat.lt_of_le_of_lt L.ext.bytes.1 (wf_compiled h).sizeLt
  have hw := (g.ext (Nat.lt_of_le_of_lt pad.le hs) L.wf).2
  exact ⟨L.wf, (pad.ext hs hw).1.trans L.ext, L.lt, L.offset, L.valid, L.inside⟩

#trjitt_verify_axioms LabelAt.unpad

/-- Do the placement calculation before expanding the translation helpers. -/
theorem label_aligned (h : DriverFits ir plan) {ks : List Nat} {s t : EmitState} {k : Nat}
    {tid : UInt32} (f : CodeBuf → CodeBuf) (o n a : Nat)
    (ht : t = (s.markTargetHere tid).withCb fun b => alignCodeBuf (f b) o n a 0)
    (htid : tid = (ir.numSlots + k).toUInt32) (hk : k < 21) (hks : k ∉ ks)
    (hst : Stage ir (drvInp plan) s) (T : Tail ir (drvInp plan) ks t) (hg : Grew s.cb t.cb)
    (grow : Grew s.cb (f s.cb))
    (hin : x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
        s.cb.bytes.size < (compileX64 ir plan).code.size) :
    LabelAt ir plan (ir.numSlots + k) s.cb (f s.cb) := by
  have L := label_code h (k := k) (s := s) (t := t) (tid := tid)
    (f := fun b => alignCodeBuf (f b) o n a 0) ht htid hk hks hst T hg hin
  exact LabelAt.unpad (body := f s.cb) (origin := o) (alignment := n) (ahead := a)
    (gap := 0) L grow h

#trjitt_verify_axioms label_aligned

/-- Everything up to the window-table refresh relaxes to an offset inside the image. -/
theorem inside_before (h : DriverFits ir plan) {b : CodeBuf} (hw : CodeBufFixupsWf b)
    (hg : Grew b (sFaultShared ir (drvInp plan)).cb) :
    x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 b.bytes.size <
      (compileX64 ir plan).code.size := by
  have T := t_faultShared ir (drvInp plan) (fixedIds_lt h) (skip_fault ir _) h.small
  exact Nat.lt_of_le_of_lt (remap_mono (wf_compiled h) _ hg.le
    (valid_of_cursor hw (ext_compiled h hw (hg.trans T.reach.tab.cb)))) (inside_refresh h)

theorem push64_fixups (b : CodeBuf) (r : X64Reg) : (emitPush64 b r).fixups = b.fixups := by
  rcases b with ⟨_, _, _⟩; rfl

theorem push64_lt (b : CodeBuf) (r : X64Reg) : b.bytes.size < (emitPush64 b r).bytes.size := by
  rcases b with ⟨bs, _, _⟩
  change bs.size < (ByteArray.push (if (false || false || decide (r.val ≥ 8)) = true
    then bs.push _ else bs) _).size
  rw [ByteArray.size_push]
  split
  · rw [ByteArray.size_push]; omega
  · omega

set_option maxRecDepth 8192 in
theorem grew_extFast_push (wr : Bool) (b : CodeBuf) (off : Int32) :
    Grew (emitPush64 b r11) (emitX64ExtFast wr b off) := by
  unfold emitX64ExtFast
  cases wr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

section Helpers

attribute [local irreducible] sFault sOverrun sTested sOocPure sEpilogue sFaultShared sRefresh sLoad
  sStore sSyscall sExtLoad sExtStore sRunEntry sMidEntry sCore sFaultTable sPool sEnd

variable (h : DriverFits ir plan)
include h

local notation "hf" => fixedIds_lt h
local notation "hk" => skip_fault ir (drvInp plan)

theorem st_overrun : Stage ir (drvInp plan) (sOverrun ir (drvInp plan)) :=
  (stage_fault h).next ir _ (r_overrun ir _ hf hk)
    (small_of_reach (t_overrun ir _ hf hk h.small).reach h.small).2

theorem st_tested : Stage ir (drvInp plan) (sTested ir (drvInp plan)) :=
  (st_overrun h).next ir _ (r_tested ir _ hf hk)
    (small_of_reach (t_tested ir _ hf hk h.small).reach h.small).2

theorem st_oocPure : Stage ir (drvInp plan) (sOocPure ir (drvInp plan)) :=
  (st_tested h).next ir _ (r_oocPure ir _ hf hk)
    (small_of_reach (t_oocPure ir _ hf hk h.small).reach h.small).2

theorem st_epilogue : Stage ir (drvInp plan) (sEpilogue ir (drvInp plan)) :=
  (st_oocPure h).next ir _ (r_epilogue ir _ hf hk)
    (small_of_reach (t_epilogue ir _ hf hk h.small).reach h.small).2

theorem st_faultShared : Stage ir (drvInp plan) (sFaultShared ir (drvInp plan)) :=
  (st_epilogue h).next ir _ (r_faultShared ir _ hf hk)
    (small_of_reach (t_faultShared ir _ hf hk h.small).reach h.small).2

theorem st_refresh : Stage ir (drvInp plan) (sRefresh ir (drvInp plan)) :=
  (st_faultShared h).next ir _ (r_refresh ir _ hf hk)
    (small_of_reach (t_refresh ir _ hf hk h.small).reach h.small).2

theorem st_load : Stage ir (drvInp plan) (sLoad ir (drvInp plan)) :=
  (st_refresh h).next ir _ (r_load ir _ hf hk)
    (small_of_reach (t_load ir _ hf hk h.small).reach h.small).2

theorem st_store : Stage ir (drvInp plan) (sStore ir (drvInp plan)) :=
  (st_load h).next ir _ (r_store ir _ hf hk)
    (small_of_reach (t_store ir _ hf hk h.small).reach h.small).2

theorem st_syscall : Stage ir (drvInp plan) (sSyscall ir (drvInp plan)) :=
  (st_store h).next ir _ (r_syscall ir _ hf hk)
    (small_of_reach (t_syscall ir _ hf hk h.small).reach h.small).2

theorem st_extLoad : Stage ir (drvInp plan) (sExtLoad ir (drvInp plan)) :=
  (st_syscall h).next ir _ (r_extLoad ir _ hf hk)
    (small_of_reach (t_extLoad ir _ hf hk h.small).reach h.small).2

theorem st_extStore : Stage ir (drvInp plan) (sExtStore ir (drvInp plan)) :=
  (st_extLoad h).next ir _ (r_extStore ir _ hf hk)
    (small_of_reach (t_extStore ir _ hf hk h.small).reach h.small).2

theorem st_runEntry : Stage ir (drvInp plan) (sRunEntry ir (drvInp plan)) :=
  (st_extStore h).next ir _ (r_runEntry ir _ hf hk)
    (small_of_reach (t_runEntry ir _ hf hk h.small).reach h.small).2

theorem st_midEntry : Stage ir (drvInp plan) (sMidEntry ir (drvInp plan)) :=
  (st_runEntry h).next ir _ (r_midEntry ir _ hf hk)
    (small_of_reach (t_midEntry ir _ hf hk h.small).reach h.small).2

/-- The overrun stub (`numSlots + 9`): where a jump past the last slot goes. -/
theorem compiled_overrun : LabelAt ir plan (ir.numSlots + 9) (sFault ir (drvInp plan)).cb
    (emitOverrun (sFault ir (drvInp plan)).cb ir.numSlots (drvTargets ir (drvInp plan))) := by
  let shift := runtimeShift (sFault ir (drvInp plan)) (drvTargets ir (drvInp plan)) plan.hasCallReg
  refine LabelAt.unpad (origin := shift.1) (alignment := 32) (ahead := epilogueLead)
    (gap := min 85 shift.2) ?_ (by infer_instance) h
  exact label_code h (k := 9) (tid := (drvTargets ir (drvInp plan)).overrunStub)
    (f := fun b => alignCodeBuf (emitOverrun b ir.numSlots (drvTargets ir (drvInp plan)))
      shift.1 32 epilogueLead (min 85 shift.2))
    (by unfold sOverrun overrunPhase; rfl) rfl (by decide) (by decide) (stage_fault h)
    (t_overrun ir _ hf hk h.small) (r_overrun ir _ hf hk).tab.cb
    (inside_before h (stage_fault h).tab.wf ((((r_overrun ir _ hf hk).tab.cb.trans
      (r_tested ir _ hf hk).tab.cb).trans (r_oocPure ir _ hf hk).tab.cb).trans
      ((r_epilogue ir _ hf hk).tab.cb.trans (r_faultShared ir _ hf hk).tab.cb)))

/-- The meter test in front of the epilogue (`numSlots + 20`), falling through into `oocPureShared` and `epilogueCommon`. -/
theorem compiled_epilogueTested : LabelAt ir plan (ir.numSlots + 20) (sOverrun ir (drvInp plan)).cb
    (emitEpilogueTest (sOverrun ir (drvInp plan)).cb (drvTargets ir (drvInp plan)).epilogueCommon) :=
  label_code h (k := 20) (tid := (drvTargets ir (drvInp plan)).epilogueTested)
    (f := fun b => emitEpilogueTest b (drvTargets ir (drvInp plan)).epilogueCommon)
    (by unfold sTested testedPhase; rfl) rfl (by decide) (by decide) (st_overrun h)
    (t_tested ir _ hf hk h.small) (r_tested ir _ hf hk).tab.cb
    (inside_before h (st_overrun h).tab.wf (((r_tested ir _ hf hk).tab.cb.trans
      (r_oocPure ir _ hf hk).tab.cb).trans ((r_epilogue ir _ hf hk).tab.cb.trans
      (r_faultShared ir _ hf hk).tab.cb)))

/-- The out-of-compute exit (`numSlots + 5`), falling straight into `epilogueCommon`. -/
theorem compiled_oocPureShared : LabelAt ir plan (ir.numSlots + 5) (sTested ir (drvInp plan)).cb
    (emitOocExit (sTested ir (drvInp plan)).cb) :=
  label_code h (k := 5) (tid := (drvTargets ir (drvInp plan)).oocPureShared)
    (f := emitOocExit)
    (by unfold sOocPure oocPurePhase; rfl) rfl (by decide) (by decide) (st_tested h)
    (t_oocPure ir _ hf hk h.small) (r_oocPure ir _ hf hk).tab.cb
    (inside_before h (st_tested h).tab.wf ((r_oocPure ir _ hf hk).tab.cb.trans
      ((r_epilogue ir _ hf hk).tab.cb.trans (r_faultShared ir _ hf hk).tab.cb)))

/-- The shared epilogue (`numSlots + 0`). -/
theorem compiled_epilogue : LabelAt ir plan (ir.numSlots + 0) (sOocPure ir (drvInp plan)).cb
    (emitX64EpilogueCommon (sOocPure ir (drvInp plan)).cb) :=
  label_code h (k := 0) (tid := (drvTargets ir (drvInp plan)).epilogueCommon)
    (by unfold sEpilogue epiloguePhase; rfl) rfl (by decide) (by decide) (st_oocPure h)
    (t_epilogue ir _ hf hk h.small) (r_epilogue ir _ hf hk).tab.cb
    (inside_before h (st_oocPure h).tab.wf ((r_epilogue ir _ hf hk).tab.cb.trans
      (r_faultShared ir _ hf hk).tab.cb))

/-- The shared fault dispatcher (`numSlots + 3`). -/
theorem compiled_faultShared : LabelAt ir plan (ir.numSlots + 3) (sEpilogue ir (drvInp plan)).cb
    (emitX64FaultShared (sEpilogue ir (drvInp plan)).cb (drvTargets ir (drvInp plan))
      (drvTargets ir (drvInp plan)).epilogueTested) :=
  label_code h (k := 3) (tid := (drvTargets ir (drvInp plan)).faultShared)
    (f := fun b => emitX64FaultShared b (drvTargets ir (drvInp plan))
      (drvTargets ir (drvInp plan)).epilogueTested)
    (by unfold sFaultShared faultSharedPhase; rfl) rfl (by decide) (by decide) (st_epilogue h)
    (t_faultShared ir _ hf hk h.small) (r_faultShared ir _ hf hk).tab.cb
    (inside_before h (st_epilogue h).tab.wf (r_faultShared ir _ hf hk).tab.cb)

/-- The window-table refresh (`numSlots + 18`). -/
theorem compiled_refresh : LabelAt ir plan (ir.numSlots + 18) (sFaultShared ir (drvInp plan)).cb
    (emitRet (emitX64InitRegionTables ir.version plan.cfg (sFaultShared ir (drvInp plan)).cb rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) := by
  refine LabelAt.unpad (origin := runtimeOrigin (sFaultShared ir (drvInp plan))) (alignment := 16)
    (ahead := 0) (gap := 0) ?_ (by infer_instance) h
  exact label_code h (k := 18) (tid := (drvTargets ir (drvInp plan)).refreshWinTables)
    (f := fun b => alignCodeBuf (emitRet (emitX64InitRegionTables ir.version plan.cfg b rdi frameOffRoWinTbl
      frameOffWrWinTbl rsi)) (runtimeOrigin (sFaultShared ir (drvInp plan))) 16 0 0)
    (by unfold sRefresh refreshPhase; rfl) rfl (by decide) (by decide) (st_faultShared h)
    (t_refresh ir _ hf hk h.small) (r_refresh ir _ hf hk).tab.cb (inside_refresh h)

/-- The load translation helper (`numSlots + 1`). -/
theorem compiled_translateLoad : LabelAt ir plan (ir.numSlots + 1) (sRefresh ir (drvInp plan)).cb
    (emitX64TranslateHelper ir.version plan.cfg false
      (emitX64ExtFast false (sRefresh ir (drvInp plan)).cb (frameOffCtx + 16))
      (some (drvTargets ir (drvInp plan)).refreshWinTables)) := by
  let src := sRefresh ir (drvInp plan)
  let t := drvTargets ir (drvInp plan)
  let f := fun b => emitX64TranslateHelper ir.version plan.cfg false
    (emitX64ExtFast false b (frameOffCtx + 16)) (some t.refreshWinTables)
  have T := t_load ir (drvInp plan) hf hk h.small
  have e : sLoad ir (drvInp plan) = (src.markTargetHere t.translateLoad).withCb fun b =>
      alignCodeBuf (f b) (runtimeOrigin src) 16 0 0 := by
    unfold sLoad loadPhase; rfl
  have push : Grew (emitPush64 src.cb r11) (f src.cb) :=
    @grew_emitX64TranslateHelper _ ir.version plan.cfg false _ (some t.refreshWinTables)
      (grew_extFast_push false src.cb (frameOffCtx + 16))
  have grow : Grew src.cb (f src.cb) := Grew.trans (by infer_instance) push
  have pad : Grew (f src.cb) (alignCodeBuf (f src.cb) (runtimeOrigin src) 16 0 0) :=
    @grew_alignCodeBuf _ _ _ _ _ _ (Grew.refl _)
  have rest := T.reach.tab.cb
  rw [e, withCb_cb, markTargetHere_cb] at rest
  have inside := inside_first h (st_refresh h).tab.wf (push64_fixups _ r11)
    (push64_lt _ r11) (push.trans (pad.trans rest))
  exact label_aligned h (s := src) (t := sLoad ir (drvInp plan)) (tid := t.translateLoad)
    (k := 1) f (runtimeOrigin src) 16 0 e rfl (by decide) (by decide)
    (st_refresh h) T (r_load ir _ hf hk).tab.cb grow inside

/-- The store translation helper (`numSlots + 2`). -/
theorem compiled_translateStore : LabelAt ir plan (ir.numSlots + 2) (sLoad ir (drvInp plan)).cb
    (emitX64TranslateHelper ir.version plan.cfg true
      (emitX64ExtFast true (sLoad ir (drvInp plan)).cb (frameOffCtx + 16))
      (some (drvTargets ir (drvInp plan)).refreshWinTables)) := by
  let src := sLoad ir (drvInp plan)
  let t := drvTargets ir (drvInp plan)
  let f := fun b => emitX64TranslateHelper ir.version plan.cfg true
    (emitX64ExtFast true b (frameOffCtx + 16)) (some t.refreshWinTables)
  have T := t_store ir (drvInp plan) hf hk h.small
  have e : sStore ir (drvInp plan) = (src.markTargetHere t.translateStore).withCb fun b =>
      alignCodeBuf (f b) (runtimeOrigin src) (if plan.hasSyscalls then 32 else 1) 9 0 := by
    unfold sStore storePhase; rfl
  have push : Grew (emitPush64 src.cb r11) (f src.cb) :=
    @grew_emitX64TranslateHelper _ ir.version plan.cfg true _ (some t.refreshWinTables)
      (grew_extFast_push true src.cb (frameOffCtx + 16))
  have grow : Grew src.cb (f src.cb) := Grew.trans (by infer_instance) push
  have pad : Grew (f src.cb) (alignCodeBuf (f src.cb) (runtimeOrigin src) (if plan.hasSyscalls then 32 else 1) 9 0) :=
    @grew_alignCodeBuf _ _ _ _ _ _ (Grew.refl _)
  have rest := T.reach.tab.cb
  rw [e, withCb_cb, markTargetHere_cb] at rest
  have inside := inside_first h (st_load h).tab.wf (push64_fixups _ r11)
    (push64_lt _ r11) (push.trans (pad.trans rest))
  exact label_aligned h (s := src) (t := sStore ir (drvInp plan)) (tid := t.translateStore)
    (k := 2) f (runtimeOrigin src) (if plan.hasSyscalls then 32 else 1) 9 e rfl (by decide) (by decide)
    (st_load h) T (r_store ir _ hf hk).tab.cb grow inside

/-- The syscall trampoline and what stands in front of it (`numSlots + 8`), with `emitSyscallOoc`
    emitted immediately before the label, when the program has syscalls. -/
theorem compiled_syscallTramp (hsys : plan.hasSyscalls = true) :
    LabelAt ir plan (ir.numSlots + 8)
      (emitSyscallOoc (sStore ir (drvInp plan)).cb (drvTargets ir (drvInp plan)))
      (emitX64SyscallTramp
        (emitSyscallFront plan.cfg
          (emitSyscallOoc (sStore ir (drvInp plan)).cb (drvTargets ir (drvInp plan)))
          (drvTargets ir (drvInp plan)))
        (drvTargets ir (drvInp plan))) := by
  have T := t_syscall ir (drvInp plan) hf hk h.small
  have hsys' : (drvInp plan).info.hasSyscalls = true := hsys
  have hS0 : Stage ir (drvInp plan)
      ((sStore ir (drvInp plan)).withCb fun b => emitSyscallOoc b (drvTargets ir (drvInp plan))) := by
    have r0 : Reach (fun _ => False) (sStore ir (drvInp plan))
        ((sStore ir (drvInp plan)).withCb fun b => emitSyscallOoc b (drvTargets ir (drvInp plan))) :=
      (Reach.refl _ _).code _ (fun _ => inferInstance)
    have g1 : Grew ((sStore ir (drvInp plan)).withCb fun b => emitSyscallOoc b (drvTargets ir (drvInp plan))).cb
        (sSyscall ir (drvInp plan)).cb := by
      unfold sSyscall syscallPhase
      rw [ite_eq_left hsys']
      infer_instance
    exact (st_store h).next ir _ r0 (Nat.lt_of_le_of_lt (g1.trans T.reach.tab.cb).le h.small.2)
  have e : sSyscall ir (drvInp plan) =
      (((sStore ir (drvInp plan)).withCb fun b => emitSyscallOoc b (drvTargets ir (drvInp plan))).markTargetHere
        (drvTargets ir (drvInp plan)).syscallTramp).withCb fun b =>
          emitX64SyscallTramp (emitSyscallFront plan.cfg b (drvTargets ir (drvInp plan)))
            (drvTargets ir (drvInp plan)) := by
    unfold sSyscall syscallPhase; exact ite_eq_left hsys'
  have hg : Grew ((sStore ir (drvInp plan)).withCb fun b => emitSyscallOoc b (drvTargets ir (drvInp plan))).cb
      (sSyscall ir (drvInp plan)).cb := by
    rw [e]; infer_instance
  refine label_code h (k := 8)
    (s := (sStore ir (drvInp plan)).withCb fun b => emitSyscallOoc b (drvTargets ir (drvInp plan)))
    (f := fun b => emitX64SyscallTramp (emitSyscallFront plan.cfg b (drvTargets ir (drvInp plan)))
      (drvTargets ir (drvInp plan)))
    e rfl (by decide) (by decide) hS0 T hg ?_
  have T' := T.reach.tab.cb
  rw [e, withCb_cb, markTargetHere_cb] at T'
  have hw0 := hS0.tab.wf
  generalize ((sStore ir (drvInp plan)).withCb fun b => emitSyscallOoc b (drvTargets ir (drvInp plan))).cb = b0 at hw0 T' ⊢
  refine inside_first h hw0 (b₁ := emitTest64rr b0 x64Cu x64Cu)
    (by rcases b0 with ⟨_, _, _⟩; rfl) ?_ (Grew.trans ?_ T')
  · rcases b0 with ⟨bs, _, _⟩
    change bs.size < (((bs.push _).push _).push _).size
    simp only [ByteArray.size_push]; omega
  · unfold emitSyscallFront
    split
    · infer_instance
    · haveI : Grew (emitTest64rr b0 x64Cu x64Cu)
          (X64MemRoutine.emitX64MemFront (emitJccRel8 (emitTest64rr b0 x64Cu x64Cu) .s (-14))
            (drvTargets ir (drvInp plan)).winExtLoad (drvTargets ir (drvInp plan)).winExtStore
            (drvTargets ir (drvInp plan)).translateLoad) :=
        Grew.trans inferInstance (grew_pieces3 _ _ _ _ _)
      infer_instance

end Helpers

#trjitt_verify_axioms compiled_overrun
#trjitt_verify_axioms compiled_epilogueTested
#trjitt_verify_axioms compiled_oocPureShared
#trjitt_verify_axioms compiled_epilogue
#trjitt_verify_axioms compiled_faultShared
#trjitt_verify_axioms compiled_refresh
#trjitt_verify_axioms compiled_translateLoad
#trjitt_verify_axioms compiled_translateStore
#trjitt_verify_axioms compiled_syscallTramp

end Compiled

end Trjitt.Backend.X64DriverTotal
