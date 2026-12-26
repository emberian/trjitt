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
    (hk : k < 20) (hks : k ∉ ks) (hst : Stage ir (drvInp plan) s)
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
    (htid : tid = (ir.numSlots + k).toUInt32) (hk : k < 20) (hks : k ∉ ks)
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

/-- Everything up to the window-table refresh relaxes to an offset inside the image. -/
theorem inside_before (h : DriverFits ir plan) {b : CodeBuf} (hw : CodeBufFixupsWf b)
    (hg : Grew b (sOocPure ir (drvInp plan)).cb) :
    x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 b.bytes.size <
      (compileX64 ir plan).code.size := by
  have T := t_oocPure ir (drvInp plan) (fixedIds_lt h) (skip_fault ir _) h.small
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

attribute [local irreducible] sFault sOverrun sEpilogue sFaultShared sOocPure sRefresh sLoad
  sStore sSyscall sExtLoad sExtStore sRunEntry sMidEntry sCore sFaultTable sPool sEnd

variable (h : DriverFits ir plan)
include h

local notation "hf" => fixedIds_lt h
local notation "hk" => skip_fault ir (drvInp plan)

theorem st_overrun : Stage ir (drvInp plan) (sOverrun ir (drvInp plan)) :=
  (stage_fault h).next ir _ (r_overrun ir _ hf hk)
    (small_of_reach (t_overrun ir _ hf hk h.small).reach h.small).2

theorem st_epilogue : Stage ir (drvInp plan) (sEpilogue ir (drvInp plan)) :=
  (st_overrun h).next ir _ (r_epilogue ir _ hf hk)
    (small_of_reach (t_epilogue ir _ hf hk h.small).reach h.small).2

theorem st_faultShared : Stage ir (drvInp plan) (sFaultShared ir (drvInp plan)) :=
  (st_epilogue h).next ir _ (r_faultShared ir _ hf hk)
    (small_of_reach (t_faultShared ir _ hf hk h.small).reach h.small).2

theorem st_oocPure : Stage ir (drvInp plan) (sOocPure ir (drvInp plan)) :=
  (st_faultShared h).next ir _ (r_oocPure ir _ hf hk)
    (small_of_reach (t_oocPure ir _ hf hk h.small).reach h.small).2

theorem st_refresh : Stage ir (drvInp plan) (sRefresh ir (drvInp plan)) :=
  (st_oocPure h).next ir _ (r_refresh ir _ hf hk)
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
    (sOverrun ir (drvInp plan)).cb := by
  have e : sOverrun ir (drvInp plan) = overrunPhase ir (drvInp plan) (sFault ir (drvInp plan)) := by
    unfold sOverrun; rfl
  refine label_phase h (k := 9) (by decide)
    (by decide) (stage_fault h) (t_overrun ir _ hf hk h.small) (r_overrun ir _ hf hk).tab.cb
    (fun hs hlt => ?_)
    (inside_before h (stage_fault h).tab.wf (((r_overrun ir _ hf hk).tab.cb.trans
      (r_epilogue ir _ hf hk).tab.cb).trans ((r_faultShared ir _ hf hk).tab.cb.trans
      (r_oocPure ir _ hf hk).tab.cb)))
  rw [e]
  unfold overrunPhase
  rw [withCb_tasks, mark_size]
  exact ⟨rfl, mark_get (tid := (ir.numSlots + 9).toUInt32) hs hlt⟩

/-- The shared epilogue (`numSlots + 0`). -/
theorem compiled_epilogue : LabelAt ir plan (ir.numSlots + 0) (sOverrun ir (drvInp plan)).cb
    (emitX64EpilogueCommon (sOverrun ir (drvInp plan)).cb) :=
  label_code h (k := 0) (tid := (drvTargets ir (drvInp plan)).epilogueCommon)
    (by unfold sEpilogue epiloguePhase; rfl) rfl (by decide) (by decide) (st_overrun h)
    (t_epilogue ir _ hf hk h.small) (r_epilogue ir _ hf hk).tab.cb
    (inside_before h (st_overrun h).tab.wf ((r_epilogue ir _ hf hk).tab.cb.trans
      ((r_faultShared ir _ hf hk).tab.cb.trans (r_oocPure ir _ hf hk).tab.cb)))

/-- The shared fault dispatcher (`numSlots + 3`). -/
theorem compiled_faultShared : LabelAt ir plan (ir.numSlots + 3) (sEpilogue ir (drvInp plan)).cb
    (emitX64FaultShared (sEpilogue ir (drvInp plan)).cb (drvTargets ir (drvInp plan))) :=
  label_code h (k := 3) (tid := (drvTargets ir (drvInp plan)).faultShared)
    (f := fun b => emitX64FaultShared b (drvTargets ir (drvInp plan)))
    (by unfold sFaultShared faultSharedPhase; rfl) rfl (by decide) (by decide) (st_epilogue h)
    (t_faultShared ir _ hf hk h.small) (r_faultShared ir _ hf hk).tab.cb
    (inside_before h (st_epilogue h).tab.wf ((r_faultShared ir _ hf hk).tab.cb.trans
      (r_oocPure ir _ hf hk).tab.cb))

/-- The window-table refresh (`numSlots + 18`). -/
theorem compiled_refresh : LabelAt ir plan (ir.numSlots + 18) (sOocPure ir (drvInp plan)).cb
    (emitRet (emitX64InitRegionTables ir.version plan.cfg (sOocPure ir (drvInp plan)).cb rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) :=
  label_code h (k := 18) (tid := (drvTargets ir (drvInp plan)).refreshWinTables)
    (f := fun b => emitRet (emitX64InitRegionTables ir.version plan.cfg b rdi frameOffRoWinTbl
      frameOffWrWinTbl rsi))
    (by unfold sRefresh refreshPhase; rfl) rfl (by decide) (by decide) (st_oocPure h)
    (t_refresh ir _ hf hk h.small) (r_refresh ir _ hf hk).tab.cb (inside_refresh h)

/-- The load translation helper (`numSlots + 1`). -/
theorem compiled_translateLoad : LabelAt ir plan (ir.numSlots + 1) (sRefresh ir (drvInp plan)).cb
    (emitX64TranslateHelper ir.version plan.cfg false
      (emitX64ExtFast false (sRefresh ir (drvInp plan)).cb (frameOffCtx + 16))
      (some (drvTargets ir (drvInp plan)).refreshWinTables)) := by
  have T := t_load ir (drvInp plan) hf hk h.small
  have e : sLoad ir (drvInp plan) = ((sRefresh ir (drvInp plan)).markTargetHere
      (drvTargets ir (drvInp plan)).translateLoad).withCb fun b =>
        emitX64TranslateHelper ir.version plan.cfg false
          (emitX64ExtFast false b (frameOffCtx + 16))
          (some (drvTargets ir (drvInp plan)).refreshWinTables) := by
    unfold sLoad loadPhase; rfl
  refine label_code h (k := 1) e rfl (by decide) (by decide) (st_refresh h) T
    (r_load ir _ hf hk).tab.cb ?_
  refine inside_first h (st_refresh h).tab.wf (push64_fixups _ r11) (push64_lt _ r11) ?_
  refine Grew.trans ?_ T.reach.tab.cb
  rw [e, withCb_cb, markTargetHere_cb]
  haveI := grew_extFast_push false (sRefresh ir (drvInp plan)).cb (frameOffCtx + 16)
  infer_instance

/-- The store translation helper (`numSlots + 2`). -/
theorem compiled_translateStore : LabelAt ir plan (ir.numSlots + 2) (sLoad ir (drvInp plan)).cb
    (emitX64TranslateHelper ir.version plan.cfg true
      (emitX64ExtFast true (sLoad ir (drvInp plan)).cb (frameOffCtx + 16))
      (some (drvTargets ir (drvInp plan)).refreshWinTables)) := by
  have T := t_store ir (drvInp plan) hf hk h.small
  have e : sStore ir (drvInp plan) = ((sLoad ir (drvInp plan)).markTargetHere
      (drvTargets ir (drvInp plan)).translateStore).withCb fun b =>
        emitX64TranslateHelper ir.version plan.cfg true
          (emitX64ExtFast true b (frameOffCtx + 16))
          (some (drvTargets ir (drvInp plan)).refreshWinTables) := by
    unfold sStore storePhase; rfl
  refine label_code h (k := 2) e rfl (by decide) (by decide) (st_load h) T
    (r_store ir _ hf hk).tab.cb ?_
  refine inside_first h (st_load h).tab.wf (push64_fixups _ r11) (push64_lt _ r11) ?_
  refine Grew.trans ?_ T.reach.tab.cb
  rw [e, withCb_cb, markTargetHere_cb]
  haveI := grew_extFast_push true (sLoad ir (drvInp plan)).cb (frameOffCtx + 16)
  infer_instance

/-- The syscall trampoline and what stands in front of it (`numSlots + 8`), when the program has syscalls. -/
theorem compiled_syscallTramp (hsys : plan.hasSyscalls = true) :
    LabelAt ir plan (ir.numSlots + 8) (sStore ir (drvInp plan)).cb
      (emitX64SyscallTramp (emitSyscallFront plan.cfg (sStore ir (drvInp plan)).cb (drvTargets ir (drvInp plan)))
        (drvTargets ir (drvInp plan))) := by
  have T := t_syscall ir (drvInp plan) hf hk h.small
  have e : sSyscall ir (drvInp plan) = ((sStore ir (drvInp plan)).markTargetHere
      (drvTargets ir (drvInp plan)).syscallTramp).withCb fun b =>
        emitX64SyscallTramp (emitSyscallFront plan.cfg b (drvTargets ir (drvInp plan))) (drvTargets ir (drvInp plan)) := by
    unfold sSyscall syscallPhase; exact ite_eq_left hsys
  refine label_code h (k := 8) (f := fun b => emitX64SyscallTramp (emitSyscallFront plan.cfg b (drvTargets ir (drvInp plan)))
      (drvTargets ir (drvInp plan)))
    e rfl (by decide) (by decide) (st_store h) T (r_syscall ir _ hf hk).tab.cb ?_
  have T' := T.reach.tab.cb
  rw [e, withCb_cb, markTargetHere_cb] at T'
  by_cases hg : plan.cfg.enableStackFrameGaps = true
  · refine inside_first h (st_store h).tab.wf (push64_fixups _ rcx) (push64_lt _ rcx) (Grew.trans ?_ T')
    unfold emitSyscallFront
    rw [ite_eq_left hg]
    unfold emitX64SyscallTramp; dsimp only; infer_instance
  · refine inside_first h (st_store h).tab.wf (b₁ := emitX64List (sStore ir (drvInp plan)).cb (Trjitt.Emit.X64Encoder.mov64rm rdx rsp 16)) rfl ?_ (Grew.trans ?_ T')
    · rw [emitX64List_bytes, CodeBuf.pushBytes_size]
      have : 0 < ((Trjitt.Emit.X64Encoder.mov64rm rdx rsp 16).map byteToU8).length := by decide
      omega
    · unfold emitSyscallFront
      rw [ite_eq_right hg]
      have g : Grew (emitX64List (sStore ir (drvInp plan)).cb (Trjitt.Emit.X64Encoder.mov64rm rdx rsp 16))
          (X64MemRoutine.emitX64MemFront (sStore ir (drvInp plan)).cb
            (drvTargets ir (drvInp plan)).winExtLoad (drvTargets ir (drvInp plan)).winExtStore
            (drvTargets ir (drvInp plan)).translateLoad) :=
        front_first _ _ _ _
      infer_instance

/-- The unpacking code in front of a wide cold entry. -/
def unpackCode (b : CodeBuf) : CodeBuf :=
  emitAlu32ri32 (emitShift32imm (emitMov32rr b rcx rdx) .shr rcx 22) .and rdx 0x3fffff

omit h in
theorem unpack_cb (st : EmitState) (short wide : UInt32) :
    (unpackColdArgs st short wide).cb = unpackCode st.cb := by
  unfold unpackColdArgs
  dsimp only
  rw [markTargetHere_cb, withCb_cb, markTargetHere_cb]; rfl

omit h in
instance grew_unpackCode {b₀ : CodeBuf} (b : CodeBuf) [Grew b₀ b] : Grew b₀ (unpackCode b) := by
  unfold unpackCode; infer_instance

omit h in
/-- Both labels of an unpacking entry. -/
theorem unpack_bind {s : EmitState} {short wide : UInt32} (hs : s.targets.skip = 0)
    (hne : wide.toNat ≠ short.toNat) (h1 : short.toNat < s.targetOffs.size)
    (h2 : wide.toNat < s.targetOffs.size) :
    (unpackColdArgs s short wide).targetOffs.size = s.targetOffs.size ∧
    (unpackColdArgs s short wide).targetOffs[short.toNat]! = s.cb.bytes.size.toUInt32 ∧
    (unpackColdArgs s short wide).targetOffs[wide.toNat]! =
      (unpackCode s.cb).bytes.size.toUInt32 := by
  unfold unpackColdArgs
  dsimp only
  generalize hm : (s.markTargetHere short).withCb _ = m
  have m1 : m.targetOffs = (s.markTargetHere short).targetOffs := by rw [← hm, withCb_tasks]
  have m2 : m.targets.skip = 0 := by
    rw [← hm, withCb_tasks, markTargetHere_targets]; exact hs
  have m3 : m.cb = unpackCode s.cb := by rw [← hm, withCb_cb, markTargetHere_cb]; rfl
  have m4 : m.targetOffs.size = s.targetOffs.size := by rw [m1, mark_size]
  refine ⟨by rw [mark_size, m4], ?_, ?_⟩
  · rw [mark_offs _ _ m2, set!_get!_ne _ hne, m1, mark_get hs h1]
  · rw [mark_get m2 (by rw [m4]; exact h2), m3]

/-- The pure out-of-compute stub, entered with packed arguments (`numSlots + 5`). -/
theorem compiled_oocPureShared : LabelAt ir plan (ir.numSlots + 5)
    (sFaultShared ir (drvInp plan)).cb
    (emitX64OocPureShared (unpackCode (sFaultShared ir (drvInp plan)).cb)
      (drvTargets ir (drvInp plan))) := by
  have L := label_phase h (k := 5) (by decide) (by decide) (st_faultShared h)
    (t_oocPure ir _ hf hk h.small) (r_oocPure ir _ hf hk).tab.cb (fun hs hlt => by
      have hb := (st_faultShared h).base
      have hw := fixed_toNat ir (drvInp plan) hf (k := 6) (by decide)
      have hv := fixed_toNat ir (drvInp plan) hf (k := 5) (by decide)
      have B := unpack_bind (short := (ir.numSlots + 5).toUInt32)
        (wide := (ir.numSlots + 6).toUInt32) hs (by omega) hlt
        (by unfold fixedIds at hb; omega)
      have e : (sOocPure ir (drvInp plan)).targetOffs =
          (unpackColdArgs (sFaultShared ir (drvInp plan)) (ir.numSlots + 5).toUInt32
            (ir.numSlots + 6).toUInt32).targetOffs := by
        unfold sOocPure oocPurePhase; rw [withCb_tasks]; rfl
      rw [e]
      exact ⟨B.1, B.2.1⟩)
    (inside_before h (st_faultShared h).tab.wf (r_oocPure ir _ hf hk).tab.cb)
  unfold sOocPure oocPurePhase at L
  rwa [withCb_cb, unpack_cb] at L

/-- The pure out-of-compute stub with full-width arguments (`numSlots + 6`). -/
theorem compiled_oocPureWide : LabelAt ir plan (ir.numSlots + 6)
    (unpackCode (sFaultShared ir (drvInp plan)).cb)
    (emitX64OocPureShared (unpackCode (sFaultShared ir (drvInp plan)).cb)
      (drvTargets ir (drvInp plan))) := by
  have hb := (st_faultShared h).base
  have hn6 := fixed_toNat ir (drvInp plan) hf (k := 6) (by decide)
  have hn5 := fixed_toNat ir (drvInp plan) hf (k := 5) (by decide)
  have T := t_oocPure ir (drvInp plan) hf hk h.small
  have hcb : (sOocPure ir (drvInp plan)).cb = emitX64OocPureShared
      (unpackCode (sFaultShared ir (drvInp plan)).cb) (drvTargets ir (drvInp plan)) := by
    unfold sOocPure oocPurePhase; rw [withCb_cb, unpack_cb]
  have hg : Grew (unpackCode (sFaultShared ir (drvInp plan)).cb)
      (sOocPure ir (drvInp plan)).cb := by rw [hcb]; infer_instance
  have hgu : Grew (sFaultShared ir (drvInp plan)).cb
      (unpackCode (sFaultShared ir (drvInp plan)).cb) := inferInstance
  have hw := (hgu.ext (Nat.lt_of_le_of_lt (hg.trans T.reach.tab.cb).le h.small.2)
    (st_faultShared h).tab.wf).2
  have B := unpack_bind (s := sFaultShared ir (drvInp plan))
    (short := (ir.numSlots + 5).toUInt32) (wide := (ir.numSlots + 6).toUInt32)
    (st_faultShared h).skip (by omega) (by unfold fixedIds at hb; omega)
    (by unfold fixedIds at hb; omega)
  have hsz : (sOocPure ir (drvInp plan)).targetOffs =
      (unpackColdArgs (sFaultShared ir (drvInp plan)) (ir.numSlots + 5).toUInt32
        (ir.numSlots + 6).toUInt32).targetOffs := by
    unfold sOocPure oocPurePhase; rw [withCb_tasks]; rfl
  have hlt : ir.numSlots + 6 < (sOocPure ir (drvInp plan)).targetOffs.size := by
    rw [hsz, B.1]; unfold fixedIds at hb; omega
  rw [← hcb]
  refine label_mk h hw hg T.reach.tab.cb (Nat.lt_of_lt_of_le hlt T.reach.tab.size) ?_
    (Or.inl (Nat.le_add_right _ _)) fun e => by rw [e]; exact inside_before h hw hg
  rw [tail_keep T hlt (not_at_ne (by decide)), hsz]
  have := B.2.2
  rwa [hn6] at this

end Helpers

#trjitt_verify_axioms compiled_overrun
#trjitt_verify_axioms compiled_epilogue
#trjitt_verify_axioms compiled_faultShared
#trjitt_verify_axioms compiled_refresh
#trjitt_verify_axioms compiled_translateLoad
#trjitt_verify_axioms compiled_translateStore
#trjitt_verify_axioms compiled_syscallTramp
#trjitt_verify_axioms compiled_oocPureShared
#trjitt_verify_axioms compiled_oocPureWide

end Compiled

end Trjitt.Backend.X64DriverTotal
