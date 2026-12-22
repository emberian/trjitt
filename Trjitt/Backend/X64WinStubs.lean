import Trjitt.Backend.X64WinFlags
import Trjitt.Backend.X64WinProbeMiss
import Trjitt.Backend.X64SingletonExit

/-!
# The window stubs of a compiled program

`compiled_resolver`: the window resolver of a compiled program is code that resolves windows. `compiled_external`,
`compiled_probe`: every external stub and every shared probe a compiled program asked for is where `ExternalBound` and `ProbeBound`
say, with the resolver behind it.
-/

namespace Trjitt.Backend.X64WinProbeSite

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64WinProbeLayout
open Trjitt.Backend.X64SingletonExit Trjitt.Backend.X64StoreFault Trjitt.Backend.X64ColdStepper Trjitt.Backend.X64HostOracle

section Compiled
variable {ir : PackedIrProg} {plan : MachPlan}

/-- The resolver for permission `wr`, prefix included. -/
def resolverCode (wr : Bool) (b : CodeBuf) : CodeBuf := emitX64ResolveWindowExtHelper wr (emitX64ExtFast wr b (frameOffCtx + 24))

/-- Its number among the shared labels. -/
abbrev resolverNo (wr : Bool) : Nat := if wr then 11 else 10

theorem resolver_grew (wr : Bool) (b : CodeBuf) : Grew (emitPush64 b r11) (resolverCode wr b) := by
  haveI := grew_extFast_push wr b (frameOffCtx + 24)
  unfold resolverCode; infer_instance

/-- **The resolver of a compiled program that needs one.** -/
theorem compiled_resolver (h : DriverFits ir plan) {wr : Bool} (hq : flagOf (sSyscall ir (drvInp plan)) wr = true) :
    ∃ b, LabelAt ir plan (ir.numSlots + resolverNo wr) b (resolverCode wr b) := by
  have hf := fixedIds_lt h
  have hk := skip_fault ir (drvInp plan)
  cases wr with
  | false =>
    have T := t_extLoad ir (drvInp plan) hf hk h.small
    have e : sExtLoad ir (drvInp plan) = ((sSyscall ir (drvInp plan)).markTargetHere
        (drvTargets ir (drvInp plan)).winExtLoad).withCb (resolverCode false) := by
      unfold sExtLoad extLoadPhase; exact ite_eq_left hq
    refine ⟨_, label_code h (k := 10) e rfl (by decide) (by decide) (st_syscall h) T (r_extLoad ir _ hf hk).tab.cb ?_⟩
    refine inside_first h (st_syscall h).tab.wf (push64_fixups _ r11) (push64_lt _ r11) (Grew.trans ?_ T.reach.tab.cb)
    rw [e, X64LayoutProofs.withCb_cb, markTargetHere_cb]
    exact resolver_grew _ _
  | true =>
    have T := t_extStore ir (drvInp plan) hf hk h.small
    have hq' : flagOf (sExtLoad ir (drvInp plan)) true = true :=
      (by unfold sExtLoad extLoadPhase; infer_instance : Flags (sSyscall ir (drvInp plan)) (sExtLoad ir (drvInp plan))).up true hq
    have e : sExtStore ir (drvInp plan) = ((sExtLoad ir (drvInp plan)).markTargetHere
        (drvTargets ir (drvInp plan)).winExtStore).withCb (resolverCode true) := by
      unfold sExtStore extStorePhase; exact ite_eq_left hq'
    refine ⟨_, label_code h (k := 11) e rfl (by decide) (by decide) (st_extLoad h) T (r_extStore ir _ hf hk).tab.cb ?_⟩
    refine inside_first h (st_extLoad h).tab.wf (push64_fixups _ r11) (push64_lt _ r11) (Grew.trans ?_ T.reach.tab.cb)
    rw [e, X64LayoutProofs.withCb_cb, markTargetHere_cb]
    exact resolver_grew _ _

/-- What a call of the resolver needs: its id is bound inside the image, and the code there resolves windows. -/
structure ResolverOk (prof : Profile) (env : HostEnv) (ir : PackedIrProg) (plan : MachPlan) (wr : Bool) : Prop where
  lt   : (resolverId (drvTargets ir (drvInp plan)) wr).toNat < (compileX64CodeBuf ir plan).2.size
  le   : (compileX64CodeBuf ir plan).2[(resolverId (drvTargets ir (drvInp plan)) wr).toNat]!.toNat ≤ (compileX64CodeBuf ir plan).1.bytes.size
  ins  : land ir plan (resolverId (drvTargets ir (drvInp plan)) wr) < (compileX64 ir plan).code.size
  code : ResolvesAt prof ir.version env (compileX64 ir plan).code (land ir plan (resolverId (drvTargets ir (drvInp plan)) wr)) wr

theorem resolver_ok (h : DriverFits ir plan) (prof : Profile) {env : HostEnv} (hlen : (compileX64 ir plan).code.size ≤ env.code.len)
    {wr : Bool} (hq : flagOf (sSyscall ir (drvInp plan)) wr = true) : ResolverOk prof env ir plan wr := by
  obtain ⟨b, L⟩ := compiled_resolver h hq
  have hk : resolverNo wr < 20 := by cases wr <;> decide
  have e : (resolverId (drvTargets ir (drvInp plan)) wr).toNat = ir.numSlots + resolverNo wr := by
    have := fixed_toNat ir (drvInp plan) (fixedIds_lt h) hk
    cases wr <;> exact this
  have el : land ir plan (resolverId (drvTargets ir (drvInp plan)) wr) = finalAt ir plan (ir.numSlots + resolverNo wr) := by
    unfold land landing finalAt; rw [e]
  have eb : (resolverCode wr b).bytes = CodeBuf.pushBytes b.bytes (extFastBytes wr true ++ resolverBytes wr) := by
    unfold resolverCode
    rw [resolver_eq, show frameOffCtx + 24 = (if true then frameOffCtx + 24 else frameOffCtx + 16) from rfl, extFast_eq wr b true,
      CodeBuf.pushBytes_append]
  have ef : (resolverCode wr b).fixups = b.fixups := by
    unfold resolverCode
    rw [resolver_eq, show frameOffCtx + 24 = (if true then frameOffCtx + 24 else frameOffCtx + 16) from rfl, extFast_eq wr b true]
    generalize CodeBuf.pushBytes _ _ = x
    rfl
  have E := (emittedAt_final (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable L.wf ef
    (by rw [eb, CodeBuf.pushBytes_size]; omega) L.ext (wf_compiled h)).1
  have S := sliceAt_of_emittedAt eb E
  have s1 := S.append_left
  have s2 := S.append_right
  refine ⟨by rw [e]; exact L.lt, by rw [e]; exact L.valid.1, by rw [el]; exact L.inside, ?_⟩
  rw [el]
  unfold finalAt
  rw [L.offset]
  exact resolvesAt hlen ⟨s1, s2⟩

/-- **An external stub of a compiled program.** -/
theorem compiled_external (h : DriverFits ir plan) (prof : Profile) {env : HostEnv}
    {g : WindowGuardPlan} {tid : UInt32} (hR : ResolverOk prof env ir plan g.writable)
    (hk : (sMid ir (drvInp plan)).1.sharedStubs[SharedStub.external g.winSlot g.writable g.span]? = some tid) :
    ∃ bs, Grew (sMid ir (drvInp plan)).1.cb bs ∧ ExternalBound prof ir.version env (compileX64CodeBuf ir plan).1 bs
      (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable tid (resolverId (drvTargets ir (drvInp plan)) g.writable) g := by
  obtain ⟨u, U⟩ := compiled_sharedAt h hk
  have L := U.label
  have ecb : (sharedNext ir (drvInp plan) (.external g.winSlot g.writable g.span) tid u).cb =
      missPart (emitPush64 u.cb (sib g.winSlot)) (winHostReg g.winSlot) (sib g.winSlot) g.span
        (resolverId (drvTargets ir (drvInp plan)) g.writable) := by
    have := external_cb (u.markTargetHere tid) g.winSlot g.span (resolverId (drvTargets ir (drvInp plan)) g.writable)
    rw [markTargetHere_cb] at this
    exact this
  rw [ecb] at L
  exact ⟨u.cb, U.front, { ext := L.ext, wf := L.wf, tidLt := L.lt, tidAt := L.offset, tidIn := L.inside
                          resLt := hR.lt, resLe := hR.le, resIn := hR.ins, code := hR.code }⟩

/-- The local label of the shared probe, as the emitter binds it. -/
theorem emitProbe_offs (s : EmitState) (slot : UInt8) (wr : Bool) (span : UInt32) (hs : s.targets.skip = 0)
    (hS : (emitProbe s slot wr span).targetOffs.size < 2 ^ 32) :
    s.allocTarget.2.toNat = s.targetOffs.size ∧ (emitProbe s slot wr span).targetOffs.size = s.targetOffs.size + 1 ∧
    (emitProbe s slot wr span).targetOffs[s.targetOffs.size]! =
      (probeHead s.cb (winHostReg slot) (sib slot) (tblOf wr) span s.allocTarget.2).bytes.size.toUInt32 := by
  obtain ⟨p1, p2, p3, -⟩ := allocTarget_facts s
  have c1 := X64DriverWalk.allocTarget_cb s
  rw [hs, Nat.add_zero] at p3
  unfold emitProbe resolveExternal at hS ⊢
  generalize hp : s.allocTarget = p at *
  obtain ⟨P, miss⟩ := p
  dsimp only at hS p1 p2 p3 c1 ⊢
  have z : P.targetOffs.size = s.targetOffs.size + 1 := by rw [p1, Array.size_push]
  rw [withCb_tasks, mark_size, withCb_tasks, z] at hS
  have em : miss.toNat = s.targetOffs.size := by rw [p3]; exact toUInt32_toNat_of_lt (by omega)
  have sk : P.targets.skip = 0 := by rw [p2]; exact hs
  refine ⟨em, by rw [withCb_tasks, mark_size, withCb_tasks, z], ?_⟩
  rw [withCb_tasks, ← em, mark_get (by rw [withCb_tasks]; exact sk) (by rw [withCb_tasks, z, em]; omega), X64LayoutProofs.withCb_cb, c1]
  rfl

/-- **A shared probe of a compiled program**, its local label included. -/
theorem compiled_probe (h : DriverFits ir plan) (prof : Profile) {env : HostEnv}
    {g : WindowGuardPlan} {tid : UInt32} (hR : ResolverOk prof env ir plan g.writable)
    (hk : (sMid ir (drvInp plan)).1.sharedStubs[SharedStub.window g.winSlot g.writable g.span]? = some tid) :
    ∃ (bs : CodeBuf) (miss : UInt32), Grew (sMid ir (drvInp plan)).1.cb bs ∧ ProbeBound prof ir.version env (compileX64CodeBuf ir plan).1 bs
      (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable tid miss (resolverId (drvTargets ir (drvInp plan)) g.writable) g := by
  obtain ⟨u, U⟩ := compiled_sharedAt h hk
  have hf := fixedIds_lt h
  have L := U.label
  have hsm := U.small
  have hsz := U.size
  have gv := U.grew
  have keep := U.keep
  have ev : sharedNext ir (drvInp plan) (.window g.winSlot g.writable g.span) tid u =
      emitProbe (u.markTargetHere tid) g.winSlot g.writable g.span := rfl
  rw [ev] at L hsm hsz gv keep
  have hsk : (u.markTargetHere tid).targets.skip = 0 := by rw [markTargetHere_targets]; exact U.skip
  obtain ⟨em, ez, om⟩ := emitProbe_offs (u.markTargetHere tid) g.winSlot g.writable g.span hsk hsm
  have ecb := emitProbe_cb (u.markTargetHere tid) g.winSlot g.writable g.span
  generalize (u.markTargetHere tid).allocTarget.2 = miss at em om ecb
  rw [mark_size] at em ez om
  rw [markTargetHere_cb] at om ecb
  rw [markTargetHere_targets, U.targets] at ecb
  rw [ecb] at L gv
  have g1 : Grew u.cb (probeHead u.cb (winHostReg g.winSlot) (sib g.winSlot) (tblOf g.writable) g.span miss) := by
    unfold probeHead hitPart lookStub foundPart rowPart tagPart; infer_instance
  have g2 : Grew (probeHead u.cb (winHostReg g.winSlot) (sib g.winSlot) (tblOf g.writable) g.span miss)
      (probeStub u.cb (winHostReg g.winSlot) (sib g.winSlot) (tblOf g.writable) g.span miss
        (resolverId (drvTargets ir (drvInp plan)) g.writable)) := by unfold probeStub missPart; infer_instance
  have hzc := L.ext.bytes.1
  have hB := h.bytes
  have l2 := g2.le
  have w1 := (g1.ext (by omega) L.wf).2
  have hbase := U.base
  have Lm := label_front h (i := u.targetOffs.size) w1 g2 gv (by omega)
    (by unfold fixedIds at hbase; omega) (dyn_not_tail hbase) (by rw [keep _ (Nat.le_refl _) (by omega), om])
  exact ⟨u.cb, miss, U.front,
    { ext := L.ext, wf := L.wf, tidLt := L.lt, tidAt := L.offset, tidIn := L.inside
      misLt := by rw [em]; exact Lm.lt
      misAt := by rw [em]; exact Lm.offset
      resLt := hR.lt, resLe := hR.le, resIn := hR.ins, code := hR.code }⟩

#trjitt_verify_axioms resolver_ok
#trjitt_verify_axioms compiled_external
#trjitt_verify_axioms compiled_probe

end Compiled

end Trjitt.Backend.X64WinProbeSite
