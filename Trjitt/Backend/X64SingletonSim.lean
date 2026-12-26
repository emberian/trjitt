import Trjitt.Backend.X64SingletonLayout
import Trjitt.Backend.X64DriverBind

/-!
# A slice headed by one window access on x86-64

`emitSingleton` is the shared stub for a slice whose only window operation is its first slot. The call
site puts the guest address in `rdx` and the fault pc with the block refund in `rcx`.

* `lone_call`: the call comes back with `rdx` good for this access (`LoneBack.ready`), or stands on the
  stub's fault path with the block debit returned (`LoneBack.fault`).
* `sim_loneLoad`, `sim_loneStoreReg`, `sim_loneStoreImm`: call site and access are one guest step, or the
  guest halts with an access violation and the host is on the fault path (`LoneTrap`).

On a table hit `rdx` is the pointer of the window. On a miss it is what the translation helper returned,
good for this access only; a store may have called the host, so the layout of guest memory may be new.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64SingletonSim

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimMem Trjitt.Backend.X64OpSimWinGuard
open Trjitt.Backend.X64WinProbeLayout Trjitt.Backend.X64WinProbeSite Trjitt.Backend.X64SingletonLayout
open Trjitt.Backend.X64CallKit (Item ItemsAt)
open Trjitt.Backend.X64OpSimSlow (Reach oreach_of_exec LoadsAt StoresAt OSlotStep SlowEff)
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)
open Trjitt.Backend.X64Lazy (memLoadWidth emitMemLoadWidth_bytes)
open Trjitt.Backend.X64StoreFault (Is Keep FastW MemFrame LoneEnd LoneCode After HelperAt lone_run helper_load
  helper_store packedRefund StackBelow TableBytes LoadTranslated Translated)

variable {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout} {L : X64Site}
  {top : Nat} {st : PackedIrState} {a : X64Arch} {ms : X64Arch.MachineState} {b bs cb : CodeBuf}
  {offs : Array UInt32} {ptid : UInt32} {n : Nat} {sys : SyscallHandler} {ir : PackedIrProg}
  {H : HostCallContract ver a.profile env sys} {g : HostSide}

/-- The stub `tid` names is the lone-access stub for `wr` and `span`, emitted at `bs`; `helper` is the
    translation helper and `epi` the epilogue. -/
structure LoneBound (cb bs : CodeBuf) (offs : Array UInt32) (ptid tid miss fault helper epi : UInt32)
    (wr : Bool) (span : UInt32) : Prop where
  ext   : X64Ext (loneStub bs wr span miss fault helper epi) cb
  wf    : CodeBufFixupsWf bs
  tidLt : tid.toNat < offs.size
  tidAt : offs[tid.toNat]!.toNat = bs.bytes.size
  tidIn : x64RemapOff cb offs offs[tid.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size
  misLt : miss.toNat < offs.size
  misAt : offs[miss.toNat]!.toNat = (loneHit bs wr span miss).bytes.size
  fauLt : fault.toNat < offs.size
  fauAt : offs[fault.toNat]!.toNat = (loneBack bs wr span miss fault helper).bytes.size
  hlpLt : helper.toNat < offs.size
  hlpLe : offs[helper.toNat]!.toNat ≤ cb.bytes.size
  hlpIn : x64RemapOff cb offs offs[helper.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size
  epiLt : epi.toNat < offs.size
  epiLe : offs[epi.toNat]!.toNat ≤ cb.bytes.size

/-- What the slice needs of the pointer in `rdx`, for a guest state and a layout: that it serves the
    guest's access. -/
abbrev Access := HostLayout → State → Prop

/-- Behind the call: the pointer is ready, or the host is on the stub's fault path. -/
inductive LoneBack (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv) (HL : HostLayout) (L : X64Site)
    (top : Nat) (img : ByteArray) (st : PackedIrState) (n offR offF : Nat) (va : UInt64) (pk : BitVec 64)
    (Acc : Access) (NoAcc vk : Prop) (s t : State) : Prop
  | ready (HL' : HostLayout) (mem : MemInv ver cfg feat env HL' L top st t)
      (rel : X64Boundary t st (n + 1)) (at_ : X64At feat env.code.base img offR t)
      (keep : Keep [rax, rcx, rdx] s.cpu.gpr t.cpu.gpr) (acc : Acc HL' t)
      (vec : vk → HL' = HL ∧ ∀ y : Fin 16, y ≠ 6 → xmmLo t y = xmmLo s y)
  | fault (HL' : HostLayout) (mem : MemInv ver cfg feat env HL' L top st t)
      (rel : X64Boundary t st 1) (at_ : X64At feat env.code.base img (offF + (alu64ri32 .add rsp 8).length) t)
      (addr : t.cpu.gpr.get rdx = va.toBitVec) (packed : t.cpu.gpr.get rcx = pk) (no : NoAcc)

/-- `MemInv` behind the stub. -/
theorem memInv_of_after {HL' : HostLayout} {hi : Nat} {img : ByteArray} {vk : Prop} {s1 s2 t : State}
    (hI : MemInv ver cfg a.profile.feat env HL L top st s1)
    (hhi : s1.cpu.gpr.get rsp = Addr.add env.stack.base hi) (h8 : 8 ≤ hi) (hle : hi ≤ top)
    (hpk : s2.cpu.pkru = s1.cpu.pkru) (hf : MemFrame (FastW env hi) s1.proc.mm.mem s2.proc.mm.mem)
    (A : After ver cfg a.profile.feat env HL HL' st.vm.mem (hi - 8) top img vk s2 t)
    (hbp : t.cpu.gpr.get rbp = s1.cpu.gpr.get rbp) : MemInv ver cfg a.profile.feat env HL' L top st t := by
  have htop := hI.topIn
  have hcs := hI.env_ok.stack_canon
  have hdis := hI.env_ok.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hdis
  dsimp only at hdis
  refine hI.rebuild (A.rsp.trans ?_) hbp A.ac A.df A.shstk A.env_ok rfl rfl (fun x h1 h2 h3 => ?_)
    (A.codeR (spanPerm_frame hpk hf.check hI.codeR)) (fun _ => ⟨rfl, rfl⟩) (A.flat.trans hI.flat) A.serv A.mapped
    A.tables A.tramp
  · rw [hhi]; exact congrArg _ (by omega)
  · rw [hhi, span_add_toNat hcs (by omega)] at h1
    exact (A.frames x (by omega) h2 h3).trans (hf.read x (by unfold FastW StackBelow; omega))

/-- **The call of the stub**, for any helper and any reading of its result: `hwin` and `hq` say that a
    window's pointer and a translated pointer serve the access, `hno` that a refusal means the guest's
    access fails. -/
theorem lone_call {c1 c2 : CodeBuf} {tid miss fault helper epi : UInt32} {wr : Bool} {span : UInt32}
    {va : UInt64} {pk : BitVec 64} {Acc : Access} {NoAcc vk : Prop}
    {Q : HostLayout → GuestMem → UInt64 → BitVec 64 → State → Prop}
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (n + 1))
    (ec : X64OpSimCall.Emits c1 c2 [.rel [0xE8#8] tid]) (w1 : CodeBufFixupsWf c1)
    (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31) (y2 : X64Ext c2 cb)
    (himg : (finalizeX64CodeBuf cb offs ptid).1.size ≤ env.code.len)
    (hsz : (finalizeX64CodeBuf cb offs ptid).1.size < 2 ^ 31)
    (hc2in : x64RemapOff cb offs c2.bytes.size < (finalizeX64CodeBuf cb offs ptid).1.size)
    (hB : LoneBound cb bs offs ptid tid miss fault helper epi wr span) (h0 : 0 < span.toNat)
    (hH : HelperAt a H cfg (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs offs[helper.toNat]!.toNat)
      span.toNat vk Q)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs c1.bytes.size) ms.1)
    (hva : ms.1.cpu.gpr.get rdx = va.toBitVec) (hpk : ms.1.cpu.gpr.get rcx = pk)
    (hn : packedRefund pk = BitVec.ofNat 64 n)
    (hwin : ∀ (t : State), MemInv ver cfg a.profile.feat env HL L top st t →
      WinPtr HL st.vm.mem va.toNat span.toNat wr (t.cpu.gpr.get rdx) → Acc HL t)
    (hq : ∀ (HL' : HostLayout) (u t : State), Q HL' st.vm.mem va (t.cpu.gpr.get rdx) u → t.cpu.gpr.get rdx ≠ 0 →
      t.proc.mm.mem = u.proc.mm.mem → t.cpu.pkru = u.cpu.pkru → Acc HL' t)
    (hno : ∀ (HL' : HostLayout) (u : State), Q HL' st.vm.mem va 0 u → NoAcc) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
      LoneBack ver cfg a.profile.feat env HL L top (finalizeX64CodeBuf cb offs ptid).1 st n
        (x64RemapOff cb offs c2.bytes.size) (x64RemapOff cb offs offs[fault.toNat]!.toNat) va pk Acc NoAcc vk
        ms.1 mt.1 := by
  have hble : offs[tid.toNat]!.toNat ≤ cb.bytes.size := by
    have h2 : X64DriverWalk.Grew bs (loneStub bs wr span miss fault helper epi) := by
      unfold loneStub; infer_instance
    have := h2.le
    have := hB.ext.bytes.1
    rw [hB.tidAt]; omega
  obtain ⟨hi, m2, run2, hhi, hroom, hle, hal, hE2, hl2, hrip2, hg2, hv2, hpk2, hdf2, hf2, hret⟩ :=
    enter_stub hI hrel ec w1 wf hsize y2 himg hc2in hB.tidLt hble hB.tidIn hat
  unfold helperRoom at hroom
  obtain ⟨⟨B, D, F, J, C⟩, -⟩ := loneCode_final (offs := offs) (ptid := ptid) hB.wf wf hsize hB.ext hB.misLt hB.misAt
    hB.fauLt hB.fauAt hB.hlpLt hB.hlpLe hB.epiLt hB.epiLe
  have henv := hI.env_ok
  have htop := hI.topIn
  have hdis := henv.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hdis
  dsimp only at hdis
  have htr2 : TrampOk a.profile.feat env m2.1.proc.mm.mem := by
    refine X64StoreFault.TrampOk.of_eq (hf2.rd64 fun i hi' => ?_) hI.tramp
    have e : (Addr.add env.ctx (0xB0 + i)).toNat = env.ctx.toNat + (0xB0 + i) :=
      span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (i := 0xB0 + i) (by show 0xB0 + i ≤ 0x918; omega)
    show ¬ FastW env hi (Addr.add (Addr.add env.ctx 0xB0) i)
    rw [addr_add_add]
    unfold FastW StackBelow
    omega
  have hr2 : ∀ r, r ≠ rsp → m2.1.cpu.gpr.get r = ms.1.cpu.gpr.get r := fun r hr => by
    rw [hg2]; exact gprs_get_set_ne _ (Ne.symm hr) _
  obtain ⟨k3, ⟨m3, g'⟩, run3, hend, hg⟩ := lone_run (H := H) (HL := HL) (wr := wr) (va := va) (Q := Q) rfl hE2
    (by omega) (by rw [show hi - 8 - 8 = hi - 16 by omega]; omega)
    (hI.serv.frame hpk2 hf2.check (fun _ => rfl) rfl) htr2 h0 himg hsz hl2 C hB.hlpIn hH
    (by rw [← hB.tidAt]; exact hrip2) ((hr2 _ (by decide)).trans hva) g m2.2
  subst hg
  refine ⟨_, m3, (X64Arch.stepN_oracle_of_machine a H _ run2).trans run3, ?_⟩
  have cu0 := hrel.2
  cases hend with
  | hit A rip keep win =>
    have hvec : vk → HL = HL ∧ ∀ y : Fin 16, y ≠ 6 → xmmLo m3.1 y = xmmLo ms.1 y := fun h =>
      ⟨rfl, fun y hy => ((A.vec h).2 y hy).trans (by unfold xmmLo; rw [hv2])⟩
    have hk : ∀ r, r ≠ rax → r ≠ rcx → r ≠ rdx → m3.1.cpu.gpr.get r = ms.1.cpu.gpr.get r := fun r n1 n2 n3 => by
      by_cases hs : r = rsp
      · subst hs; rw [A.rsp, hhi]; exact congrArg _ (by omega)
      · rw [keep r (by simp [n1, n2, n3, hs]), hr2 r hs]
    have hM := memInv_of_after hI hhi (by omega) hle hpk2 hf2 A (hk _ (by decide) (by decide) (by decide))
    refine .ready HL hM ⟨⟨A.tf, hrel.1.2.1, fun i => ?_⟩, ?_⟩ ⟨rip.trans hret, A.loaded⟩
      (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        exact hk r hr.1 hr.2.1 hr.2.2) (hwin _ hM win) hvec
    · rw [hk _ (hostReg_ne_rax i) (hostReg_ne_rcx i) (hostReg_ne_rdx i)]; exact hrel.1.2.2 i
    · rw [hk _ (by decide) (by decide) (by decide)]; exact hrel.2
  | done HL' u A rip keep ne q mem pkru =>
    have hvec : vk → HL' = HL ∧ ∀ y : Fin 16, y ≠ 6 → xmmLo m3.1 y = xmmLo ms.1 y := fun h =>
      ⟨(A.vec h).1, fun y hy => ((A.vec h).2 y hy).trans (by unfold xmmLo; rw [hv2])⟩
    have hk : ∀ r, r ≠ rax → r ≠ rcx → r ≠ rdx → m3.1.cpu.gpr.get r = ms.1.cpu.gpr.get r := fun r n1 n2 n3 => by
      by_cases hs : r = rsp
      · subst hs; rw [A.rsp, hhi]; exact congrArg _ (by omega)
      · rw [keep r (by simp [n1, n2, n3, hs]), hr2 r hs]
    have hM := memInv_of_after hI hhi (by omega) hle hpk2 hf2 A (hk _ (by decide) (by decide) (by decide))
    refine .ready HL' hM ⟨⟨A.tf, hrel.1.2.1, fun i => ?_⟩, ?_⟩ ⟨rip.trans hret, A.loaded⟩
      (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        exact hk r hr.1 hr.2.1 hr.2.2) (hq HL' u _ q ne mem pkru) hvec
    · rw [hk _ (hostReg_ne_rax i) (hostReg_ne_rcx i) (hostReg_ne_rdx i)]; exact hrel.1.2.2 i
    · rw [hk _ (by decide) (by decide) (by decide)]; exact hrel.2
  | fault HL' u A rip keep packed cu q =>
    have hk : ∀ r, r ≠ rax → r ≠ rcx → r ≠ x64Cu → m3.1.cpu.gpr.get r = ms.1.cpu.gpr.get r := fun r n1 n2 n3 => by
      by_cases hs : r = rsp
      · subst hs; rw [A.rsp, hhi]; exact congrArg _ (by omega)
      · rw [keep r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨n1, n2, hs, n3⟩), hr2 r hs]
    have hM := memInv_of_after hI hhi (by omega) hle hpk2 hf2 A (hk _ (by decide) (by decide) (by decide))
    refine .fault HL' hM ⟨⟨A.tf, hrel.1.2.1, fun i => ?_⟩, ?_⟩ ⟨rip, A.loaded⟩
      ((hk _ (by decide) (by decide) (by decide)).trans hva) (packed.trans ((hr2 _ (by decide)).trans hpk)) (hno HL' u q)
    · rw [hk _ (hostReg_ne_rax i) (hostReg_ne_rcx i) (by revert i; decide)]; exact hrel.1.2.2 i
    · have e : m3.1.cpu.gpr.get x64Cu = ms.1.cpu.gpr.get x64Cu + BitVec.ofNat 64 n := by
        rw [cu, hr2 _ (by decide), hr2 _ (by decide), hpk, hn]
      rw [e, cu0, Arm64OpSim.cu_refund_step, BitVec.sub_add_cancel]
      rfl

/-! ## The call site -/

/-- What the slice header emits: the guest address, the packed fault pc and refund, the call. -/
def loneSite (b : CodeBuf) (g : WindowGuardPlan) (pc refund tid : UInt32) : CodeBuf :=
  emitCallFixup (emitMov32ri (emitX64WinStart b rdx g.baseReg g.minOff) rcx (packColdArgs pc refund)) tid

/-- The packed argument, zero-extended as `mov ecx, imm32` leaves it. -/
abbrev loneArg (pc refund : UInt32) : BitVec 64 := (packColdArgs pc refund).toBitVec.setWidth 64

theorem loneArg_refund {pc refund : UInt32} (hp : pc < 0x400000) (hc : refund < 1024) :
    packedRefund (loneArg pc refund) = BitVec.ofNat 64 refund.toNat := by
  have h := congrArg UInt32.toNat (unpack_packColdArgs pc refund hp hc).2
  rw [UInt32.toNat_shiftRight] at h
  unfold packedRefund loneArg
  apply BitVec.eq_of_toNat_eq
  have e : (packColdArgs pc refund).toBitVec.toNat = (packColdArgs pc refund).toNat := rfl
  have h1 := (packColdArgs pc refund).toBitVec.isLt
  have h2 : refund.toNat < 2 ^ 32 := refund.toNat_lt
  have h3 : ((22 : UInt32).toNat % 32) = 22 := by decide
  rw [h3] at h
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (packColdArgs pc refund).toBitVec.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h1, e, h]

/-- Steps that write no memory and only the scratch registers. -/
theorem scratch_kept {s t : State} (hI : MemInv ver cfg a.profile.feat env HL L top st s) (hrel : X64Boundary s st n)
    (hm : t.proc.mm.mem = s.proc.mm.mem) (hpk : t.cpu.pkru = s.cpu.pkru) (htf : t.cpu.rflags.tf = false)
    (hac : t.cpu.rflags.ac = false) (hdf : t.cpu.rflags.df = s.cpu.rflags.df) (hss : t.thread.shstk = none)
    (hk : Keep [rax, rcx, rdx] s.cpu.gpr t.cpu.gpr) :
    MemInv ver cfg a.profile.feat env HL L top st t ∧ X64Boundary t st n := by
  refine ⟨hI.sameMem hm hpk (hk _ (by decide)) (hk _ (by decide)) hac (hdf.trans hI.df) hss rfl rfl rfl,
    ⟨htf, hrel.1.2.1, fun i => ?_⟩, (hk _ (by decide)).trans hrel.2⟩
  refine (hk _ ?_).trans (hrel.1.2.2 i)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨hostReg_ne_rax i, hostReg_ne_rcx i, hostReg_ne_rdx i⟩

/-- **The header of a singleton slice**, from the slice's first instruction to behind the call. -/
theorem lone_site {gd : WindowGuardPlan} {pc refund tid miss fault helper epi : UInt32}
    {Acc : Access} {NoAcc vk : Prop} {Q : HostLayout → GuestMem → UInt64 → BitVec 64 → State → Prop} {va : UInt64}
    (hr : gd.baseReg.toNat < 11) (hbd : va = st.vm.getReg gd.baseReg + sextInt64 gd.minOff.toInt)
    (hp : pc < 0x400000) (hc : refund < 1024)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (refund.toNat + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (ext : X64Ext (loneSite b gd pc refund tid) cb)
    (himg : (finalizeX64CodeBuf cb offs ptid).1.size ≤ env.code.len)
    (hsz : (finalizeX64CodeBuf cb offs ptid).1.size < 2 ^ 31)
    (hin : x64RemapOff cb offs (loneSite b gd pc refund tid).bytes.size < (finalizeX64CodeBuf cb offs ptid).1.size)
    (hB : LoneBound cb bs offs ptid tid miss fault helper epi gd.writable gd.span) (h0 : 0 < gd.span.toNat)
    (hH : HelperAt a H cfg (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs offs[helper.toNat]!.toNat)
      gd.span.toNat vk Q)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hwin : ∀ (t : State), MemInv ver cfg a.profile.feat env HL L top st t →
      WinPtr HL st.vm.mem va.toNat gd.span.toNat gd.writable (t.cpu.gpr.get rdx) → Acc HL t)
    (hq : ∀ (HL' : HostLayout) (u t : State), Q HL' st.vm.mem va (t.cpu.gpr.get rdx) u → t.cpu.gpr.get rdx ≠ 0 →
      t.proc.mm.mem = u.proc.mm.mem → t.cpu.pkru = u.cpu.pkru → Acc HL' t)
    (hno : ∀ (HL' : HostLayout) (u : State), Q HL' st.vm.mem va 0 u → NoAcc) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
      LoneBack ver cfg a.profile.feat env HL L top (finalizeX64CodeBuf cb offs ptid).1 st refund.toNat
        (x64RemapOff cb offs (loneSite b gd pc refund tid).bytes.size) (x64RemapOff cb offs offs[fault.toNat]!.toNat)
        va (loneArg pc refund) Acc NoAcc vk ms.1 mt.1 := by
  have hz := ext.bytes.1
  have h32 := wf.sizeLt
  unfold loneSite at ext hin hz ⊢
  generalize hc1 : emitX64WinStart b rdx gd.baseReg gd.minOff = c1 at ext hin hz ⊢
  generalize hc2 : emitMov32ri c1 rcx (packColdArgs pc refund) = c2 at ext hin hz ⊢
  have g1 : X64DriverWalk.Grew b c1 := by rw [← hc1]; infer_instance
  have g2 : X64DriverWalk.Grew c1 c2 := by rw [← hc2]; infer_instance
  have g3 : X64DriverWalk.Grew c2 (emitCallFixup c2 tid) := inferInstance
  have l1 := g1.le; have l2 := g2.le; have l3 := g3.le
  have w1 := (g1.ext (by omega) hw).2
  obtain ⟨x2, w2⟩ := g2.ext (by omega) w1
  have y2 := (g3.ext (by omega) w2).1.trans ext
  have y1 := x2.trans y2
  have hp0 := hI.inv.proc
  obtain ⟨k0, r0, -⟩ := go_winStart (tid := ptid) (w := rdx) (mo := gd.minOff) hI hrel.1 hr hw wf
    (by rw [hc1]; exact y1) hat.2 (Go.start hrel.1.1 hp0.ac hp0.shstk hat.1)
  rw [← hbd, hc1] at r0
  obtain ⟨m1, run1, cf1, zf1, h1⟩ := a.of_execSteps r0 ms.2
  have hl1 := loadedX64_of_same_mem_pkru hat.2 h1.mem h1.pkru
  have e2 : X64OpSimCall.Emits c1 c2 [.ins (Trjitt.Emit.X64Encoder.mov32ri rcx (packColdArgs pc refund))] := by
    rw [← hc2]; exact X64OpSimCall.Emits.via rfl
  obtain ⟨i2, o2⟩ := seg (offs := offs) (ptid := ptid) e2 w1 wf y2 (fun opc t h => by simp at h)
  obtain ⟨m2, run2, h2⟩ := a.of_execSteps (X64Adequacy.KX.mov32ri h1 rcx (packColdArgs pc refund) _
    (bytesAt_of_sliceAt_x64 hl1 i2.1) rfl) m1.2
  have hl2 := loadedX64_of_same_mem_pkru hat.2 h2.mem h2.pkru
  have hk2 : ∀ r, r ≠ rdx → r ≠ rcx → m2.1.cpu.gpr.get r = ms.1.cpu.gpr.get r := fun r n1 n2 => by
    rw [h2.gpr, gprs_get_set_ne _ (Ne.symm n2), gprs_get_set_ne _ (Ne.symm n1)]
  obtain ⟨hI2, hrel2⟩ := scratch_kept hI hrel h2.mem h2.pkru h2.tf h2.ac h2.df h2.shstk fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact hk2 r hr.2.2 hr.2.1
  have o2' : x64RemapOff cb offs c2.bytes.size = x64RemapOff cb offs c1.bytes.size +
      (Trjitt.Emit.X64Encoder.mov32ri rcx (packColdArgs pc refund)).length := by
    rw [o2]
    simp only [X64CallKit.itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len, Nat.add_zero]
  have ec : X64OpSimCall.Emits c2 (emitCallFixup c2 tid) [.rel [0xE8#8] tid] := X64OpSimCall.Emits.via rfl
  have hat2 : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs c2.bytes.size) m2.1 := ⟨by rw [o2']; exact h2.rip, hl2⟩
  have hva2 : m2.1.cpu.gpr.get rdx = va.toBitVec := by
    rw [h2.gpr, gprs_get_set_ne _ (by decide), gprs_get_set_self]
  have hpk2 : m2.1.cpu.gpr.get rcx = loneArg pc refund := by rw [h2.gpr, gprs_get_set_self]
  have hrf := loneArg_refund hp hc
  generalize loneArg pc refund = pk at hpk2 hrf ⊢
  obtain ⟨k3, mt, run3, hend⟩ := lone_call (g := g) (vk := vk) hI2 hrel2 ec w2 wf hsize ext himg hsz hin hB h0 hH
    hat2 hva2 hpk2 hrf hwin hq hno
  refine ⟨_, mt, (X64Arch.stepN_oracle_of_machine a H _ (run1.trans run2)).trans run3, ?_⟩
  cases hend with
  | ready HL' mem rel at_ keep acc vec =>
    refine .ready HL' mem rel at_ (fun r hr => (keep r hr).trans ?_) acc fun h => ⟨(vec h).1, fun y hy => ((vec h).2 y hy).trans ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact hk2 r hr.2.2 hr.2.1
    · unfold xmmLo; rw [h2.vec]
  | fault HL' mem rel at_ addr packed no => exact .fault HL' mem rel at_ addr packed no

/-! ## The access -/

/-- The pointer in `rdx` serves the guest load of `w` bytes at `va`. -/
def LoadAcc (cfg : AgaveConfig) (feat : Features) (m : GuestMem) (w : MemWidth) (va : UInt64) : Access :=
  fun HL' t => WinPtr HL' m va.toNat w.bytes.toNat false (t.cpu.gpr.get rdx) ∧ ∃ v, m.loadWithCfg cfg w va = some v ∧
    X86SpanPerm feat t ⟨t.cpu.gpr.get rdx, w.bytes.toNat⟩ .read ∧
    (ofBytesLE (8 * w.bytes.toNat) (readBytes t.proc.mm.mem (t.cpu.gpr.get rdx) w.bytes.toNat)).setWidth 64 =
      v.toBitVec

/-- The pointer in `rdx` serves the guest store of the low `w` bytes of `v` at `va`. -/
def StoreAcc (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv) (m : GuestMem) (w : MemWidth)
    (va v : UInt64) : Access :=
  fun HL' t => X64OpSimMem.WinPtr HL' m va.toNat w.bytes.toNat true (t.cpu.gpr.get rdx) ∧ ∃ m' sp o, m.storeWithCfg cfg w va v = some m' ∧ t.cpu.gpr.get rdx = Addr.add sp.base o ∧
    StoreSite ver feat env HL' m m' sp o w v t

theorem loadAcc_of_win {w : MemWidth} {va : UInt64} {span : Nat} {wr : Bool} {t : State}
    (hg : cfg.enableStackFrameGaps = false) (hs : w.bytes.toNat ≤ span)
    (hI : MemInv ver cfg a.profile.feat env HL L top st t)
    (h : WinPtr HL st.vm.mem va.toNat span wr (t.cpu.gpr.get rdx)) :
    LoadAcc cfg a.profile.feat st.vm.mem w va HL t := by
  obtain ⟨v, h1, h2, h3⟩ := h.load (cfg := cfg) (δ := 0) (addr := va) (w := w) hI.mapped hg (by omega) rfl
  rw [addr_add_zero] at h2 h3
  exact ⟨h.sub (δ := 0) (by omega) (fun h => by cases h) (addr_add_zero _), v, h1, h2, h3⟩

theorem storeAcc_of_win {w : MemWidth} {va v : UInt64} {span : Nat} {t : State}
    (hg : cfg.enableStackFrameGaps = false) (hs : w.bytes.toNat ≤ span)
    (hI : MemInv ver cfg a.profile.feat env HL L top st t)
    (h : WinPtr HL st.vm.mem va.toNat span true (t.cpu.gpr.get rdx)) :
    StoreAcc ver cfg a.profile.feat env st.vm.mem w va v HL t := by
  obtain ⟨m', sp, o, h1, h2, h3⟩ := h.store (cfg := cfg) (δ := 0) (addr := va) (w := w) hI.mapped hI.env_ok hg
    (by omega) rfl v
  rw [addr_add_zero] at h2
  exact ⟨h.sub (δ := 0) (by omega) (fun h => h) (addr_add_zero _), m', sp, o, h1, h2, h3⟩

theorem loadAcc_of_helper {w : MemWidth} {va : UInt64} {HL' : HostLayout} {m : GuestMem} {feat : Features} {u t : State}
    (h : LoadTranslated ver feat cfg env HL' m w va (t.cpu.gpr.get rdx) u) (hne : t.cpu.gpr.get rdx ≠ 0)
    (hm : t.proc.mm.mem = u.proc.mm.mem) (hpk : t.cpu.pkru = u.cpu.pkru) : LoadAcc cfg feat m w va HL' t := by
  cases hl : m.loadWithCfg cfg w va with
  | none => exact absurd (h.fault hl) hne
  | some v =>
    obtain ⟨-, h2, h3⟩ := h.hit v hl
    exact ⟨h.place hne, v, hl, spanPerm_frame hpk (fun _ _ _ _ => by rw [hm]) h2, by rw [hm]; exact h3⟩

theorem storeAcc_of_helper {w : MemWidth} {va v : UInt64} {HL' : HostLayout} {m : GuestMem} {feat : Features} {u t : State}
    (h : Translated ver feat cfg env HL' m w va v (t.cpu.gpr.get rdx) u) (hne : t.cpu.gpr.get rdx ≠ 0)
    (hm : t.proc.mm.mem = u.proc.mm.mem) (hpk : t.cpu.pkru = u.cpu.pkru) :
    StoreAcc ver cfg feat env m w va v HL' t := by
  cases hl : m.storeWithCfg cfg w va v with
  | none => exact absurd (h.fault hl) hne
  | some m' =>
    obtain ⟨sp, o, h1, S⟩ := StoreSite.of_translated h hl
    exact ⟨h.place hne, m', sp, o, hl, h1, { S with
      perm := spanPerm_frame hpk (fun _ _ _ _ => by rw [hm]) S.perm
      done := fun s'' k1 k2 => S.done s'' (by rw [← hm]; exact k1) (k2.trans hpk) }⟩

theorem load_refused {w : MemWidth} {va : UInt64} {HL' : HostLayout} {m : GuestMem} {feat : Features} {u : State}
    (h : LoadTranslated ver feat cfg env HL' m w va 0 u) : m.loadWithCfg cfg w va = none := by
  cases hl : m.loadWithCfg cfg w va with
  | none => rfl
  | some v => exact absurd rfl (h.hit v hl).1

theorem store_refused {w : MemWidth} {va v : UInt64} {HL' : HostLayout} {m : GuestMem} {feat : Features} {u : State}
    (h : Translated ver feat cfg env HL' m w va v 0 u) : m.storeWithCfg cfg w va v = none := by
  cases hl : m.storeWithCfg cfg w va v with
  | none => rfl
  | some m' => exact absurd rfl (h.hit m' hl).1

/-! ## The guest's side of a refused access -/

section Guest

variable {w : MemWidth} {base : Sbpf.Reg} {off : Int16} {delta : UInt16} {ws : UInt8}

theorem guest_winLoad_fault {dst : Sbpf.Reg}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .fastWinLoad ws w dst base off delta)
    (hg : ir.cfg.enableStackFrameGaps = false) (hv : PackedIrStateValid st)
    (hl : st.vm.mem.loadWithCfg ir.cfg w (st.vm.getReg base + sextInt64 off.toInt) = none) :
    stepPackedIr ir sys st = .halt .accessViolation (loadFaultVm ir.cfg
      { st.vm with cu := st.vm.cu - 1 } w (st.vm.getReg base + sextInt64 off.toInt)) := by
  have hl' : st.vm.mem.load w (st.vm.getReg base + sextInt64 off.toInt) = none := by
    unfold GuestMem.loadWithCfg at hl
    simpa only [hg, Bool.not_false, ↓reduceIte] using hl
  have h' : execFastWinLoad { st.vm with cu := st.vm.cu - 1 }
      (PackedIrState.getWin { st with coldMidBlock := false } ws) w base off delta = none :=
    (execFastWinLoad_eq_load { st.vm with cu := st.vm.cu - 1 } (st.getWin ws)
      (winValid_charged hv ws) w base off delta).trans hl'
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hg, Bool.false_eq_true, ↓reduceIte, h']
  rfl

theorem guest_winStoreReg_fault {src : Sbpf.Reg}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .fastWinStoreReg ws w base src off delta)
    (hg : ir.cfg.enableStackFrameGaps = false) (hv : PackedIrStateValid st)
    (hs : st.vm.mem.storeWithCfg ir.cfg w (st.vm.getReg base + sextInt64 off.toInt) (st.vm.getReg src) = none) :
    stepPackedIr ir sys st = .halt .accessViolation (storeFaultVm ir.cfg
      { st.vm with cu := st.vm.cu - 1 } w (st.vm.getReg base + sextInt64 off.toInt)) := by
  have h' : execFastWinStore { st.vm with cu := st.vm.cu - 1 }
      (PackedIrState.getWin { st with coldMidBlock := false } ws) w base off delta
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src) = none :=
    (execFastWinStore_eq_store { st.vm with cu := st.vm.cu - 1 } (st.getWin ws)
      (winValid_charged hv ws) w base off delta _).trans (store_of_cfg hg hs)
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hg, Bool.false_eq_true, ↓reduceIte, h']
  rfl

theorem guest_winStoreImm_fault {imm : Int32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .fastWinStoreImm ws w base off delta imm)
    (hg : ir.cfg.enableStackFrameGaps = false) (hv : PackedIrStateValid st)
    (hs : st.vm.mem.storeWithCfg ir.cfg w (st.vm.getReg base + sextInt64 off.toInt) (sext32To64 imm) = none) :
    stepPackedIr ir sys st = .halt .accessViolation (storeFaultVm ir.cfg
      { st.vm with cu := st.vm.cu - 1 } w (st.vm.getReg base + sextInt64 off.toInt)) := by
  have h' : execFastWinStore { st.vm with cu := st.vm.cu - 1 }
      (PackedIrState.getWin { st with coldMidBlock := false } ws) w base off delta (sext32To64 imm) = none :=
    (execFastWinStore_eq_store { st.vm with cu := st.vm.cu - 1 } (st.getWin ws)
      (winValid_charged hv ws) w base off delta _).trans (store_of_cfg hg hs)
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hg, Bool.false_eq_true, ↓reduceIte, h']
  rfl

end Guest

/-! ## The saved window -/

/-- What `saveWindows` appends for a slice with one window: a copy of `rdx`, when a later slice wants it. -/
def saveBuf (b : CodeBuf) (x : UInt8) : CodeBuf := if x = 0 then b else emitMovqXmmFromGpr b x rdx

theorem saveWindows_one (es : EmitState) (h : X64Xmm.Hint) (h1 : h.save1 = 0) :
    (saveWindows es h).cb = saveBuf es.cb h.save0 := by
  unfold saveWindows saveBuf
  rw [h1]
  by_cases h0 : h.save0 = 0
  · simp [h0]
  · simp [h0, X64LayoutProofs.withCb_cb]

/-- The vector registers a lone access may change: `xmm6`, and the one the window is saved in. -/
def VecKept (x : UInt8) (s t : State) : Prop :=
  ∀ y : Fin 16, y ≠ 6 → (x ≠ 0 → y ≠ xreg x) → xmmLo t y = xmmLo s y

/-- **Behind the call and the save.** -/
theorem lone_saved {offF : Nat} {c : CodeBuf} {x : UInt8} {va : UInt64} {pk : BitVec 64} {Acc : Access}
    {NoAcc vk : Prop} {s0 : State} (hx : x.toNat < 16)
    (hacc : ∀ (HL' : HostLayout) (t u : State), Acc HL' t → u.cpu.gpr = t.cpu.gpr → u.proc.mm.mem = t.proc.mm.mem →
      u.cpu.pkru = t.cpu.pkru → Acc HL' u)
    (hw : CodeBufFixupsWf c) (wf : X64RelaxFixupsWf cb) (ext : X64Ext (saveBuf c x) cb)
    (hB : LoneBack ver cfg a.profile.feat env HL L top (finalizeX64CodeBuf cb offs ptid).1 st n
      (x64RemapOff cb offs c.bytes.size) offF va pk Acc NoAcc vk s0 ms.1) :
    (∃ (k : Nat) (mt : X64Arch.MachineState) (HL' : HostLayout), StepN a.machine k ms mt ∧
      MemInv ver cfg a.profile.feat env HL' L top st mt.1 ∧ X64Boundary mt.1 st (n + 1) ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
        (x64RemapOff cb offs (saveBuf c x).bytes.size) mt.1 ∧
      Keep [rax, rcx, rdx] s0.cpu.gpr mt.1.cpu.gpr ∧ Acc HL' mt.1 ∧ (vk → HL' = HL ∧ VecKept x s0 mt.1) ∧
      (x ≠ 0 → xmmLo mt.1 (xreg x) = mt.1.cpu.gpr.get rdx)) ∨
    (NoAcc ∧ ∃ HL', MemInv ver cfg a.profile.feat env HL' L top st ms.1 ∧ X64Boundary ms.1 st 1 ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
        (offF + (alu64ri32 .add rsp 8).length) ms.1 ∧
      ms.1.cpu.gpr.get rdx = va.toBitVec ∧ ms.1.cpu.gpr.get rcx = pk) := by
  cases hB with
  | fault HL' mem rel at_ addr packed no => exact .inr ⟨no, HL', mem, rel, at_, addr, packed⟩
  | ready HL' mem rel at_ keep acc vec =>
    left
    unfold saveBuf at ext ⊢
    by_cases h0 : x = 0
    · simp only [h0, ↓reduceIte] at ext ⊢
      exact ⟨0, ms, HL', .zero _, mem, rel, at_, keep, acc, fun h => ⟨(vec h).1, fun y hy _ => (vec h).2 y hy⟩, fun h => absurd rfl h⟩
    simp only [h0, ↓reduceIte] at ext ⊢
    have hp := mem.inv.proc
    obtain ⟨hb, ho⟩ := lay_bytes (b' := emitMovqXmmFromGpr c x rdx) offs ptid hw wf
      (bs := movqXmmFromGprBytes (xreg x) rdx)
      (by rw [← xreg_of_lt hx]; exact emitMovqXmmFromGpr_bytes _ _ _ hx) rfl ext
    have hs := Is.of_state rel.1.1 hp.ac hp.shstk
    rw [at_.1] at hs
    obtain ⟨m5, s5, h5⟩ := a.of_execSteps (X64StoreFault.K.movqXmmFromGpr hs _ _ _
      (zellic_bytesAt_of_x64BytesAt_enc at_.2 hb) rfl) ms.2
    have hx5 : ∀ y, xmmLo m5.1 y = if y = xreg x then ms.1.cpu.gpr.get rdx else xmmLo ms.1 y := by
      intro y
      unfold xmmLo
      rw [h5.vec]
      by_cases e : y = xreg x
      · rw [ite_eq_left e, e]; exact X64StoreFault.vecSetXmmLo_self _ _ _
      · rw [ite_eq_right e, X64StoreFault.vecSetXmmLo_ne _ e]
    obtain ⟨hM, hR⟩ := scratch_kept mem rel h5.mem h5.pkru h5.tf h5.ac h5.df h5.shstk fun r _ => by rw [h5.gpr]
    exact ⟨_, m5, HL', s5, hM, hR, ⟨by rw [h5.rip, ho]; rfl, loadedX64_of_same_mem_pkru at_.2 h5.mem h5.pkru⟩,
      by rw [h5.gpr]; exact keep, hacc HL' _ _ acc h5.gpr h5.mem h5.pkru,
      fun h => ⟨(vec h).1, fun y hy h1 => by rw [hx5, ite_eq_right (h1 h0)]; exact (vec h).2 y hy⟩,
      fun _ => by rw [hx5, ite_eq_left rfl, h5.gpr]⟩

/-! ## Call and access as one guest step -/

/-- What a lone access leaves: the invariant under the layout then in force, every register but the scratch
    ones and `rs`, layout and vector registers unless the host was called, and the saved copy of the pointer, which is `P`. -/
def LoneEff (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv) (HL : HostLayout) (L : X64Site) (top : Nat)
    (rs : List X64Reg) (x : UInt8) (vk : Prop) (P : HostLayout → BitVec 64 → Prop) : Effect := fun _ s st' t =>
  (∃ HL', MemInv ver cfg feat env HL' L top st' t ∧ (vk → HL' = HL) ∧ (x ≠ 0 → P HL' (xmmLo t (xreg x)))) ∧ Keep ([rax, rcx, rdx] ++ rs) s.cpu.gpr t.cpu.gpr ∧
  (vk → VecKept x s t) ∧ (x ≠ 0 → xmmLo t (xreg x) = t.cpu.gpr.get rdx)

/-- **A refused lone access.** The guest halts with an access violation; the host is on the stub's fault
    path at image offset `F`, with the block refund already returned, the address in `rdx` and the packed
    fault pc in `rcx`. -/
def LoneTrap (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys) (cfg : AgaveConfig) (L : X64Site) (top : Nat) (img : ByteArray)
    (ir : PackedIrProg) (st : PackedIrState) (ms : X64Arch.MachineState) (g : HostSide) (vm' : VmState)
    (pk : BitVec 64) (F : Nat) : Prop :=
  ∃ (mt : X64Arch.MachineState) (k : Nat), stepPackedIr ir sys st = .halt .accessViolation vm' ∧
    StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧ (∃ HL', MemInv ver cfg a.profile.feat env HL' L top st mt.1) ∧
    X64Boundary mt.1 st 1 ∧
    X64At a.profile.feat env.code.base img (F + (alu64ri32 .add rsp 8).length) mt.1 ∧ mt.1.cpu.gpr.get rcx = pk

/-- **A lone access**, for any access: `access` is the slot behind the call, `bad` the guest's halt. -/
theorem lone_slot {gd : WindowGuardPlan} {pc refund tid miss fault helper epi : UInt32} {x : UInt8} {off' : Nat}
    {Acc : Access} {NoAcc vk : Prop} {Q : HostLayout → GuestMem → UInt64 → BitVec 64 → State → Prop} {va : UInt64}
    {rs : List X64Reg} {vmF : VmState} {P : HostLayout → BitVec 64 → Prop} (hx : x.toNat < 16) (hrs : rdx ∉ rs)
    (hr : gd.baseReg.toNat < 11) (hbd : va = st.vm.getReg gd.baseReg + sextInt64 gd.minOff.toInt)
    (hp : pc < 0x400000) (hc : refund < 1024)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (refund.toNat + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (ext : X64Ext (saveBuf (loneSite b gd pc refund tid) x) cb)
    (himg : (finalizeX64CodeBuf cb offs ptid).1.size ≤ env.code.len)
    (hsz : (finalizeX64CodeBuf cb offs ptid).1.size < 2 ^ 31)
    (hle : (loneSite b gd pc refund tid).bytes.size ≤ bs.bytes.size)
    (hB : LoneBound cb bs offs ptid tid miss fault helper epi gd.writable gd.span) (h0 : 0 < gd.span.toNat)
    (hH : HelperAt a H cfg (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs offs[helper.toNat]!.toNat)
      gd.span.toNat vk Q)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hwin : ∀ (t : State), MemInv ver cfg a.profile.feat env HL L top st t →
      WinPtr HL st.vm.mem va.toNat gd.span.toNat gd.writable (t.cpu.gpr.get rdx) → Acc HL t)
    (hq : ∀ (HL' : HostLayout) (u t : State), Q HL' st.vm.mem va (t.cpu.gpr.get rdx) u → t.cpu.gpr.get rdx ≠ 0 →
      t.proc.mm.mem = u.proc.mm.mem → t.cpu.pkru = u.cpu.pkru → Acc HL' t)
    (hno : ∀ (HL' : HostLayout) (u : State), Q HL' st.vm.mem va 0 u → NoAcc)
    (hP : ∀ (HL' : HostLayout) (t : State), Acc HL' t → P HL' (t.cpu.gpr.get rdx))
    (hacc : ∀ (HL' : HostLayout) (t u : State), Acc HL' t → u.cpu.gpr = t.cpu.gpr → u.proc.mm.mem = t.proc.mm.mem →
      u.cpu.pkru = t.cpu.pkru → Acc HL' u)
    (access : ∀ (HL' : HostLayout) (m2 : X64Arch.MachineState), MemInv ver cfg a.profile.feat env HL' L top st m2.1 →
      X64Boundary m2.1 st (refund.toNat + 1) →
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
        (x64RemapOff cb offs (saveBuf (loneSite b gd pc refund tid) x).bytes.size) m2.1 → Acc HL' m2.1 →
      SlotStep a (MemEff ver cfg a.profile.feat env HL' L top rs) env.code.base (finalizeX64CodeBuf cb offs ptid).1
        ir sys st m2 refund.toNat (st.vm.pc + 1) off')
    (bad : NoAcc → stepPackedIr ir sys st = .halt .accessViolation vmF) :
    OSlotStep a H (LoneEff ver cfg a.profile.feat env HL L top rs x vk P) (finalizeX64CodeBuf cb offs ptid).1 ir st ms g
        refund.toNat (st.vm.pc + 1) off' ∨
    LoneTrap a H cfg L top (finalizeX64CodeBuf cb offs ptid).1 ir st ms g vmF (loneArg pc refund)
      (x64RemapOff cb offs offs[fault.toNat]!.toNat) := by
  have g1 : X64DriverWalk.Grew b (loneSite b gd pc refund tid) := by unfold loneSite; infer_instance
  have g2 : X64DriverWalk.Grew (loneSite b gd pc refund tid) (saveBuf (loneSite b gd pc refund tid) x) := by
    unfold saveBuf; split <;> infer_instance
  have hz := ext.bytes.1
  have h32 := wf.sizeLt
  have l1 := g1.le; have l2 := g2.le
  have w1 := (g1.ext (by omega) hw).2
  have y1 := (g2.ext (by omega) w1).1.trans ext
  have hin : x64RemapOff cb offs (loneSite b gd pc refund tid).bytes.size < (finalizeX64CodeBuf cb offs ptid).1.size :=
    Nat.lt_of_le_of_lt (X64DriverTotal.remap_mono wf offs (by rw [hB.tidAt]; exact hle) (valid_of_cursor w1 y1)) hB.tidIn
  obtain ⟨k1, m1, run1, hend⟩ := lone_site (g := g) (vk := vk) hr hbd hp hc hI hrel hw wf hsize y1 himg hsz hin hB h0 hH
    hat hwin hq hno
  rcases lone_saved hx hacc w1 wf ext hend with
    ⟨k2, m2, HL', run2, hM, hR, hA, hk, ha, hv, hsv⟩ | ⟨no, HL', hM, hR, hA, -, hpk⟩
  · left
    obtain ⟨st', mt, k3, s1, s2, s3, s4, s5, run3, s7, s8, e1, e2, e3⟩ := access HL' m2 hM hR hA ha
    refine ⟨st', mt, k1 + (k2 + k3), s1, s2, s3, s4, s5,
      run1.trans (X64Arch.stepN_oracle_of_machine a H g (run2.trans run3)), s7, s8, ⟨HL', e1, fun h => (hv h).1, fun h => ?_⟩, fun r hr => ?_,
      fun h y h1 h2 => ?_, fun h => ?_⟩
    · rw [show xmmLo mt.1 (xreg x) = xmmLo m2.1 (xreg x) by unfold xmmLo; rw [e3], hsv h]; exact hP HL' _ ha
    · rw [List.mem_append, not_or] at hr
      exact (e2 r hr.2).trans (hk r hr.1)
    · exact (by unfold xmmLo; rw [e3] : xmmLo mt.1 y = xmmLo m2.1 y).trans ((hv h).2 y h1 h2)
    · exact (by unfold xmmLo; rw [e3] : xmmLo mt.1 (xreg x) = xmmLo m2.1 (xreg x)).trans
        ((hsv h).trans (e2 rdx hrs).symm)
  · exact .inr ⟨m1, k1, bad no, run1, ⟨HL', hM⟩, hR, hA, hpk⟩

/-! ## The three accesses -/

/-- The guard of a lone access of `w` bytes at `r[base] + off`. -/
structure LoneGuard (gd : WindowGuardPlan) (w : MemWidth) (base : Sbpf.Reg) (off : Int16) (wr : Bool) : Prop where
  base : gd.baseReg = base
  min  : gd.minOff = Int32.ofInt off.toInt
  span : gd.span = w.bytes.toUInt32
  wr   : gd.writable = wr

theorem width32 (w : MemWidth) : w.bytes.toUInt32.toNat = w.bytes.toNat := by cases w <;> rfl

/-- What the call site, the stub and the image have to satisfy. -/
structure LoneAt (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys) (ir : PackedIrProg) (b bs cb : CodeBuf) (offs : Array UInt32)
    (ptid : UInt32) (gd : WindowGuardPlan) (pc refund tid miss fault helper epi : UInt32) (x : UInt8) : Prop where
  wf    : CodeBufFixupsWf b
  cbWf  : X64RelaxFixupsWf cb
  buf   : cb.bytes.size < 2 ^ 31
  len   : (finalizeX64CodeBuf cb offs ptid).1.size ≤ env.code.len
  size  : (finalizeX64CodeBuf cb offs ptid).1.size < 2 ^ 31
  front : (loneSite b gd pc refund tid).bytes.size ≤ bs.bytes.size
  stub  : LoneBound cb bs offs ptid tid miss fault helper epi gd.writable gd.span
  save  : x.toNat < 16
  pc    : pc < 0x400000
  ref   : refund < 1024
  gaps  : ir.cfg.enableStackFrameGaps = false

section Slots

variable {w : MemWidth} {base : Sbpf.Reg} {off : Int16} {gd : WindowGuardPlan}
  {pc refund tid miss fault helper epi : UInt32} {x : UInt8}

theorem disp_zero : (Int32.ofInt ((0 : UInt16).toNat : Int)).toBitVec.signExtend 64 = 0#64 := by decide

theorem minOff_eq (off : Int16) : sextInt64 (Int32.ofInt off.toInt).toInt = sextInt64 off.toInt := by
  have h1 := off.toInt_lt
  have h2 := off.le_toInt
  rw [Int32.toInt_ofInt_of_le (by omega) (by omega)]

/-- **A lone load.** -/
theorem sim_loneLoad {d : Fin 10} (hbase : base.toNat < 11) (G : LoneGuard gd w base off false)
    (P : LoneAt a H ir b bs cb offs ptid gd pc refund tid miss fault helper epi x)
    (hT : LoadsAt a H ir.cfg (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs offs[helper.toNat]!.toNat))
    (hop : ir.getSlot st.vm.pc = .fastWinLoad 0 w d.val.toUInt8 base off 0) (hv : PackedIrStateValid st)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hI : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (refund.toNat + 1))
    (ext : X64Ext (emitX64FastWinLoad (saveBuf (loneSite b gd pc refund tid) x) 0 w d.val.toUInt8 0) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    OSlotStep a H (LoneEff ver ir.cfg a.profile.feat env HL L top [hostReg d] x True
          fun HL' p => WinPtr HL' st.vm.mem (st.vm.getReg base + sextInt64 off.toInt).toNat w.bytes.toNat false p)
        (finalizeX64CodeBuf cb offs ptid).1 ir st ms g refund.toNat (st.vm.pc + 1)
        (x64RemapOff cb offs (emitX64FastWinLoad (saveBuf (loneSite b gd pc refund tid) x) 0 w d.val.toUInt8 0).bytes.size) ∨
    LoneTrap a H ir.cfg L top (finalizeX64CodeBuf cb offs ptid).1 ir st ms g
      (loadFaultVm ir.cfg { st.vm with cu := st.vm.cu - 1 } w (st.vm.getReg base + sextInt64 off.toInt))
      (loneArg pc refund) (x64RemapOff cb offs offs[fault.toNat]!.toNat) := by
  have hbytes : (emitX64FastWinLoad (saveBuf (loneSite b gd pc refund tid) x) 0 w d.val.toUInt8 0).bytes =
      CodeBuf.pushBytes (saveBuf (loneSite b gd pc refund tid) x).bytes ((memLoadWidth w (hostReg d) rdx
        (Int32.ofInt ((0 : UInt16).toNat : Int))).map byteToU8) := by
    unfold emitX64FastWinLoad
    simp only [fin10_lt10 d, ↓reduceIte, hostRegOf_fin10]
    exact emitMemLoadWidth_bytes _ _ _ _ _
  have hfix : (emitX64FastWinLoad (saveBuf (loneSite b gd pc refund tid) x) 0 w d.val.toUInt8 0).fixups =
      (saveBuf (loneSite b gd pc refund tid) x).fixups := by
    unfold emitX64FastWinLoad
    simp only [fin10_lt10 d, ↓reduceIte]
    cases w <;> rfl
  have gW : X64DriverWalk.Grew (saveBuf (loneSite b gd pc refund tid) x)
      (emitX64FastWinLoad (saveBuf (loneSite b gd pc refund tid) x) 0 w d.val.toUInt8 0) := inferInstance
  have gS : X64DriverWalk.Grew b (saveBuf (loneSite b gd pc refund tid) x) := by
    unfold saveBuf loneSite; split <;> infer_instance
  have hz := ext.bytes.1
  have h32 := P.cbWf.sizeLt
  have l := gW.le
  have wS := (gS.ext (by omega) P.wf).2
  have yS := (gW.ext (by omega) wS).1.trans ext
  have hs : gd.span.toNat = w.bytes.toNat := by rw [G.span, width32]
  have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
  refine lone_slot (vk := True) (Acc := LoadAcc ir.cfg a.profile.feat st.vm.mem w (st.vm.getReg base + sextInt64 off.toInt))
    (NoAcc := st.vm.mem.loadWithCfg ir.cfg w (st.vm.getReg base + sextInt64 off.toInt) = none)
    P.save (by simp only [List.mem_singleton]; exact fun e => hostReg_ne_rdx d e.symm)
    (by rw [G.base]; exact hbase) (by rw [G.base, G.min, minOff_eq]) P.pc P.ref hI hrel P.wf P.cbWf P.buf yS P.len P.size P.front
    P.stub (by omega) (by rw [hs]; exact helper_load hT w) hat
    (fun t hM h => loadAcc_of_win P.gaps (Nat.le_of_eq hs.symm) hM h) (fun HL' u t q ne hm hp => loadAcc_of_helper q ne hm hp)
    (fun HL' u q => load_refused q) (fun _ _ h => h.1) ?_ ?_ (guest_winLoad_fault hcu hpc hcold hop P.gaps hv)
  · rintro HL' t u ⟨h0, v, h1, h2, h3⟩ hg hm hp
    refine ⟨by rw [hg]; exact h0, v, h1, ?_, by rw [hg, hm]; exact h3⟩
    rw [hg]
    exact spanPerm_frame hp (fun _ _ _ _ => by rw [hm]) h2
  · rintro HL' m2 hM hR hA ⟨-, v, h1, h2, h3⟩
    obtain ⟨hem, hoff⟩ := emittedAt_final offs ptid wS hfix (by rw [hbytes, CodeBuf.pushBytes_size]; omega) ext P.cbWf
    obtain ⟨hc, hsz⟩ := hem.to_bytesAt hA.2 hbytes
    rw [hoff, hsz]
    exact slot_load (sp := ⟨m2.1.cpu.gpr.get rdx, w.bytes.toNat⟩) (o := 0) hM hR hA hc h2 (Nat.le_of_eq (Nat.zero_add _))
      (show m2.1.cpu.gpr.get rdx + _ = _ by rw [addr_add_zero, disp_zero]; exact BitVec.add_zero _)
      (by rw [addr_add_zero]; exact h3)
      (guest_fastWinLoad hcu hpc hcold hop P.gaps hv h1)

/-- A store through `rdx`, with the emitter and its slot theorem as parameters. -/
theorem sim_loneStore {v : UInt64} {out : CodeBuf → CodeBuf} (hbase : base.toNat < 11) (G : LoneGuard gd w base off true)
    (P : LoneAt a H ir b bs cb offs ptid gd pc refund tid miss fault helper epi x)
    (hT : StoresAt a H ir.cfg (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs offs[helper.toNat]!.toNat))
    (gW : ∀ b, X64DriverWalk.Grew b (out b))
    (hI : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (refund.toNat + 1))
    (ext : X64Ext (out (saveBuf (loneSite b gd pc refund tid) x)) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (access : ∀ (HL' : HostLayout) (m2 : X64Arch.MachineState) (m' : GuestMem) (sp : HostSpan) (o : Nat),
      MemInv ver ir.cfg a.profile.feat env HL' L top st m2.1 → X64Boundary m2.1 st (refund.toNat + 1) →
      CodeBufFixupsWf (saveBuf (loneSite b gd pc refund tid) x) →
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
        (x64RemapOff cb offs (saveBuf (loneSite b gd pc refund tid) x).bytes.size) m2.1 →
      st.vm.mem.storeWithCfg ir.cfg w (st.vm.getReg base + sextInt64 off.toInt) v = some m' →
      m2.1.cpu.gpr.get rdx + (Int32.ofInt ((0 : UInt16).toNat : Int)).toBitVec.signExtend 64 = Addr.add sp.base o →
      StoreSite ver a.profile.feat env HL' st.vm.mem m' sp o w v m2.1 →
      SlotStep a (MemEff ver ir.cfg a.profile.feat env HL' L top [rax]) env.code.base
        (finalizeX64CodeBuf cb offs ptid).1 ir sys st m2 refund.toNat (st.vm.pc + 1)
        (x64RemapOff cb offs (out (saveBuf (loneSite b gd pc refund tid) x)).bytes.size))
    (bad : st.vm.mem.storeWithCfg ir.cfg w (st.vm.getReg base + sextInt64 off.toInt) v = none →
      stepPackedIr ir sys st = .halt .accessViolation (storeFaultVm ir.cfg { st.vm with cu := st.vm.cu - 1 } w
        (st.vm.getReg base + sextInt64 off.toInt))) :
    OSlotStep a H (LoneEff ver ir.cfg a.profile.feat env HL L top [rax] x False
          fun HL' p => WinPtr HL' st.vm.mem (st.vm.getReg base + sextInt64 off.toInt).toNat w.bytes.toNat true p)
        (finalizeX64CodeBuf cb offs ptid).1 ir st ms g refund.toNat (st.vm.pc + 1)
        (x64RemapOff cb offs (out (saveBuf (loneSite b gd pc refund tid) x)).bytes.size) ∨
    LoneTrap a H ir.cfg L top (finalizeX64CodeBuf cb offs ptid).1 ir st ms g
      (storeFaultVm ir.cfg { st.vm with cu := st.vm.cu - 1 } w (st.vm.getReg base + sextInt64 off.toInt))
      (loneArg pc refund) (x64RemapOff cb offs offs[fault.toNat]!.toNat) := by
  have gS : X64DriverWalk.Grew b (saveBuf (loneSite b gd pc refund tid) x) := by
    unfold saveBuf loneSite; split <;> infer_instance
  have hz := ext.bytes.1
  have h32 := P.cbWf.sizeLt
  have l := (gW (saveBuf (loneSite b gd pc refund tid) x)).le
  have wS := (gS.ext (by omega) P.wf).2
  have yS := ((gW _).ext (by omega) wS).1.trans ext
  have hs : gd.span.toNat = w.bytes.toNat := by rw [G.span, width32]
  have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
  refine lone_slot (vk := False)
    (Acc := StoreAcc ver ir.cfg a.profile.feat env st.vm.mem w (st.vm.getReg base + sextInt64 off.toInt) v)
    (NoAcc := st.vm.mem.storeWithCfg ir.cfg w (st.vm.getReg base + sextInt64 off.toInt) v = none)
    P.save (by decide)
    (by rw [G.base]; exact hbase) (by rw [G.base, G.min, minOff_eq]) P.pc P.ref hI hrel P.wf P.cbWf P.buf yS P.len P.size P.front
    P.stub (by omega) (by rw [hs]; exact helper_store hT w v) hat
    (fun t hM h => by rw [G.wr] at h; exact storeAcc_of_win P.gaps (Nat.le_of_eq hs.symm) hM h)
    (fun HL' u t q ne hm hp => storeAcc_of_helper q ne hm hp)
    (fun HL' u q => store_refused q) (fun _ _ h => h.1) ?_ ?_ bad
  · rintro HL' t u ⟨h0, m', sp, o, h1, h2, S⟩ hg hm hp
    exact ⟨by rw [hg]; exact h0, m', sp, o, h1, by rw [hg]; exact h2, { S with
      perm := spanPerm_frame hp (fun _ _ _ _ => by rw [hm]) S.perm
      done := fun s'' k1 k2 => S.done s'' (by rw [← hm]; exact k1) (k2.trans hp) }⟩
  · rintro HL' m2 hM hR hA ⟨-, m', sp, o, h1, h2, S⟩
    exact access HL' m2 m' sp o hM hR wS hA h1 (by rw [disp_zero, h2]; exact BitVec.add_zero _) S

/-- **A lone store of a register.** -/
theorem sim_loneStoreReg {r : Sbpf.Reg} (hreg : r.toNat < 11) (hbase : base.toNat < 11)
    (G : LoneGuard gd w base off true)
    (P : LoneAt a H ir b bs cb offs ptid gd pc refund tid miss fault helper epi x)
    (hT : StoresAt a H ir.cfg (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs offs[helper.toNat]!.toNat))
    (hop : ir.getSlot st.vm.pc = .fastWinStoreReg 0 w base r off 0) (hv : PackedIrStateValid st)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hI : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (refund.toNat + 1))
    (ext : X64Ext (emitX64FastWinStoreReg (saveBuf (loneSite b gd pc refund tid) x) 0 w r 0) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    OSlotStep a H (LoneEff ver ir.cfg a.profile.feat env HL L top [rax] x False
          fun HL' p => WinPtr HL' st.vm.mem (st.vm.getReg base + sextInt64 off.toInt).toNat w.bytes.toNat true p)
        (finalizeX64CodeBuf cb offs ptid).1 ir st ms g refund.toNat (st.vm.pc + 1)
        (x64RemapOff cb offs (emitX64FastWinStoreReg (saveBuf (loneSite b gd pc refund tid) x) 0 w r 0).bytes.size) ∨
    LoneTrap a H ir.cfg L top (finalizeX64CodeBuf cb offs ptid).1 ir st ms g
      (storeFaultVm ir.cfg { st.vm with cu := st.vm.cu - 1 } w (st.vm.getReg base + sextInt64 off.toInt))
      (loneArg pc refund) (x64RemapOff cb offs offs[fault.toNat]!.toNat) :=
  sim_loneStore (out := fun b => emitX64FastWinStoreReg b 0 w r 0) hbase G P hT (fun _ => inferInstance) hI hrel ext hat
    (fun _ _ _ _ _ hM hR hwb hA hs he S => slot_storeReg hreg hM hR hwb P.cbWf P.len ext hA S (by decide) he
      (guest_fastWinStoreReg hcu hpc hcold hop P.gaps hv hs))
    (guest_winStoreReg_fault hcu hpc hcold hop P.gaps hv)

/-- **A lone store of an immediate.** -/
theorem sim_loneStoreImm {imm : Int32} (hbase : base.toNat < 11) (G : LoneGuard gd w base off true)
    (P : LoneAt a H ir b bs cb offs ptid gd pc refund tid miss fault helper epi x)
    (hT : StoresAt a H ir.cfg (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs offs[helper.toNat]!.toNat))
    (hop : ir.getSlot st.vm.pc = .fastWinStoreImm 0 w base off 0 imm) (hv : PackedIrStateValid st)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hI : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (refund.toNat + 1))
    (ext : X64Ext (emitX64FastWinStoreImm (saveBuf (loneSite b gd pc refund tid) x) 0 w 0 imm) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    OSlotStep a H (LoneEff ver ir.cfg a.profile.feat env HL L top [rax] x False
          fun HL' p => WinPtr HL' st.vm.mem (st.vm.getReg base + sextInt64 off.toInt).toNat w.bytes.toNat true p)
        (finalizeX64CodeBuf cb offs ptid).1 ir st ms g refund.toNat (st.vm.pc + 1)
        (x64RemapOff cb offs (emitX64FastWinStoreImm (saveBuf (loneSite b gd pc refund tid) x) 0 w 0 imm).bytes.size) ∨
    LoneTrap a H ir.cfg L top (finalizeX64CodeBuf cb offs ptid).1 ir st ms g
      (storeFaultVm ir.cfg { st.vm with cu := st.vm.cu - 1 } w (st.vm.getReg base + sextInt64 off.toInt))
      (loneArg pc refund) (x64RemapOff cb offs offs[fault.toNat]!.toNat) :=
  sim_loneStore (out := fun b => emitX64FastWinStoreImm b 0 w 0 imm) hbase G P hT (fun _ => inferInstance) hI hrel ext hat
    (fun _ m2 _ _ _ hM hR hwb hA hs he S => by
      rw [emitX64FastWinStoreImm_eq] at ext ⊢
      exact slot_storeImm hM hR hwb P.cbWf P.len ext hA S (by decide) he
        (guest_fastWinStoreImm hcu hpc hcold hop P.gaps hv hs))
    (guest_winStoreImm_fault hcu hpc hcold hop P.gaps hv)

end Slots

#trjitt_verify_axioms lone_call
#trjitt_verify_axioms lone_site
#trjitt_verify_axioms lone_saved
#trjitt_verify_axioms lone_slot
#trjitt_verify_axioms sim_loneLoad
#trjitt_verify_axioms sim_loneStoreReg
#trjitt_verify_axioms sim_loneStoreImm

end Trjitt.Backend.X64SingletonSim
