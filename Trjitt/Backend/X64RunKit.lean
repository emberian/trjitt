import Trjitt.Backend.X64OpSimAlu32

/-!
# Runs of emitted bytes, and the effect of a slot on the window registers

`Run` is a number of host steps from a slot's first byte to an image offset with known general
registers; `Run.seq`, `Run.cmpJcc` and `Run.reload` extend one along the pieces of a slot, and
the `lay_*` lemmas locate those pieces in the relaxed image. `slot_of_run` and `trap_of_run`
turn a run into the slot step and the trap step.

`WinsKept` is `Quiet` plus what a slice needs to keep its two window pointers across a slot.
`QuietWins` is the exact form a single emitter gives: each keeps its value unless the slot
clobbers it, and a clobbered one whose window is spilled is reloaded from its XMM mirror.

`SrcOk` and `src_run` are a source operand in `r0..r10` after `resolveGuestSrc`: the host
register of `r0..r9`, or a scratch register loaded from the frame header for `r10`.
-/

namespace Trjitt.Backend.X64RunKit

open ZellicX86
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64Adequacy (load64)
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.CfgTraceSim
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64OpSim
open Trjitt.Backend.X64OpSimMacro
open Trjitt.Backend.X64OpSimTrap
open Trjitt.Backend.X64OpSimAlu32
open Trjitt.Backend.Arm64OpSim (stepPackedIr_alu64Reg cu_refund_step)
open Trjitt.Backend.Arm64SliceSim (wrote charged stepPackedIr_hot guest_alu64Imm)

/-! ## Runs from a slot's first byte -/

/-- `k` host steps from `s0` reach image offset `off` with general registers `G`; memory,
    protection keys, vector state and the thread record are those of `s0`. -/
def Run (prof : Profile) (base : Addr) (s0 : State) (k off : Nat) (G : Gprs) : Prop :=
  ExecSteps prof k s0 (fun t => StateAt s0 t (base.add off) G)

section Runs

variable {prof : Profile} {base : Addr} {img : ByteArray} {s0 : State} {k off : Nat} {G : Gprs}

theorem Run.start (htf : s0.cpu.rflags.tf = false) (hrip : s0.cpu.rip = base.add off) :
    Run prof base s0 0 off s0.cpu.gpr := by
  refine ExecSteps.zero ?_
  constructor <;> first | rfl | exact htf | exact hrip

/-- Append one instruction sequence. -/
theorem Run.seq (h : Run prof base s0 k off G) (hload : CodeBuf.LoadedX64 prof.feat s0 base img)
    (is : List (RegInsn prof)) (hb : X64BytesAt img off ((RegInsn.bytes is).map byteToU8))
    (hpre : RegInsn.Pre is G) :
    Run prof base s0 (k + is.length) (off + (RegInsn.bytes is).length) (RegInsn.run is G) := by
  refine ExecSteps.trans h (fun s1 h1 => ?_)
  have hl1 := loadedX64_of_same_mem_pkru hload (by rw [h1.proc_eq]) h1.pkru_eq
  refine (RegInsn.exec is s1 h1.tf_false (by rw [h1.gprs_eq]; exact hpre)
    (by rw [h1.rip_eq]; exact zellic_bytesAt_of_x64BytesAt_enc hl1 hb)).mono (fun s2 h2 => ?_)
  have h3 := h1.trans h2
  rw [h1.rip_eq, addr_add_add, h1.gprs_eq] at h3
  exact h3

/-- One flag-setting instruction with bytes `bs` that writes no register and makes the x86
    condition `cc` equal `taken` when the registers are `G`. -/
def FlagInsn (prof : Profile) (bs : List Byte) (G : Gprs) (cc : X64Cond) (taken : Bool) : Prop :=
  ∀ s : State, s.cpu.rflags.tf = false → s.cpu.gpr = G → BytesAt prof.feat s s.cpu.rip bs →
    ExecSteps prof 1 s (fun s' => StateAtFlags s s' (s.cpu.rip.add bs.length) s.cpu.gpr
      (fun f => f.cond cc.code = taken))

/-- Append a flag-setting instruction and the conditional branch after it. -/
theorem Run.cmpJcc (h : Run prof base s0 k off G)
    (hload : CodeBuf.LoadedX64 prof.feat s0 base img) {bs : List Byte} {cc : X64Cond}
    {taken : Bool} {fall J : Nat} (hf : FlagInsn prof bs G cc taken)
    (hb : X64BytesAt img off (bs.map byteToU8))
    (hJ : X64RelaxedJccAt img cc (off + bs.length) fall J)
    (hcan : taken = true → J < img.size) (hfall : fall < 2 ^ 31) (hJlt : J < 2 ^ 31) :
    Run prof base s0 (k + (1 + 1)) (if taken then J else fall) G := by
  refine ExecSteps.trans h (fun s1 h1 => ?_)
  have hl1 := loadedX64_of_same_mem_pkru hload (by rw [h1.proc_eq]) h1.pkru_eq
  refine ExecSteps.trans (hf s1 h1.tf_false h1.gprs_eq
    (by rw [h1.rip_eq]; exact zellic_bytesAt_of_x64BytesAt_enc hl1 hb)) (fun s2 h2 => ?_)
  obtain ⟨h2, hfl⟩ := h2
  have h12 := h1.trans h2
  rw [h1.rip_eq, addr_add_add, h1.gprs_eq] at h12
  have hl2 := loadedX64_of_same_mem_pkru hload (by rw [h12.proc_eq]) h12.pkru_eq
  have hc : ({ s2.cpu.rflags with rf := false } : Rflags).cond cc.code = taken := by
    rw [rflags_cond_rf_false]
    exact hfl
  refine (jcc_either_rel8_or_rel32_spec prof s2 base img cc _ _ J hl2 h12.rip_eq h12.tf_false
    (fun hx => (hl2 J (hcan (hc.symm.trans hx))).1) hfall hJlt hJ).mono (fun s3 h3 => ?_)
  have h3' : StateAt s2 s3
      (if ({ s2.cpu.rflags with rf := false } : Rflags).cond cc.code then base.add J
       else base.add fall) s2.cpu.gpr := h3
  rw [hc, h12.gprs_eq] at h3'
  have h := h12.trans h3'
  cases taken <;> exact h

end Runs

/-! ## Pieces of a slot in the relaxed image -/

section Layout

variable {cb : CodeBuf} (offs : Array UInt32) (ptid : UInt32)

theorem ext_of_seq {prof : Profile} {b b' : CodeBuf} {is : List (RegInsn prof)}
    (h : Emits b b' is) (ext : X64Ext b' cb) : X64Ext b cb :=
  (X64Ext.of_pure (by rw [h.1]; exact CodeBuf.isPrefix_pushBytes _ _) h.2).trans ext

theorem wf_of_seq {prof : Profile} {b b' : CodeBuf} {is : List (RegInsn prof)}
    (h : Emits b b' is) (hw : CodeBufFixupsWf b) : CodeBufFixupsWf b' :=
  wf_of_ext_count hw (X64Ext.of_pure (by rw [h.1]; exact CodeBuf.isPrefix_pushBytes _ _) h.2)
    (by rw [h.2])

/-- A fixup-free piece sits verbatim at the remapped offset of its start. -/
theorem lay_bytes {b b' : CodeBuf} {bs : List Byte} (hw : CodeBufFixupsWf b)
    (wf : X64RelaxFixupsWf cb) (hb : b'.bytes = CodeBuf.pushBytes b.bytes (bs.map byteToU8))
    (hf : b'.fixups = b.fixups) (ext : X64Ext b' cb) :
    X64BytesAt (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs b.bytes.size)
      (bs.map byteToU8) ∧
    x64RemapOff cb offs b'.bytes.size = x64RemapOff cb offs b.bytes.size + bs.length := by
  have hsz : b'.bytes.size = b.bytes.size + bs.length := by
    rw [hb, CodeBuf.pushBytes_size, List.length_map]
  obtain ⟨hem, hoff⟩ := emittedAt_final offs ptid hw hf (by omega) ext wf
  obtain ⟨hsl, hlen⟩ := hem.to_sliceAt hb
  exact ⟨hsl, by rw [hoff, hlen]⟩

theorem ext_of_jcc {b : CodeBuf} {cc : X64Cond} {tid : UInt32} (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitJccFixup b cc tid) cb) :
    X64Ext b cb ∧ (CodeBufFixupsWf b → CodeBufFixupsWf (emitJccFixup b cc tid)) := by
  have hsz : (emitJccFixup b cc tid).bytes.size = b.bytes.size + 6 := by
    show (((b.emitU8 0x0F).emitU8 _).emitRel32Fixup tid fixupKindRel32).bytes.size = _
    rw [emitRel32Fixup_size]
    show ((b.bytes.push 0x0F).push _).size + 4 = _
    rw [ByteArray.size_push, ByteArray.size_push]
  have h32 := wf.sizeLt
  have hcb := ext.bytes.1
  let b1 : CodeBuf := (b.emitU8 0x0F).emitU8 (byteToU8 (BitVec.ofNat 8 (0x80 + cc.code)))
  have hb1 : b1.bytes.size = b.bytes.size + 2 := by
    show ((b.bytes.push 0x0F).push _).size = _
    rw [ByteArray.size_push, ByteArray.size_push]
  have hb1f : b1.fixups = b.fixups := rfl
  have hdef : emitJccFixup b cc tid = b1.emitRel32Fixup tid fixupKindRel32 := rfl
  constructor
  · refine X64Ext.trans (X64Ext.of_pushFixup
      (f := (b1.bytes.size.toUInt32, tid, fixupKindRel32)) ?_ ?_ ?_) ext
    · rw [hdef]
      exact ((CodeBuf.isPrefix_emitU8 b 0x0F).trans (CodeBuf.isPrefix_emitU8 _ _)).trans
        (CodeBuf.isPrefix_emitRel32Fixup b1 tid fixupKindRel32)
    · rw [hdef, emitRel32Fixup_fixups, hb1f]
    · rw [spanStart_fixed rfl]
      show _ ≤ b1.bytes.size.toUInt32.toNat
      rw [toUInt32_toNat_of_lt (by omega)]
      omega
  · intro hw
    have h1 : CodeBufFixupsWf b1 := (hw.emitU8 _).emitU8 _
    rw [hdef]
    exact h1.emitRel32Fixup tid fixupKindRel32 (by omega)

/-- A fixed-width conditional branch in the relaxed image: six bytes, its target the remapped
    offset bound to `tid`. -/
theorem lay_jcc {b : CodeBuf} {cc : X64Cond} {tid : UInt32} (hw : CodeBufFixupsWf b)
    (wf : X64RelaxFixupsWf cb) (ext : X64Ext (emitJccFixup b cc tid) cb)
    (htid : tid.toNat < offs.size) (hbound : offs[tid.toNat]!.toNat ≤ cb.bytes.size) :
    X64RelaxedJccAt (finalizeX64CodeBuf cb offs ptid).1 cc (x64RemapOff cb offs b.bytes.size)
      (x64RemapOff cb offs b.bytes.size + 6) (x64RemapOff cb offs offs[tid.toNat]!.toNat) ∧
    x64RemapOff cb offs (emitJccFixup b cc tid).bytes.size =
      x64RemapOff cb offs b.bytes.size + 6 := by
  obtain ⟨-, h2, -, h4⟩ := headJccTail_final offs ptid (hd := []) (tl := []) hw wf
    (bH := b) (bT := emitJccFixup b cc tid) rfl rfl rfl rfl ext htid hbound
  exact ⟨h2, h4⟩

end Layout

/-! ## The effect of a slot on the window registers -/

/-- `Quiet`, with the two window registers. `c0` says the slot clobbers `rdx` (window 0) and
    `c1` that it clobbers `rcx` (window 1). An unclobbered one keeps its value; a clobbered one
    whose window is spilled (`w0`, `w1`) ends holding the low quadword of its XMM mirror. -/
def QuietWins (feat : Features) (c0 c1 w0 w1 : Bool) : Effect := fun st s st' t =>
  Quiet feat st s st' t ∧
  (c0 = false → t.cpu.gpr.get x64Win0 = s.cpu.gpr.get x64Win0) ∧
  (c1 = false → t.cpu.gpr.get x64Win1 = s.cpu.gpr.get x64Win1) ∧
  (c0 = true → w0 = true → t.cpu.gpr.get x64Win0 = xmmLo t ⟨5, by decide⟩) ∧
  (c1 = true → w1 = true → t.cpu.gpr.get x64Win1 = xmmLo t ⟨6, by decide⟩)

theorem QuietWins.quiet {feat : Features} {c0 c1 w0 w1 : Bool} {st : PackedIrState} {s : State}
    {st' : PackedIrState} {t : State} (h : QuietWins feat c0 c1 w0 w1 st s st' t) :
    Quiet feat st s st' t := h.1

/-- `Quiet`, and what a slice needs to keep its window pointers across the slot. `o0` and `o1`
    bound the clobbers from above (`opClobbersWinRegs`): a window register outside the bound is
    unchanged. A spilled window (`w0`, `w1`) whose register equalled its XMM mirror before the
    slot equals it after. Larger bounds give a weaker effect. -/
def WinsKept (feat : Features) (o0 o1 w0 w1 : Bool) : Effect := fun st s st' t =>
  Quiet feat st s st' t ∧
  (o0 = false → t.cpu.gpr.get x64Win0 = s.cpu.gpr.get x64Win0) ∧
  (o1 = false → t.cpu.gpr.get x64Win1 = s.cpu.gpr.get x64Win1) ∧
  (w0 = true → s.cpu.gpr.get x64Win0 = xmmLo s ⟨5, by decide⟩ →
    t.cpu.gpr.get x64Win0 = xmmLo t ⟨5, by decide⟩) ∧
  (w1 = true → s.cpu.gpr.get x64Win1 = xmmLo s ⟨6, by decide⟩ →
    t.cpu.gpr.get x64Win1 = xmmLo t ⟨6, by decide⟩)

theorem WinsKept.quiet {feat : Features} {o0 o1 w0 w1 : Bool} {st : PackedIrState} {s : State}
    {st' : PackedIrState} {t : State} (h : WinsKept feat o0 o1 w0 w1 st s st' t) :
    Quiet feat st s st' t := h.1

theorem WinsKept.mono {feat : Features} {o0 o1 p0 p1 w0 w1 : Bool} {st : PackedIrState}
    {s : State} {st' : PackedIrState} {t : State} (h0 : o0 = true → p0 = true)
    (h1 : o1 = true → p1 = true) (h : WinsKept feat o0 o1 w0 w1 st s st' t) :
    WinsKept feat p0 p1 w0 w1 st s st' t := by
  refine ⟨h.1, fun hp => h.2.1 ?_, fun hp => h.2.2.1 ?_, h.2.2.2⟩
  · cases o0
    · rfl
    · rw [h0 rfl] at hp; cases hp
  · cases o1
    · rfl
    · rw [h1 rfl] at hp; cases hp

/-- Spilled window pointers survive a `QuietWins` slot. -/
theorem QuietWins.kept {feat : Features} {c0 c1 w0 w1 : Bool} {st : PackedIrState} {s : State}
    {st' : PackedIrState} {t : State} (h : QuietWins feat c0 c1 w0 w1 st s st' t) :
    WinsKept feat c0 c1 w0 w1 st s st' t := by
  have hv : ∀ x, xmmLo t x = xmmLo s x := fun x => by unfold xmmLo; rw [h.1.vec]
  refine ⟨h.1, h.2.1, h.2.2.1, fun hw hs => ?_, fun hw hs => ?_⟩
  · cases hc : c0
    · rw [h.2.1 hc, hs, hv]
    · exact h.2.2.2.1 hc hw
  · cases hc : c1
    · rw [h.2.2.1 hc, hs, hv]
    · exact h.2.2.2.2 hc hw

/-- The registers a slot with these clobber bits may write: the destination, `rax`, the
    clobbered window registers and the flags. -/
def footprint (d : Fin 10) (c0 c1 : Bool) : UInt32 :=
  FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit 0 |||
    (if c0 then FrameSpec.regBit 2 else 0) ||| (if c1 then FrameSpec.regBit 1 else 0) ||| flagsBit)

theorem footprint_hot : ∀ (d : Fin 10) (c0 c1 : Bool),
    ((footprint d c0 c1 &&& hotMask) == footprint d c0 c1) = true := by decide

theorem footprint_cu : ∀ (d : Fin 10) (c0 c1 : Bool),
    ((footprint d c0 c1 &&& FrameSpec.regBit x64Cu.val) == 0) = true := by decide

theorem footprint_win0 : ∀ (d : Fin 10) (c1 : Bool),
    ((footprint d false c1 &&& FrameSpec.regBit x64Win0.val) == 0) = true := by decide

theorem footprint_win1 : ∀ (d : Fin 10) (c0 : Bool),
    ((footprint d c0 false &&& FrameSpec.regBit x64Win1.val) == 0) = true := by decide

theorem footprint_other : ∀ (d : Fin 10) (c0 c1 : Bool) (j : Fin 10), j ≠ d →
    ((footprint d c0 c1 &&& FrameSpec.regBit (hostReg j).val) == 0) = true := by decide

theorem fp_dst : ∀ (d : Fin 10) (c0 c1 : Bool), ((FrameSpec.regBit (hostReg d).val &&&
    footprint d c0 c1) == FrameSpec.regBit (hostReg d).val) = true := by decide

theorem fp_rax : ∀ (d : Fin 10) (c0 c1 : Bool), ((FrameSpec.regBit rax.val &&&
    footprint d c0 c1) == FrameSpec.regBit rax.val) = true := by decide

theorem fp_rdx : ∀ (d : Fin 10) (c1 : Bool), ((FrameSpec.regBit rdx.val &&&
    footprint d true c1) == FrameSpec.regBit rdx.val) = true := by decide

theorem fp_rcx : ∀ (d : Fin 10) (c0 : Bool), ((FrameSpec.regBit rcx.val &&&
    footprint d c0 true) == FrameSpec.regBit rcx.val) = true := by decide

theorem fp_rax_rdx : ∀ (d : Fin 10) (c1 : Bool),
    (((FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val) &&& footprint d true c1) ==
      (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val)) = true := by decide

theorem footprint_ne_win0 : ∀ (d : Fin 10) (c1 : Bool) (r : X64Reg),
    ((footprint d true c1 &&& FrameSpec.regBit r.val) == 0) = true → x64Win0 ≠ r := by decide

theorem footprint_ne_win1 : ∀ (d : Fin 10) (c0 : Bool) (r : X64Reg),
    ((footprint d c0 true &&& FrameSpec.regBit r.val) == 0) = true → x64Win1 ≠ r := by decide

theorem footprint_ne_rax : ∀ (d : Fin 10) (c0 c1 : Bool) (r : X64Reg),
    ((footprint d c0 c1 &&& FrameSpec.regBit r.val) == 0) = true → r ≠ rax := by decide

theorem footprint_fl : ∀ (d : Fin 10) (c0 c1 : Bool),
    ((footprint d c0 c1 &&& flagsBit) == 0) = false := by decide

/-- The reload the emitter appends: `movq rdx, xmm5` when `r0`, `movq rcx, xmm6` when `r1`. -/
def reloadBytes (r0 r1 : Bool) : List Byte :=
  (if r0 then movqGprFromXmmBytes x64Win0 ⟨5, by decide⟩ else []) ++
    (if r1 then movqGprFromXmmBytes x64Win1 ⟨6, by decide⟩ else [])

theorem reloadWindows_emits (b : CodeBuf) (c0 c1 w0 w1 : Bool) :
    (reloadWindows b c0 c1 w0 w1).bytes =
      CodeBuf.pushBytes b.bytes ((reloadBytes (c0 && w0) (c1 && w1)).map byteToU8) ∧
    (reloadWindows b c0 c1 w0 w1).fixups = b.fixups := by
  have h5 := fun b' : CodeBuf => emitMovqGprFromXmm_bytes b' x64Win0 5 (by decide)
  have h6 := fun b' : CodeBuf => emitMovqGprFromXmm_bytes b' x64Win1 6 (by decide)
  unfold reloadWindows reloadBytes
  cases (c0 && w0) <;> cases (c1 && w1) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
  · exact ⟨rfl, trivial⟩
  · exact ⟨h6 b, rfl⟩
  · exact ⟨h5 b, rfl⟩
  · refine ⟨?_, rfl⟩
    rw [h6, h5, List.map_append, CodeBuf.pushBytes_append]
    rfl

theorem movq_stateAt {prof : Profile} {s : State} {win : X64Reg} {x : Fin 16}
    (htf : s.cpu.rflags.tf = false)
    (hb : BytesAt prof.feat s s.cpu.rip (movqGprFromXmmBytes win x)) :
    ExecSteps prof 1 s (fun t =>
      StateAt s t (s.cpu.rip.add 5) (s.cpu.gpr.set win (xmmLo s x))) := by
  refine (step_movqGprFromXmm prof s win x htf hb).mono (fun t ht => ?_)
  subst ht
  constructor <;> first | rfl | exact htf

/-- The registers after the reload. -/
def reloadGprs (s : State) (r0 r1 : Bool) (G : Gprs) : Gprs :=
  let G := if r0 then G.set x64Win0 (xmmLo s ⟨5, by decide⟩) else G
  if r1 then G.set x64Win1 (xmmLo s ⟨6, by decide⟩) else G

theorem Run.reload {prof : Profile} {base : Addr} {img : ByteArray} {s0 : State} {k off : Nat}
    {G : Gprs} (h : Run prof base s0 k off G)
    (hload : CodeBuf.LoadedX64 prof.feat s0 base img) (r0 r1 : Bool)
    (hb : X64BytesAt img off ((reloadBytes r0 r1).map byteToU8)) :
    ∃ k', Run prof base s0 k' (off + (reloadBytes r0 r1).length) (reloadGprs s0 r0 r1 G) := by
  have one : ∀ {k off : Nat} {G : Gprs} (win : X64Reg) (x : Fin 16),
      Run prof base s0 k off G →
      X64BytesAt img off ((movqGprFromXmmBytes win x).map byteToU8) →
      Run prof base s0 (k + 1) (off + 5) (G.set win (xmmLo s0 x)) := by
    intro k off G win x h hb
    refine ExecSteps.trans h (fun s1 h1 => ?_)
    have hl1 := loadedX64_of_same_mem_pkru hload (by rw [h1.proc_eq]) h1.pkru_eq
    refine (movq_stateAt h1.tf_false
      (by rw [h1.rip_eq]; exact zellic_bytesAt_of_x64BytesAt_enc hl1 hb)).mono (fun s2 h2 => ?_)
    have h3 := h1.trans h2
    have hx : xmmLo s1 x = xmmLo s0 x := by unfold xmmLo; rw [h1.vec_eq]
    rw [h1.rip_eq, addr_add_add, h1.gprs_eq, hx] at h3
    exact h3
  unfold reloadBytes at hb
  rw [List.map_append, x64BytesAt_append_iff] at hb
  obtain ⟨hb0, hb1⟩ := hb
  cases r0 <;> cases r1 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.length_nil, Nat.add_zero]
      at hb0 hb1
  · exact ⟨k, h⟩
  · exact ⟨_, one _ _ h hb1⟩
  · exact ⟨_, one _ _ h hb0⟩
  · exact ⟨_, one _ _ (one _ _ h hb0) hb1⟩

/-- **A slot step from a run of its bytes.** The run ends at `off1` with registers `G` that
    agree with the start outside `footprint d c0 c1` and hold the guest's result in the
    destination; the window reload follows. -/
theorem slot_of_run (a : X64Arch) {base : Addr} {img : ByteArray} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState} {n : Int} {next k off1 : Nat}
    {G : Gprs} {d : Fin 10} {v : UInt64} (c0 c1 w0 w1 : Bool)
    (hrel : X64Boundary ms.1 st (n + 1))
    (guest : stepPackedIr ir sys st = .cont (wrote st d.val.toUInt8 v next))
    (hload : CodeBuf.LoadedX64 a.profile.feat ms.1 base img)
    (hrun : Run a.profile base ms.1 k off1 G)
    (hkeep : ∀ r : X64Reg, ((footprint d c0 c1 &&& FrameSpec.regBit r.val) == 0) = true →
      G.get r = ms.1.cpu.gpr.get r)
    (hval : G.get (hostReg d) = v.toBitVec)
    (hb : X64BytesAt img off1 ((reloadBytes (c0 && w0) (c1 && w1)).map byteToU8)) :
    SlotStep a (QuietWins a.profile.feat c0 c1 w0 w1) base img ir sys st ms n next
      (off1 + (reloadBytes (c0 && w0) (c1 && w1)).length) := by
  obtain ⟨k', hrun'⟩ := hrun.reload hload _ _ hb
  obtain ⟨mt, hstep, hst⟩ := a.of_execSteps hrun' ms.2
  generalize hG' : reloadGprs ms.1 (c0 && w0) (c1 && w1) G = G' at hst
  have hkeep' : ∀ r : X64Reg, ((footprint d c0 c1 &&& FrameSpec.regBit r.val) == 0) = true →
      G'.get r = ms.1.cpu.gpr.get r := by
    intro r hr
    have h0 : (c0 && w0) = true → x64Win0 ≠ r := by
      intro hc
      cases c0
      · cases hc
      · exact footprint_ne_win0 d c1 r hr
    have h1 : (c1 && w1) = true → x64Win1 ≠ r := by
      intro hc
      cases c1
      · cases hc
      · exact footprint_ne_win1 d c0 r hr
    rw [← hG', ← hkeep r hr]
    unfold reloadGprs
    cases hc0 : (c0 && w0) <;> cases hc1 : (c1 && w1) <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [gprs_get_set_ne _ (h1 hc1)]
    · rw [gprs_get_set_ne _ (h0 hc0)]
    · rw [gprs_get_set_ne _ (h1 hc1), gprs_get_set_ne _ (h0 hc0)]
  have hval' : G'.get (hostReg d) = v.toBitVec := by
    rw [← hG', ← hval]
    unfold reloadGprs
    cases (c0 && w0) <;> cases (c1 && w1) <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [gprs_get_set_ne _ (win_ne_hostReg (Or.inr rfl) d)]
    · rw [gprs_get_set_ne _ (win_ne_hostReg (Or.inl rfl) d)]
    · rw [gprs_get_set_ne _ (win_ne_hostReg (Or.inr rfl) d),
        gprs_get_set_ne _ (win_ne_hostReg (Or.inl rfl) d)]
  have hf : X64Frame a.profile.feat defaultZoneMap (footprint d c0 c1) 0 ms.1 mt.1 :=
    x64Frame_of_stateAt_mask hst hkeep' (footprint_fl d c0 c1)
  have hsim : X64SimRel (st.vm.setReg d.val.toUInt8 v) mt.1 :=
    x64SimRel_update_of_frame hrel.1 hf (footprint_other d c0 c1)
      (by rw [hst.gprs_eq]; exact hval')
  have hx : ∀ x, xmmLo mt.1 x = xmmLo ms.1 x := fun x => by unfold xmmLo; rw [hst.vec_eq]
  refine ⟨_, mt, k', guest, rfl, rfl, by simp [wrote, PackedIrState.setReg, VmState.setReg], rfl,
    hstep, boundary_wrote hrel hsim (hf.gpr x64Cu (footprint_cu d c0 c1)),
    ⟨hst.rip_eq, loadedX64_of_same_mem_pkru hload (by rw [hst.proc_eq]) hst.pkru_eq⟩,
    ⟨quietFrame hf (footprint_hot d c0 c1), rfl, rfl, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact vmState_getReg_setReg_ne _ d.val.toUInt8 10 _ (fun h => fin10_ne10 d (by rw [← h]; rfl))
  · intro hc
    subst hc
    exact hf.gpr _ (footprint_win0 d c1)
  · intro hc
    subst hc
    exact hf.gpr _ (footprint_win1 d c0)
  · intro hc hw
    subst hc
    subst hw
    rw [hst.gprs_eq, ← hG', hx]
    unfold reloadGprs
    cases (c1 && w1) <;> simp only [Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    · rw [gprs_get_set_self]
    · rw [gprs_get_set_ne _ (by decide : x64Win1 ≠ x64Win0), gprs_get_set_self]
  · intro hc hw
    subst hc
    subst hw
    rw [hst.gprs_eq, ← hG', hx]
    unfold reloadGprs
    simp only [Bool.and_self, ↓reduceIte]
    rw [gprs_get_set_self]

/-- **A slot whose bytes are one register sequence and the window reload.** -/
theorem slot_of_seq (a : X64Arch) (base : Addr) {b b1 cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {n : Int} {next : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {d : Fin 10} {v : UInt64}
    (c0 c1 w0 w1 : Bool) (is : List (RegInsn a.profile))
    (hrel : X64Boundary ms.1 st (n + 1))
    (guest : stepPackedIr ir sys st = .cont (wrote st d.val.toUInt8 v next))
    (hemit : Emits b b1 is) (hwithin : RegInsn.Within (footprint d c0 c1) is)
    (hpre : RegInsn.Pre is ms.1.cpu.gpr)
    (hval : (RegInsn.run is ms.1.cpu.gpr).get (hostReg d) = v.toBitVec)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (reloadWindows b1 c0 c1 w0 w1) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (QuietWins a.profile.feat c0 c1 w0 w1) base (finalizeX64CodeBuf cb offs ptid).1 ir
      sys st ms n next (x64RemapOff cb offs (reloadWindows b1 c0 c1 w0 w1).bytes.size) := by
  obtain ⟨e2b, e2f⟩ := reloadWindows_emits b1 c0 c1 w0 w1
  have x1 := (X64Ext.of_pure (b := b1)
    (by rw [e2b]; exact CodeBuf.isPrefix_pushBytes _ _) e2f).trans ext
  obtain ⟨p1, o1⟩ := lay_bytes offs ptid hw wf hemit.1 hemit.2 x1
  obtain ⟨p2, o2⟩ := lay_bytes offs ptid (wf_of_seq hemit hw) wf e2b e2f ext
  have r1 := (Run.start (prof := a.profile) hrel.1.1 hat.1).seq hat.2 is p1 hpre
  rw [← o1] at r1
  rw [o2]
  exact slot_of_run a c0 c1 w0 w1 hrel guest hat.2 r1
    (fun r hr => RegInsn.run_frame is hwithin _ r hr) hval p2

/-- **A trap step from a run of a slot's bytes** that ends at the stub's first byte with every
    guest register and the meter as before. Scratch registers may have moved. -/
theorem trap_of_run (a : X64Arch) {base : Addr} {img : ByteArray} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState} {n : Int} {k j : Nat}
    {G : Gprs} {fk : UInt8}
    (hrel : X64Boundary ms.1 st (n + 1))
    (guest : stepPackedIr ir sys st = .halt .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1, faultKind := fk })
    (hload : CodeBuf.LoadedX64 a.profile.feat ms.1 base img)
    (hrun : Run a.profile base ms.1 (k + 1) j G)
    (hkeep : ∀ r : X64Reg, r ≠ rax → r ≠ rcx → G.get r = ms.1.cpu.gpr.get r) :
    TrapStep a base img ir sys st ms .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1, faultKind := fk } n j := by
  obtain ⟨mt, hstep, hst⟩ := a.of_execSteps hrun ms.2
  refine ⟨mt, k, guest, hstep, ⟨⟨hst.rip_eq,
    loadedX64_of_same_mem_pkru hload (by rw [hst.proc_eq]) hst.pkru_eq⟩,
    x64SimRel_of_regs ⟨hst.tf_false, hrel.1.2.1, fun i => ?_⟩ rfl, ?_⟩, ?_⟩
  · rw [hst.gprs_eq, hkeep _ (hostReg_ne_rax i) (hostReg_ne_rcx i)]
    exact hrel.1.2.2 i
  · rw [hst.gprs_eq, hkeep _ (by decide) (by decide), hrel.2]
    exact X64Rel.cu_debit_step st.vm.cu n
  · refine x64Frame_of_stateAt_mask hst (fun r hr => hkeep r ?_ ?_) (by decide)
    · intro h; subst h; revert hr; decide
    · intro h; subst h; revert hr; decide

/-! ## A source operand in `r0..r10` -/

/-- Guest `r10` is readable where the emitter reads it: the quadword at `rsp + 32`. -/
def GuestR10 (feat : Features) (s : State) (v : UInt64) : Prop :=
  s.cpu.rflags.ac = false ∧ ∃ (sp : HostSpan) (off : Nat), X86SpanPerm feat s sp .read ∧
    off + 8 ≤ sp.len ∧ s.cpu.gpr.get rsp + 32 = Addr.add sp.base off ∧
    load64 s.proc.mm.mem (Addr.add sp.base off) = v.toBitVec

/-- The block-boundary invariant provides `GuestR10` once the current frame header lies in the
    host stack span: `o` is the offset of `rsp` in it. -/
theorem GuestR10.of_inv {feat : Features} {L : X64Site} {st : PackedIrState} {s : State}
    (h : Inv feat L st s) {o : Nat} (ho : o + 40 ≤ L.arena.spSize)
    (hsp : s.cpu.gpr.get rsp = Addr.add L.arena.spBase o) :
    GuestR10 feat s (st.vm.getReg 10) := by
  have e : Addr.add (Addr.add L.arena.spBase o) 32 = Addr.add L.arena.spBase (o + 32) :=
    addr_add_add _ _ _
  refine ⟨h.proc.ac, L.arena.hostSpSpan, o + 32, h.perms.stackR, ho, ?_, ?_⟩
  · rw [hsp]
    exact e
  · have h1 := h.header.r10
    rw [hsp, e] at h1
    exact h1

/-- A source register the host can read: `r0..r9`, or `r10` with `GuestR10`. -/
def SrcOk (feat : Features) (s : State) (vm : VmState) (src : Sbpf.Reg) : Prop :=
  src.toNat < 10 ∨ (src = 10 ∧ GuestR10 feat s (vm.getReg 10))

/-- The bytes `resolveGuestSrc` appends. -/
def srcBytes (src : Sbpf.Reg) (scratch : X64Reg) : List Byte :=
  if src.toNat < 10 then [] else mov64rm scratch rsp frameOffGuestR10

/-- The host register `resolveGuestSrc` names. -/
def srcReg (src : Sbpf.Reg) (scratch : X64Reg) : X64Reg :=
  if src.toNat < 10 then hostRegOf src else scratch

theorem resolve_emits (b : CodeBuf) (src : Sbpf.Reg) (scratch : X64Reg) :
    (resolveGuestSrc b src scratch).1.bytes =
      CodeBuf.pushBytes b.bytes ((srcBytes src scratch).map byteToU8) ∧
    (resolveGuestSrc b src scratch).1.fixups = b.fixups ∧
    (resolveGuestSrc b src scratch).2 = srcReg src scratch := by
  unfold resolveGuestSrc srcBytes srcReg
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨emitMov64rm_bytes b scratch rsp _, by unfold emitMov64rm; x64_fix, rfl⟩

theorem reg_fin {r : Sbpf.Reg} (h : r.toNat < 10) : (⟨r.toNat, h⟩ : Fin 10).val.toUInt8 = r := by
  apply UInt8.toNat_inj.mp
  rw [fin10_toUInt8_toNat]

theorem hostRegOf_lt {r : Sbpf.Reg} (h : r.toNat < 10) : hostRegOf r = hostReg ⟨r.toNat, h⟩ := by
  have := hostRegOf_fin10 ⟨r.toNat, h⟩
  rwa [reg_fin h] at this

theorem srcReg_cases (src : Sbpf.Reg) (scratch : X64Reg) :
    (∃ i, srcReg src scratch = hostReg i) ∨ srcReg src scratch = scratch := by
  unfold srcReg
  split
  · rename_i h
    exact Or.inl ⟨_, hostRegOf_lt h⟩
  · exact Or.inr rfl

/-- **Reading the source operand.** From the slot's first byte the host reaches the end of what
    `resolveGuestSrc` appended with the operand's value in the register it names; only the
    scratch register may have moved, and only for `r10`. -/
theorem src_run (a : X64Arch) {base : Addr} {img : ByteArray} {st : PackedIrState}
    {ms : X64Arch.MachineState} {n : Int} {off : Nat} {src : Sbpf.Reg} (scratch : X64Reg)
    (hsrc : SrcOk a.profile.feat ms.1 st.vm src) (hrel : X64Boundary ms.1 st n)
    (hat : X64At a.profile.feat base img off ms.1)
    (hb : X64BytesAt img off ((srcBytes src scratch).map byteToU8)) :
    ∃ k G, Run a.profile base ms.1 k (off + (srcBytes src scratch).length) G ∧
      G.get (srcReg src scratch) = (st.vm.getReg src).toBitVec ∧
      (∀ r, r ≠ scratch → G.get r = ms.1.cpu.gpr.get r) ∧
      (src.toNat < 10 → G = ms.1.cpu.gpr) := by
  have h0 := Run.start (prof := a.profile) hrel.1.1 hat.1
  unfold srcBytes srcReg at *
  rcases hsrc with h | ⟨rfl, hac, sp, o, hperm, hin, hea, hval⟩
  · simp only [h, ↓reduceIte] at hb ⊢
    refine ⟨0, _, h0, ?_, fun _ _ => rfl, fun _ => rfl⟩
    rw [hostRegOf_lt h]
    exact x64SimRel_read hrel.1 h
  · have h10 : ¬ (10 : Sbpf.Reg).toNat < 10 := by decide
    simp only [h10, ↓reduceIte] at hb ⊢
    refine ⟨1, ms.1.cpu.gpr.set scratch (load64 ms.1.proc.mm.mem (Addr.add sp.base o)),
      (step_mov64rm_ac a.profile ms.1 scratch rsp frameOffGuestR10 sp o hrel.1.1 hac
      hperm hin ?_ (by rw [hat.1]; exact zellic_bytesAt_of_x64BytesAt_enc hat.2 hb)).mono
        (fun t ht => ?_), ?_, fun r hr => gprs_get_set_ne _ (Ne.symm hr) _,
        fun h => absurd h (by decide)⟩
    · rw [← hea]
      rfl
    · have h := ht.base
      rw [hat.1, addr_add_add] at h
      exact h
    · rw [gprs_get_set_self]
      exact hval

#trjitt_verify_axioms Run.seq
#trjitt_verify_axioms Run.cmpJcc
#trjitt_verify_axioms Run.reload
#trjitt_verify_axioms ext_of_jcc
#trjitt_verify_axioms lay_bytes
#trjitt_verify_axioms lay_jcc
#trjitt_verify_axioms QuietWins.kept
#trjitt_verify_axioms WinsKept.mono
#trjitt_verify_axioms reloadWindows_emits
#trjitt_verify_axioms slot_of_run
#trjitt_verify_axioms slot_of_seq
#trjitt_verify_axioms trap_of_run
#trjitt_verify_axioms GuestR10.of_inv
#trjitt_verify_axioms src_run

end Trjitt.Backend.X64RunKit
