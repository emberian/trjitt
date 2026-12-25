import Trjitt.Backend.X64Rel
import Trjitt.Backend.RelaxationProofs
import Trjitt.Backend.CfgTraceSim
import Trjitt.Backend.X64XmmProofs

/-!
# Straight-line slices and block entry against the relaxed x86-64 image

Emitted bytes are located in the image `finalizeX64CodeBuf` produces, at offsets remapped by
`x64RemapOff`. `X64Ext b cb` says the final buffer `cb` extends the cursor `b` of an earlier
moment of the same emission; `emittedAt_final` carries the bytes of a fixup-free span through
relaxation.

`SlotStep E` is one guest step matched by host steps between two block-interior boundaries,
with effect `E` on the state the boundary does not describe. `SlotSim E base frag` says every
slot of the fragment `frag` has one wherever its bytes sit. The bytes of a slot are the ones
`emitX64SliceBody` appends for it (`sliceOp`). `sim_run` chains slots along a contiguous layout
(`Laid`), `sim_header` is the block's debit, and `sim_block` puts the two together.
`trace_run` and `trace_exit` turn a slice and its terminator into the `CfgTrace` that
`CfgSim` consumes.
-/

namespace Trjitt.Backend.X64SliceSim

open ZellicX86
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel
open Trjitt.Backend.CfgTraceSim
open Trjitt.Backend.Arm64OpSim (stepPackedIr_alu64Reg)
open Trjitt.Backend.Arm64SliceSim (wrote charged stepPackedIr_hot guest_alu64Imm guest_lddw
  guest_ja ContPath cu_pos_of_funded cu_pred_toInt)

/-! ## Locating emitted bytes in the relaxed image -/

/-- The fixup `g` of the final buffer is the fixup `f` of an earlier cursor: same patch offset
    and target, and the same kind unless a later short back edge pinned a relaxable branch to
    its `rel32` form. -/
def Pinned (f g : Fixup) : Prop :=
  g.1 = f.1 ∧ g.2.1 = f.2.1 ∧
  (g.2.2 = f.2.2 ∨
    ((f.2.2 = fixupKindJmpRelax ∨ f.2.2 = fixupKindJccRelax) ∧ g.2.2 = fixupKindRel32))

theorem Pinned.refl (f : Fixup) : Pinned f f := ⟨rfl, rfl, Or.inl rfl⟩

theorem Pinned.trans {f g h : Fixup} (h₁ : Pinned f g) (h₂ : Pinned g h) : Pinned f h := by
  obtain ⟨a1, a2, a3⟩ := h₁
  obtain ⟨c1, c2, c3⟩ := h₂
  refine ⟨c1.trans a1, c2.trans a2, ?_⟩
  rcases a3 with a3 | ⟨a3, a4⟩
  · rcases c3 with c3 | ⟨c3, c4⟩
    · exact Or.inl (c3.trans a3)
    · exact Or.inr ⟨by rw [← a3]; exact c3, c4⟩
  · rcases c3 with c3 | ⟨c3, c4⟩
    · exact Or.inr ⟨a3, c3.trans a4⟩
    · exact Or.inr ⟨a3, c4⟩

/-- Pinning never moves the start of a fixup's rewrite span down. -/
theorem Pinned.spanStart_le {f g : Fixup} (h : Pinned f g) :
    x64FixupSpanStart f ≤ x64FixupSpanStart g := by
  obtain ⟨a1, _, a3⟩ := h
  rcases a3 with a3 | ⟨_, a4⟩
  · unfold x64FixupSpanStart
    rw [a1, a3]
    exact Nat.le_refl _
  · have hg : x64FixupSpanStart g = g.1.toNat := by
      unfold x64FixupSpanStart
      rw [a4]
      rfl
    rw [hg, a1]
    exact x64FixupSpanStart_le f

/-- The final buffer `cb` extends the cursor `b`: `b`'s bytes are a prefix of `cb`'s, `b`'s
    fixups are the first fixups of `cb` up to pinning, and the rewrite span of every later
    fixup starts at or after the end of `b`. -/
structure X64Ext (b cb : CodeBuf) : Prop where
  bytes : CodeBuf.IsPrefix b.bytes cb.bytes
  count : b.fixups.size ≤ cb.fixups.size
  same  : ∀ i, i < b.fixups.size → Pinned b.fixups[i]! cb.fixups[i]!
  later : ∀ i, b.fixups.size ≤ i → i < cb.fixups.size →
            b.bytes.size ≤ x64FixupSpanStart cb.fixups[i]!

theorem X64Ext.refl (b : CodeBuf) : X64Ext b b :=
  ⟨CodeBuf.IsPrefix.refl _, Nat.le_refl _, fun _ _ => Pinned.refl _, fun _ h1 h2 => by omega⟩

theorem X64Ext.trans {b₁ b₂ b₃ : CodeBuf} (h₁ : X64Ext b₁ b₂) (h₂ : X64Ext b₂ b₃) :
    X64Ext b₁ b₃ := by
  refine ⟨h₁.bytes.trans h₂.bytes, Nat.le_trans h₁.count h₂.count,
    fun i hi => (h₁.same i hi).trans (h₂.same i (by have := h₁.count; omega)), fun i hlo hhi => ?_⟩
  by_cases hi : i < b₂.fixups.size
  · exact Nat.le_trans (h₁.later i hlo hi) (h₂.same i hi).spanStart_le
  · exact Nat.le_trans h₁.bytes.1 (h₂.later i (by omega) hhi)

/-- Appending bytes without recording a fixup. -/
theorem X64Ext.of_pure {b b' : CodeBuf} (hpre : CodeBuf.IsPrefix b.bytes b'.bytes)
    (hfix : b'.fixups = b.fixups) : X64Ext b b' :=
  ⟨hpre, by rw [hfix]; exact Nat.le_refl _, fun i _ => by rw [hfix]; exact Pinned.refl _,
    fun i h1 h2 => by rw [hfix] at h2; omega⟩

/-- Appending bytes and one fixup whose rewrite span starts at or after the old end. -/
theorem X64Ext.of_pushFixup {b b' : CodeBuf} (hpre : CodeBuf.IsPrefix b.bytes b'.bytes)
    (f : Fixup) (hfix : b'.fixups = b.fixups.push f)
    (hstart : b.bytes.size ≤ x64FixupSpanStart f) : X64Ext b b' := by
  refine ⟨hpre, by rw [hfix, Array.size_push]; omega, fun i hi => ?_, fun i h1 h2 => ?_⟩
  · rw [hfix, getElem!_pos (b.fixups.push f) i (by rw [Array.size_push]; omega),
      Array.getElem_push_lt hi, getElem!_pos b.fixups i hi]
    exact Pinned.refl _
  · rw [hfix, Array.size_push] at h2
    have hi : i = b.fixups.size := by omega
    subst hi
    rw [hfix, getElem!_pos (b.fixups.push f) _ (by rw [Array.size_push]; omega),
      Array.getElem_push_eq]
    exact hstart

theorem toUInt32_toNat_of_lt {n : Nat} (hn : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn]

/-- A relaxable conditional branch extends the cursor: its rewrite span is the branch. -/
theorem X64Ext.emitJccRelaxFixup (b : CodeBuf) (cc : X64Cond) (tid : UInt32)
    (hsize : b.bytes.size + 2 < 2 ^ 32) : X64Ext b (emitJccRelaxFixup b cc tid) := by
  have hsz : ((b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)).bytes.size = b.bytes.size + 2 := by
    change ((b.bytes.push 0x0F).push _).size = _
    rw [ByteArray.size_push, ByteArray.size_push]
  refine X64Ext.of_pushFixup
    (((CodeBuf.isPrefix_emitU8 b 0x0F).trans (CodeBuf.isPrefix_emitU8 _ _)).trans
      (CodeBuf.isPrefix_emitRel32Fixup _ tid fixupKindJccRelax))
    (((b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)).bytes.size.toUInt32, tid,
      fixupKindJccRelax)
    (CodeBuf.toArray_pushFixup ((b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)).fixupData _ _ _)
    ?_
  change b.bytes.size ≤
    ((b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)).bytes.size.toUInt32.toNat - 2
  rw [hsz, toUInt32_toNat_of_lt hsize]
  omega

/-- A relaxable jump extends the cursor. -/
theorem X64Ext.emitJmpRelaxFixup (b : CodeBuf) (tid : UInt32)
    (hsize : b.bytes.size + 1 < 2 ^ 32) : X64Ext b (emitJmpRelaxFixup b tid) := by
  have hsz : (b.emitU8 0xE9).bytes.size = b.bytes.size + 1 := ByteArray.size_push
  refine X64Ext.of_pushFixup
    ((CodeBuf.isPrefix_emitU8 b 0xE9).trans (CodeBuf.isPrefix_emitRel32Fixup _ tid fixupKindJmpRelax))
    ((b.emitU8 0xE9).bytes.size.toUInt32, tid, fixupKindJmpRelax)
    (CodeBuf.toArray_pushFixup (b.emitU8 0xE9).fixupData _ _ _) ?_
  change b.bytes.size ≤ (b.emitU8 0xE9).bytes.size.toUInt32.toNat - 1
  rw [hsz, toUInt32_toNat_of_lt hsize]
  omega

/-- No rewrite span of the final buffer meets the bytes a fixup-free emission appended. -/
theorem X64Ext.pure_span {b b' cb : CodeBuf} (hw : CodeBufFixupsWf b)
    (hfix : b'.fixups = b.fixups) (ext : X64Ext b' cb) :
    ∀ i, i < cb.fixups.size →
      cb.fixups[i]!.1.toNat + 4 ≤ b.bytes.size ∨
        b'.bytes.size ≤ x64FixupSpanStart cb.fixups[i]! := by
  intro i hi
  by_cases hlt : i < b'.fixups.size
  · left
    have hp := ext.same i hlt
    have hlt' : i < b.fixups.size := by rw [← hfix]; exact hlt
    have hmem : b.fixups[i]! ∈ b.fixups.toList := by
      rw [getElem!_pos _ i hlt', ← Array.getElem_toList (h := hlt')]
      exact List.getElem_mem _
    have hb := hw.inBounds _ hmem
    rw [hp.1, hfix]
    exact hb
  · right
    exact ext.later i (by omega) hi

/-- **Transport through relaxation.** The bytes a fixup-free emission `b → b'` appended sit
    verbatim in the relaxed image at the remapped offset of `b`'s end, and the remap is rigid
    across them. -/
theorem emittedAt_final {b b' cb : CodeBuf} (offs : Array UInt32) (tid : UInt32)
    (hw : CodeBufFixupsWf b) (hfix : b'.fixups = b.fixups)
    (hle : b.bytes.size ≤ b'.bytes.size) (ext : X64Ext b' cb) (wf : X64RelaxFixupsWf cb) :
    EmittedAt b b' (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) ∧
    x64RemapOff cb offs b'.bytes.size =
      x64RemapOff cb offs b.bytes.size + (b'.bytes.size - b.bytes.size) := by
  have hpure := X64Ext.pure_span hw hfix ext
  let len := b'.bytes.size - b.bytes.size
  let bs : List UInt8 := (List.range len).map (fun i => b'.bytes.get! (b.bytes.size + i))
  have hlen : bs.length = len := by simp [bs]
  have hs : X64BytesAt cb.bytes b.bytes.size bs := by
    refine ⟨by rw [hlen]; have := ext.bytes.1; omega, fun i hi => ?_⟩
    have hi' : i < len := by rw [← hlen]; exact hi
    rw [ext.bytes.2 (b.bytes.size + i) (by omega)]
    simp [bs]
  have hdisj : ∀ i, i < cb.fixups.size →
      cb.fixups[i]!.1.toNat + 4 ≤ b.bytes.size ∨
        b.bytes.size + bs.length ≤ x64FixupSpanStart cb.fixups[i]! := by
    intro i hi
    rcases hpure i hi with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [hlen]; omega)
  have hfin := finalizeX64CodeBuf_pure_x64BytesAt (targetOffs := offs) (pcTableTargetId := tid)
    wf hs hdisj
  refine ⟨⟨hle, by have := hfin.1; rw [hlen] at this; exact this, fun i hi => ?_⟩, ?_⟩
  · have hi' : i < bs.length := by rw [hlen]; exact hi
    rw [hfin.2 i hi']
    simp [bs]
  · have h := x64RemapOff_pure_span_add wf offs (off := b.bytes.size) (len := len)
      (fun i hi => by
        rcases hpure i hi with h | h
        · exact Or.inl h
        · exact Or.inr (by omega))
    have he : b.bytes.size + len = b'.bytes.size := by omega
    rw [he] at h
    exact h

/-! ## One slot -/

/-- The host stands at byte `off` of the image `img` loaded at `base`. -/
def X64At (feat : Features) (base : Addr) (img : ByteArray) (off : Nat) (s : ZellicX86.State) :
    Prop :=
  s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 feat s base img

/-- What a slot did to the state outside the boundary relation: guest state before, host
    state before, guest state after, host state after. -/
abbrev Effect := PackedIrState → ZellicX86.State → PackedIrState → ZellicX86.State → Prop

/-- The effect of a slot that only computes in registers. On the host, every register outside
    the hot footprint, every vector register (`Quiet.vec`), the process state and the thread
    record are unchanged; on the guest, memory, the call stack and `r10` are unchanged. -/
def Quiet (feat : Features) : Effect := fun st s st' t =>
  X64Frame feat defaultZoneMap hotMask 0 s t ∧ st'.vm.mem = st.vm.mem ∧
  st'.vm.frames = st.vm.frames ∧ st'.vm.getReg 10 = st.vm.getReg 10

/-- A frame that writes no memory and stays inside the hot footprint, for any zone map. -/
theorem quietFrame {feat : Features} {zones : ZoneMap} {m : UInt32} {s t : ZellicX86.State}
    (hf : X64Frame feat zones m 0 s t) (hm : ((m &&& hotMask) == m) = true) :
    X64Frame feat defaultZoneMap hotMask 0 s t :=
  hf.rezone.weaken hm (by decide)

/-- A `Quiet` slot leaves the vector registers alone: the hot footprint has no `vecBit`. -/
theorem Quiet.vec {feat : Features} {st : PackedIrState} {s : ZellicX86.State}
    {st' : PackedIrState} {t : ZellicX86.State} (h : Quiet feat st s st' t) :
    t.cpu.vec = s.cpu.vec :=
  h.1.vec (by decide)

/-- A `Quiet` slot leaves the process state alone. -/
theorem Quiet.proc {feat : Features} {st : PackedIrState} {s : ZellicX86.State}
    {st' : PackedIrState} {t : ZellicX86.State} (h : Quiet feat st s st' t) :
    t.proc = s.proc :=
  h.1.proc_eq

/-- A `Quiet` slot preserves the host invariant. -/
theorem inv_quiet (feat : Features) (L : X64Site) (st : PackedIrState) (s : ZellicX86.State)
    (st' : PackedIrState) (t : ZellicX86.State) (hq : Quiet feat st s st' t)
    (h : Inv feat L st s) : Inv feat L st' t :=
  inv_of_frame hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 h

/-- One guest step from `st`, matched by host steps from `ms`, lands on a boundary with `n`
    units of the block debit still to consume, guest control at `next`, host at byte `off'`,
    with effect `E` on everything the boundary does not describe. -/
def SlotStep (a : X64Arch) (E : Effect) (base : Addr) (img : ByteArray) (ir : PackedIrProg)
    (sys : SyscallHandler) (st : PackedIrState) (ms : X64Arch.MachineState)
    (n next off' : Nat) : Prop :=
  ∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat),
    stepPackedIr ir sys st = .cont st' ∧ st'.vm.pc = next ∧ st'.vm.cu = st.vm.cu - 1 ∧
    st'.vm.regs.size = st.vm.regs.size ∧ st'.coldMidBlock = false ∧
    StepN a.machine k ms mt ∧ X64Boundary mt.1 st' n ∧
    X64At a.profile.feat base img off' mt.1 ∧ E st ms.1 st' mt.1

theorem SlotStep.weaken {a : X64Arch} {E E' : Effect}
    (hE : ∀ st s st' t, E st s st' t → E' st s st' t)
    {base : Addr} {img : ByteArray} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {n next off' : Nat}
    (h : SlotStep a E base img ir sys st ms n next off') :
    SlotStep a E' base img ir sys st ms n next off' := by
  obtain ⟨st', mt, k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨st', mt, k, h1, h2, h3, h4, h5, h6, h7, h8, hE _ _ _ _ h9⟩

theorem fin10_ne10 (d : Fin 10) : d.val.toUInt8.toNat ≠ 10 := by
  rw [fin10_toUInt8_toNat]
  omega

theorem mask_dstf_hot (d : Fin 10) :
    (((regBit (hostReg d).val ||| flagsBit) &&& hotMask) == (regBit (hostReg d).val ||| flagsBit)) =
      true := by
  revert d; decide

theorem mask_dstf_cu (d : Fin 10) :
    (((regBit (hostReg d).val ||| flagsBit) &&& regBit x64Cu.val) == 0) = true := by
  revert d; decide

/-- **A slot that writes one guest register.** The guest step writes `dst`; the host span
    `b → b'` is fixup-free and its host spec takes `X64SimRel` of the old register file to
    `X64SimRel` of the written one inside the hot footprint, sparing the meter. -/
theorem sim_pureWrite (a : X64Arch) (base : Addr) {zones : ZoneMap} {m : UInt32} {k : Nat}
    {b b' cb : CodeBuf} {offs : Array UInt32} {tid : UInt32} {n next : Nat}
    {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {dst : Sbpf.Reg} {v : UInt64}
    (h10 : dst.toNat ≠ 10) (hrel : X64Boundary ms.1 st (n + 1))
    (guest : stepPackedIr ir sys st = .cont (wrote st dst v next))
    (hm : ((m &&& hotMask) == m) = true) (hmcu : ((m &&& regBit x64Cu.val) == 0) = true)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hpure : b'.fixups = b.fixups ∧ b.bytes.size ≤ b'.bytes.size) (ext : X64Ext b' cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (spec : EmittedAt b b' (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) →
      X64StepSpec a.profile zones k m 0
        (fun s => s.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size) ∧
          CodeBuf.LoadedX64 a.profile.feat s base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel st.vm s)
        (fun _ s' =>
          s'.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size +
            (b'.bytes.size - b.bytes.size)) ∧
          CodeBuf.LoadedX64 a.profile.feat s' base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel (st.vm.setReg dst v) s')) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n next
      (x64RemapOff cb offs b'.bytes.size) := by
  obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw hpure.1 hpure.2 ext wf
  obtain ⟨mt, hstep, hf, hrip, hload, hsim⟩ :=
    a.of_execSteps ((spec hem).sound ms.1 hrel.1.1 ⟨hat.1, hat.2, hrel.1⟩) ms.2
  refine ⟨_, mt, k, guest, rfl, rfl, by simp [wrote, PackedIrState.setReg, VmState.setReg], rfl,
    hstep, boundary_wrote hrel hsim (hf.gpr x64Cu hmcu), ⟨by rw [hoff]; exact hrip, hload⟩,
    quietFrame hf hm, rfl, rfl, ?_⟩
  exact vmState_getReg_setReg_ne _ dst 10 v (fun h => h10 (by rw [← h]; rfl))

/-! ## The bytes of one slot -/

/-- The parameters `emitX64SliceBody` holds fixed along one slice. -/
structure SliceEnv where
  plan         : MachPlan
  endPc        : Nat
  blockMaxCu   : Nat
  win0Spilled  : Bool
  win1Spilled  : Bool
  forceSlowWin : Bool
  xmm          : X64Xmm.Plan
  memStart     : Option Nat := none

/-- What `emitX64SliceBody` emits for the single slot `pc` from the cursor `b`: its loop run
    for one iteration. -/
abbrev sliceOp (ir : PackedIrProg) (env : SliceEnv) (pc cuCur : Nat) (tk : EmitTasks)
    (b : CodeBuf) : EmitState :=
  emitX64SliceBody.go ir env.plan env.endPc env.blockMaxCu env.win0Spilled env.win1Spilled
    env.forceSlowWin env.xmm env.memStart pc cuCur 1 tk b

theorem sliceOp_lddw {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat} {tk : EmitTasks}
    {b : CodeBuf} {dst : Sbpf.Reg} {imm : UInt64} (hlt : pc < env.endPc)
    (hop : ir.getSlot pc = .lddw dst imm) :
    sliceOp ir env pc cuCur tk b = ⟨tk, emitX64Lddw b dst imm⟩ := by
  unfold sliceOp
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hop]
  rfl

theorem sliceOp_endian {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat} {tk : EmitTasks}
    {b : CodeBuf} {k : EndianKind} {dst : Sbpf.Reg} (hlt : pc < env.endPc)
    (hop : ir.getSlot pc = .endian k dst) :
    sliceOp ir env pc cuCur tk b = ⟨tk, emitX64Endian b k dst⟩ := by
  unfold sliceOp
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hop]
  rfl

/-- The 64-bit ALU operations that cannot trap. -/
def NoTrap : AluOp → Prop
  | .div | .mod | .sdiv | .smod => False
  | _ => True

theorem sliceOp_alu64Reg {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat} {tk : EmitTasks}
    {b : CodeBuf} {aop : AluOp} {dst src : Sbpf.Reg} (hlt : pc < env.endPc) (hnt : NoTrap aop)
    (hop : ir.getSlot pc = .alu64Reg aop dst src) :
    sliceOp ir env pc cuCur tk b =
      ⟨tk, emitX64Alu64RegToBuf b aop dst src 0 0 env.win0Spilled env.win1Spilled⟩ := by
  unfold sliceOp
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hop]
  cases aop <;> first | exact hnt.elim | rfl

theorem sliceOp_alu64Imm {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat} {tk : EmitTasks}
    {b : CodeBuf} {aop : AluOp} {dst : Sbpf.Reg} {imm : Int32} (hlt : pc < env.endPc)
    (hnt : NoTrap aop) (hop : ir.getSlot pc = .alu64Imm aop dst imm) :
    sliceOp ir env pc cuCur tk b =
      ⟨tk, emitX64Alu64ImmToBuf ir.version b aop dst imm 0 0 env.win0Spilled env.win1Spilled⟩ := by
  unfold sliceOp
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hop]
  cases aop <;> first | exact hnt.elim | rfl

/-- `ja` is emitted by `emitX64Op`: an optional refund of the unconsumed debit, then the
    branch to the resolved target id. -/
theorem sliceOp_ja {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat} {tk : EmitTasks}
    {b : CodeBuf} {off : Int16} (hlt : pc < env.endPc) (hop : ir.getSlot pc = .ja off) :
    ∃ target : UInt32, sliceOp ir env pc cuCur tk b =
      ⟨tk, emitBranchWithOptionalRefund b none
        (resolveJumpTarget tk.targets (jumpTargetPc pc off))
        (env.blockMaxCu - min env.blockMaxCu (cuCur + 1)) target⟩ := by
  unfold sliceOp
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hop]
  exact ⟨_, rfl⟩

/-! ## Fixup-free emitters -/

syntax "x64_fix" : tactic
macro_rules
  | `(tactic| x64_fix) => `(tactic| first | rfl | (split <;> x64_fix))

syntax "x64_size" : tactic
macro_rules
  | `(tactic| x64_size) => `(tactic| first
      | exact Nat.le_refl _
      | (simp only [emitAlu32rr_bytes, emitMov32ri_bytes, emitMov64ri32_bytes, emitMov64ri_bytes,
          emitAlu64rr_bytes, emitAlu64ri32_bytes, emitMov64rr_bytes, emitMov32rr_bytes,
          emitNeg64_bytes, emitShift64cl_bytes, emitImul64Wide_bytes, emitMul64_bytes,
          emitImul64rr_bytes, emitImul64rri32_bytes, emitRor16imm_bytes, emitBswap32_bytes,
          emitBswap64_bytes, emitMovzx16_64_bytes, CodeBuf.pushBytes_size]; omega)
      | (split <;> x64_size))

theorem pure_imm64 (b : CodeBuf) (r : X64Reg) (v : UInt64) :
    (emitImm64Compact b r v).fixups = b.fixups ∧
      b.bytes.size ≤ (emitImm64Compact b r v).bytes.size :=
  ⟨by unfold emitImm64Compact; x64_fix, (isPrefix_emitImm64Compact b r v).1⟩

theorem pure_sext32 (b : CodeBuf) (r : X64Reg) (imm : Int32) :
    (emitSext32Compact b r imm).fixups = b.fixups ∧
      b.bytes.size ≤ (emitSext32Compact b r imm).bytes.size :=
  ⟨by unfold emitSext32Compact; x64_fix, by unfold emitSext32Compact; x64_size⟩

theorem pure_lddw (b : CodeBuf) (dst : Sbpf.Reg) (imm : UInt64) :
    (emitX64Lddw b dst imm).fixups = b.fixups ∧
      b.bytes.size ≤ (emitX64Lddw b dst imm).bytes.size := by
  unfold emitX64Lddw
  split
  · exact pure_imm64 _ _ _
  · exact ⟨rfl, Nat.le_refl _⟩

theorem pure_endian (b : CodeBuf) (k : EndianKind) (dst : Sbpf.Reg) :
    (emitX64Endian b k dst).fixups = b.fixups ∧
      b.bytes.size ≤ (emitX64Endian b k dst).bytes.size := by
  unfold emitX64Endian
  split
  · exact ⟨rfl, Nat.le_refl _⟩
  · cases k <;> exact ⟨by x64_fix, by x64_size⟩

theorem pure_alu64RegPure (b : CodeBuf) (op : AluOp) (dst src : X64Reg) :
    (emitX64Alu64RegPure b op dst src).1.fixups = b.fixups ∧
      b.bytes.size ≤ (emitX64Alu64RegPure b op dst src).1.bytes.size := by
  cases op <;> exact ⟨by unfold emitX64Alu64RegPure; x64_fix,
    by unfold emitX64Alu64RegPure; x64_size⟩

theorem pure_alu64ri32 (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32) :
    (emitAlu64ri32 b op dst imm).fixups = b.fixups ∧
      b.bytes.size ≤ (emitAlu64ri32 b op dst imm).bytes.size :=
  ⟨rfl, by x64_size⟩

theorem pure_imul64rri32 (b : CodeBuf) (dst src : X64Reg) (imm : Int32) :
    (emitImul64rri32 b dst src imm).fixups = b.fixups ∧
      b.bytes.size ≤ (emitImul64rri32 b dst src imm).bytes.size :=
  ⟨by unfold emitImul64rri32; x64_fix, by x64_size⟩

/-! ## Guest case lemmas -/

theorem guest_endian {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {k : EndianKind} {dst : Sbpf.Reg}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .endian k dst) :
    stepPackedIr ir sys st =
      .cont (wrote st dst (evalEndian k (st.vm.getReg dst)) (st.vm.pc + 1)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
  rfl

/-! ## Slots that write one register -/

/-- **`lddw`**: the 64-bit constant, two guest slots. -/
theorem sim_lddw (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {tid : UInt32} {n : Nat} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {d : Fin 10} {imm : UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .lddw d.val.toUInt8 imm)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Lddw b d.val.toUInt8 imm) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (st.vm.pc + 2) (x64RemapOff cb offs (emitX64Lddw b d.val.toUInt8 imm).bytes.size) :=
  sim_pureWrite a base (zones := defaultZoneMap) (fin10_ne10 d) hrel
    (guest_lddw hcu hpc hcold hop) (mask_dstf_hot d) (mask_dstf_cu d) hw wf (pure_lddw _ _ _) ext hat
    (fun hem => x64Spec_emitX64Lddw a.profile defaultZoneMap b _ base _ st.vm d imm hem)

/-- **`endian`**, all six kinds. -/
theorem sim_endian (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {tid : UInt32} {n : Nat} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {k : EndianKind} {d : Fin 10}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .endian k d.val.toUInt8)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Endian b k d.val.toUInt8) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (st.vm.pc + 1) (x64RemapOff cb offs (emitX64Endian b k d.val.toUInt8).bytes.size) :=
  sim_pureWrite a base (zones := defaultZoneMap) (fin10_ne10 d) hrel
    (guest_endian hcu hpc hcold hop) (mask_dstf_hot d) (mask_dstf_cu d) hw wf (pure_endian _ _ _)
    ext hat
    (fun hem => x64Spec_emitX64Endian a.profile defaultZoneMap b _ base _ st.vm k d hem)

/-- No window reload follows a register-register operation: shifts leave `rcx` clobbered only
    when window 1 is not spilled, and the high multiplies leave `rdx` clobbered only when
    window 0 is not spilled. -/
def aluRegNoReload : AluOp → Bool → Bool → Prop
  | .lsh, _, w1 | .rsh, _, w1 | .arsh, _, w1 => w1 = false
  | .uhmul, w0, _ | .shmul, w0, _ => w0 = false
  | _, _, _ => True

theorem alu64RegToBuf_pure (b : CodeBuf) (op : AluOp) (hpure : IsPureAlu64Reg op)
    (d s : Fin 10) (w0 w1 : Bool) (hnr : aluRegNoReload op w0 w1) :
    emitX64Alu64RegToBuf b op d.val.toUInt8 s.val.toUInt8 0 0 w0 w1 =
      (emitX64Alu64RegPure b op (hostReg d) (hostReg s)).1 := by
  have hdm : ¬ 10 ≤ d.val % 256 := by omega
  have hsm : s.val % 256 < 10 := by omega
  have hsm' : ¬ 10 ≤ s.val % 256 := by omega
  cases op <;> first
    | exact hpure.elim
    | (simp only [aluRegNoReload] at hnr
       simp [emitX64Alu64RegToBuf, emitX64Alu64Reg, resolveGuestSrc, reloadWindows,
         emitX64Alu64RegPure, hostRegOf_fin10, hdm, hsm, hsm', hnr])

theorem mask_aluReg_hot (op : AluOp) (d : Fin 10) :
    ((alu64RegPureMask op (hostReg d) &&& hotMask) == alu64RegPureMask op (hostReg d)) = true := by
  cases op <;> (revert d; decide)

theorem mask_aluReg_cu (op : AluOp) (d : Fin 10) :
    ((alu64RegPureMask op (hostReg d) &&& regBit x64Cu.val) == 0) = true := by
  cases op <;> (revert d; decide)

theorem pureAlu64Reg_some (ver : Version) (op : AluOp) (hpure : IsPureAlu64Reg op)
    (x y : UInt64) : ∃ res, evalAlu64 ver op false x y = some res := by
  cases op <;> first | exact hpure.elim | exact ⟨_, rfl⟩

/-- **Register-register 64-bit ALU**, every operation that cannot trap:
    `add sub mul or and xor mov neg lsh rsh arsh uhmul shmul`. -/
theorem sim_alu64Reg (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {tid : UInt32} {n : Nat} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {aop : AluOp} {d s : Fin 10} {w0 w1 : Bool}
    (hpure : IsPureAlu64Reg aop) (hnr : aluRegNoReload aop w0 w1)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Reg aop d.val.toUInt8 s.val.toUInt8)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Alu64RegToBuf b aop d.val.toUInt8 s.val.toUInt8 0 0 w0 w1) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (st.vm.pc + 1)
      (x64RemapOff cb offs
        (emitX64Alu64RegToBuf b aop d.val.toUInt8 s.val.toUInt8 0 0 w0 w1).bytes.size) := by
  obtain ⟨res, hres⟩ := pureAlu64Reg_some ir.version aop hpure
    (st.vm.getReg d.val.toUInt8) (st.vm.getReg s.val.toUInt8)
  rw [alu64RegToBuf_pure b aop hpure d s w0 w1 hnr] at ext ⊢
  refine sim_pureWrite a base (zones := defaultZoneMap)
    (k := alu64RegPureSteps aop (hostReg d == hostReg s)) (fin10_ne10 d) hrel
    (stepPackedIr_alu64Reg hcu hpc hcold hop hres) (mask_aluReg_hot aop d) (mask_aluReg_cu aop d)
    hw wf (pure_alu64RegPure _ _ _ _) ext hat (fun hem => ?_)
  obtain ⟨res', hres', hspec⟩ := x64Spec_emitX64Alu64RegPure a.profile defaultZoneMap ir.version
    b _ base _ st.vm aop hpure d s hem
  have hr : res' = res := Option.some.inj (hres'.symm.trans hres)
  subst hr
  exact hspec

/-! ## Immediate forms -/

/-- Host spec of `OP r64, imm32` for `add`, `or`, `and`, `sub`, `xor` on a guest register. -/
theorem x64Spec_alu64ri32 (prof : Profile) (zones : ZoneMap) (b : CodeBuf) (buf : ByteArray)
    (base : Addr) (off : Nat) (vm : VmState) (xop : X64AluOp) (hnc : xop ≠ .cmp) (d : Fin 10)
    (imm : Int32) (res : UInt64)
    (heval : res.toBitVec = evalX64Alu xop (vm.getReg d.val.toUInt8).toBitVec
      (imm.toBitVec.signExtend 64))
    (hem : EmittedAt b (emitAlu64ri32 b xop (hostReg d) imm) buf off) :
    X64StepSpec prof zones 1 (regBit (hostReg d).val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧
        X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + ((emitAlu64ri32 b xop (hostReg d) imm).bytes.size -
          b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg d.val.toUInt8 res) s') := by
  obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitAlu64ri32_bytes b xop (hostReg d) imm)
  have h1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg d)
    (base := base) (buf := buf) (off := off) (bs := alu64ri32 xop (hostReg d) imm)
    (valFn := fun s => evalX64Alu xop (s.cpu.gpr.get (hostReg d)) (imm.toBitVec.signExtend 64))
    (fun s htf hb => step_alu64ri32 prof s xop hnc (hostReg d) imm htf hb) hsl
  refine h1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
  intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
  rw [hsz]
  refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
    (hostReg_mask_disj_other d flagsBit (by decide)) ?_⟩
  rw [hdst, hrel.2.2 d, heval]

/-- The x86 operation and the guest result of an immediate ALU form emitted as one
    `OP r64, imm32`. -/
def riForm (aop : AluOp) (xop : X64AluOp) (f : UInt64 → UInt64 → UInt64) : Prop :=
  (aop = .add ∧ xop = .add ∧ f = (· + ·)) ∨ (aop = .or ∧ xop = .or ∧ f = (· ||| ·)) ∨
  (aop = .xor ∧ xop = .xor ∧ f = (· ^^^ ·)) ∨ (aop = .and ∧ xop = .and ∧ f = (· &&& ·)) ∨
  (aop = .sub ∧ xop = .sub ∧ f = (· - ·))

/-- **`add`/`or`/`xor`/`and`/`sub` with an immediate**, emitted as one `OP r64, imm32`.
    For `sub` the sBPF version must not swap the operands. -/
theorem sim_alu64Imm_ri (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {tid : UInt32} {n : Nat} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {aop : AluOp} {xop : X64AluOp} {f : UInt64 → UInt64 → UInt64}
    {d : Fin 10} {imm : Int32}
    (hform : riForm aop xop f) (hswap : aop = .sub → ir.version.swapSubImm = false)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm aop d.val.toUInt8 imm)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitAlu64ri32 b xop (hostReg d) imm) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (st.vm.pc + 1) (x64RemapOff cb offs (emitAlu64ri32 b xop (hostReg d) imm).bytes.size) := by
  have hv : evalAlu64 ir.version aop true (st.vm.getReg d.val.toUInt8) (sext32To64 imm) =
      some (f (st.vm.getReg d.val.toUInt8) (sext32To64 imm)) := by
    rcases hform with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [evalAlu64, hswap rfl]
  have hnc : xop ≠ .cmp := by
    rcases hform with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
  have heval : (f (st.vm.getReg d.val.toUInt8) (sext32To64 imm)).toBitVec =
      evalX64Alu xop (st.vm.getReg d.val.toUInt8).toBitVec (imm.toBitVec.signExtend 64) := by
    rw [← sext32To64_toBitVec]
    rcases hform with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
      rfl
  exact sim_pureWrite a base (zones := defaultZoneMap) (fin10_ne10 d) hrel
    (guest_alu64Imm hcu hpc hcold hop hv) (mask_dstf_hot d) (mask_dstf_cu d) hw wf
    (pure_alu64ri32 _ _ _ _) ext hat
    (fun hem => x64Spec_alu64ri32 a.profile defaultZoneMap b _ base _ st.vm xop hnc d imm _
      heval hem)

/-- Writing a register with the value it holds changes nothing the relation sees. -/
theorem x64SimRel_setReg_self {vm : VmState} {s : ZellicX86.State} (h : X64SimRel vm s)
    (d : Fin 10) : X64SimRel (vm.setReg d.val.toUInt8 (vm.getReg d.val.toUInt8)) s :=
  x64SimRel_update_of_frame (zones := defaultZoneMap) (feat := default) h
    (X64Frame.refl _ _ s h.1) (fun _ _ => u32_zero_subset _) (h.2.2 d)

/-- **An immediate form that emits nothing**: `add`/`or`/`xor`/`sub` with immediate `0`. The
    guest register keeps its value and the host takes no step. -/
theorem sim_alu64Imm_zero (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {tid : UInt32} {n : Nat} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {aop : AluOp} {d : Fin 10}
    (hop' : aop = .add ∨ aop = .or ∨ aop = .xor ∨ aop = .sub)
    (hswap : aop = .sub → ir.version.swapSubImm = false)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm aop d.val.toUInt8 0)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (st.vm.pc + 1) (x64RemapOff cb offs b.bytes.size) := by
  have h0 : sext32To64 0 = 0 := by decide
  have hv : evalAlu64 ir.version aop true (st.vm.getReg d.val.toUInt8) (sext32To64 0) =
      some (st.vm.getReg d.val.toUInt8) := by
    rw [h0]
    rcases hop' with rfl | rfl | rfl | rfl
    · simp [evalAlu64]
    · simp [evalAlu64]
    · simp [evalAlu64]
    · simp [evalAlu64, hswap rfl]
  refine ⟨_, ms, 0, guest_alu64Imm hcu hpc hcold hop hv, rfl, rfl,
    by simp [wrote, PackedIrState.setReg, VmState.setReg], rfl, .zero ms,
    boundary_wrote hrel (x64SimRel_setReg_self hrel.1 d) rfl, hat,
    quietFrame (X64Frame.refl a.profile.feat defaultZoneMap ms.1 hrel.1.1) (by decide), rfl, rfl,
    ?_⟩
  exact vmState_getReg_setReg_ne _ d.val.toUInt8 10 _
    (fun h => fin10_ne10 d (by rw [← h]; rfl))

/-- Host spec of `mov` with a sign-extended immediate into a guest register. -/
theorem x64Spec_mov64Imm (prof : Profile) (zones : ZoneMap) (b : CodeBuf) (buf : ByteArray)
    (base : Addr) (off : Nat) (vm : VmState) (d : Fin 10) (imm : Int32)
    (hem : EmittedAt b (emitSext32Compact b (hostReg d) imm) buf off) :
    X64StepSpec prof zones 1 (regBit (hostReg d).val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧
        X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + ((emitSext32Compact b (hostReg d) imm).bytes.size -
          b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg d.val.toUInt8 (sext32To64 imm)) s') := by
  refine (x64Spec_emitSext32Compact prof zones b buf base off (hostReg d) imm hem).conseq
    (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
  intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
  exact ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
    (hostReg_mask_disj_other d flagsBit (by decide)) hdst⟩

/-- **`mov` with an immediate.** -/
theorem sim_alu64Imm_mov (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {tid : UInt32} {n : Nat} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {d : Fin 10} {imm : Int32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm .mov d.val.toUInt8 imm)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitSext32Compact b (hostReg d) imm) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (st.vm.pc + 1) (x64RemapOff cb offs (emitSext32Compact b (hostReg d) imm).bytes.size) :=
  sim_pureWrite a base (zones := defaultZoneMap) (fin10_ne10 d) hrel
    (guest_alu64Imm (v := sext32To64 imm) hcu hpc hcold hop rfl) (mask_dstf_hot d) (mask_dstf_cu d)
    hw wf (pure_sext32 _ _ _) ext hat
    (fun hem => x64Spec_mov64Imm a.profile defaultZoneMap b _ base _ st.vm d imm hem)

/-- **`mul` with an immediate**: one three-operand `IMUL`. -/
theorem sim_alu64Imm_mul (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {tid : UInt32} {n : Nat} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {d : Fin 10} {imm : Int32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm .mul d.val.toUInt8 imm)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitImul64rri32 b (hostReg d) (hostReg d) imm) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (st.vm.pc + 1)
      (x64RemapOff cb offs (emitImul64rri32 b (hostReg d) (hostReg d) imm).bytes.size) :=
  sim_pureWrite a base (zones := defaultZoneMap) (fin10_ne10 d) hrel
    (guest_alu64Imm (v := st.vm.getReg d.val.toUInt8 * sext32To64 imm) hcu hpc hcold hop rfl)
    (mask_dstf_hot d) (mask_dstf_cu d) hw wf (pure_imul64rri32 _ _ _ _) ext hat
    (fun hem => x64Spec_emitX64Alu64ImmPure_mul a.profile defaultZoneMap ir.version b _ base _
      st.vm d imm hem)

/-! ## What `emitX64Alu64ImmToBuf` emits for the covered immediate forms -/

theorem alu64ImmToBuf_ri (ver : Version) (b : CodeBuf) {aop : AluOp} {xop : X64AluOp}
    {f : UInt64 → UInt64 → UInt64} (hform : riForm aop xop f)
    (hswap : aop = .sub → ver.swapSubImm = false) (d : Fin 10) (imm : Int32) (w0 w1 : Bool) :
    emitX64Alu64ImmToBuf ver b aop d.val.toUInt8 imm 0 0 w0 w1 =
      (if imm == 0 ∧ aop ≠ .and then b else emitAlu64ri32 b xop (hostReg d) imm) := by
  have hdm : ¬ 10 ≤ d.val % 256 := by omega
  rcases hform with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · by_cases h : imm == 0 <;>
      simp [emitX64Alu64ImmToBuf, emitX64Alu64Imm, emitX64Alu64ImmPure, reloadWindows,
        hostRegOf_fin10, hdm, h]
  · by_cases h : imm == 0 <;>
      simp [emitX64Alu64ImmToBuf, emitX64Alu64Imm, emitX64Alu64ImmPure, reloadWindows,
        hostRegOf_fin10, hdm, h]
  · by_cases h : imm == 0 <;>
      simp [emitX64Alu64ImmToBuf, emitX64Alu64Imm, emitX64Alu64ImmPure, reloadWindows,
        hostRegOf_fin10, hdm, h]
  · simp [emitX64Alu64ImmToBuf, emitX64Alu64Imm, emitX64Alu64ImmPure, reloadWindows,
      hostRegOf_fin10, hdm]
  · by_cases h : imm == 0 <;>
      simp [emitX64Alu64ImmToBuf, emitX64Alu64Imm, emitX64Alu64ImmPure, reloadWindows,
        hostRegOf_fin10, hdm, h, hswap rfl]

theorem alu64ImmToBuf_mov (ver : Version) (b : CodeBuf) (d : Fin 10) (imm : Int32)
    (w0 w1 : Bool) :
    emitX64Alu64ImmToBuf ver b .mov d.val.toUInt8 imm 0 0 w0 w1 =
      emitSext32Compact b (hostReg d) imm := by
  have hdm : ¬ 10 ≤ d.val % 256 := by omega
  simp [emitX64Alu64ImmToBuf, emitX64Alu64Imm, emitX64Alu64ImmPure, reloadWindows,
    hostRegOf_fin10, hdm]

theorem alu64ImmToBuf_mul (ver : Version) (b : CodeBuf) (d : Fin 10) (imm : Int32)
    (w0 w1 : Bool) :
    emitX64Alu64ImmToBuf ver b .mul d.val.toUInt8 imm 0 0 w0 w1 =
      emitImul64rri32 b (hostReg d) (hostReg d) imm := by
  have hdm : ¬ 10 ≤ d.val % 256 := by omega
  simp [emitX64Alu64ImmToBuf, emitX64Alu64Imm, emitX64Alu64ImmPure, reloadWindows,
    hostRegOf_fin10, hdm]

/-! ## A fragment and its slot simulation -/

/-- A fragment of the IR: which slots, under which slice parameters. -/
abbrev Frag := PackedIrProg → SliceEnv → Nat → IrOpView → Prop

/-- Every slot in the fragment is simulated wherever its bytes sit in the relaxed image. The
    bytes are the ones `emitX64SliceBody` appends to the cursor `b` for this slot, and the
    final buffer `cb` extends the cursor after them. -/
def SlotSim (a : X64Arch) (E : Effect) (base : Addr) (frag : Frag) : Prop :=
  ∀ (b cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) (env : SliceEnv) (tk : EmitTasks)
    (cuCur n : Nat) (ir : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (ms : X64Arch.MachineState),
    frag ir env st.vm.pc (ir.getSlot st.vm.pc) →
    ¬ st.vm.cu ≤ 0 → st.vm.pc < ir.numSlots → st.vm.pc < env.endPc → st.coldMidBlock = false →
    X64Boundary ms.1 st (n + 1) → CodeBufFixupsWf b → X64RelaxFixupsWf cb →
    X64Ext (sliceOp ir env st.vm.pc cuCur tk b).cb cb →
    X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1 →
    SlotStep a E base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan)
      (x64RemapOff cb offs (sliceOp ir env st.vm.pc cuCur tk b).cb.bytes.size)

theorem SlotSim.mono {a : X64Arch} {E : Effect} {base : Addr} {f g : Frag}
    (h : SlotSim a E base f) (hfg : ∀ ir env pc op, g ir env pc op → f ir env pc op) :
    SlotSim a E base g :=
  fun b cb offs tid env tk cuCur n ir sys st ms hg =>
    h b cb offs tid env tk cuCur n ir sys st ms (hfg _ _ _ _ hg)

theorem SlotSim.weaken {a : X64Arch} {E E' : Effect}
    (hE : ∀ st s st' t, E st s st' t → E' st s st' t) {base : Addr} {f : Frag}
    (h : SlotSim a E base f) : SlotSim a E' base f :=
  fun b cb offs tid env tk cuCur n ir sys st ms hf hcu hpc hend hcold hrel hw wf ext hat =>
    (h b cb offs tid env tk cuCur n ir sys st ms hf hcu hpc hend hcold hrel hw wf ext hat).weaken hE

theorem SlotSim.union {a : X64Arch} {E : Effect} {base : Addr} {f g : Frag}
    (hf : SlotSim a E base f) (hg : SlotSim a E base g) :
    SlotSim a E base (fun ir env pc op => f ir env pc op ∨ g ir env pc op) :=
  fun b cb offs tid env tk cuCur n ir sys st ms h =>
    h.elim (hf b cb offs tid env tk cuCur n ir sys st ms)
      (hg b cb offs tid env tk cuCur n ir sys st ms)

/-- The straight-line slots covered so far. The destination and source are guest `r0..r9`. -/
inductive Covered (ir : PackedIrProg) (env : SliceEnv) : IrOpView → Prop where
  | lddw (d : Fin 10) (imm : UInt64) : Covered ir env (.lddw d.val.toUInt8 imm)
  | endian (k : EndianKind) (d : Fin 10) : Covered ir env (.endian k d.val.toUInt8)
  | alu64Reg (aop : AluOp) (d s : Fin 10) : IsPureAlu64Reg aop →
      aluRegNoReload aop env.win0Spilled env.win1Spilled →
      Covered ir env (.alu64Reg aop d.val.toUInt8 s.val.toUInt8)
  | alu64ImmRi (aop : AluOp) (xop : X64AluOp) (f : UInt64 → UInt64 → UInt64) (d : Fin 10)
      (imm : Int32) : riForm aop xop f → (aop = .sub → ir.version.swapSubImm = false) →
      Covered ir env (.alu64Imm aop d.val.toUInt8 imm)
  | mov64Imm (d : Fin 10) (imm : Int32) : Covered ir env (.alu64Imm .mov d.val.toUInt8 imm)
  | mul64Imm (d : Fin 10) (imm : Int32) : Covered ir env (.alu64Imm .mul d.val.toUInt8 imm)

def covered : Frag := fun ir env _ op => Covered ir env op

theorem riForm_noTrap {aop : AluOp} {xop : X64AluOp} {f : UInt64 → UInt64 → UInt64}
    (h : riForm aop xop f) : NoTrap aop := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> trivial

theorem pure_noTrap {aop : AluOp} (h : IsPureAlu64Reg aop) : NoTrap aop := by
  cases aop <;> first | exact h.elim | trivial

theorem riForm_zero {aop : AluOp} {xop : X64AluOp} {f : UInt64 → UInt64 → UInt64}
    (h : riForm aop xop f) (hand : aop ≠ .and) :
    aop = .add ∨ aop = .or ∨ aop = .xor ∨ aop = .sub := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd rfl hand
  · exact Or.inr (Or.inr (Or.inr rfl))

/-! ## The same slots through `emitX64Op`

For the covered straight-line slots the bytes `emitX64Op` appends do not depend on
`blockMaxCu`, `cuBefore`, `forceSlowWin` or `redirect`. The two spill flags matter only for
the register shifts and the high multiplies, where a set flag appends a window reload. -/

theorem emitX64Op_lddw {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks} {b : CodeBuf}
    {pc : Nat} {dst : Sbpf.Reg} {imm : UInt64} {bmax cuB : Nat} {w0 w1 slow : Bool}
    {redirect : Option (UInt32 × Bool)} :
    emitX64Op ir plan ⟨tk, b⟩ pc (.lddw dst imm) bmax cuB w0 w1 slow redirect =
      ⟨tk, emitX64Lddw b dst imm⟩ := rfl

theorem emitX64Op_endian {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks} {b : CodeBuf}
    {pc : Nat} {k : EndianKind} {dst : Sbpf.Reg} {bmax cuB : Nat} {w0 w1 slow : Bool}
    {redirect : Option (UInt32 × Bool)} :
    emitX64Op ir plan ⟨tk, b⟩ pc (.endian k dst) bmax cuB w0 w1 slow redirect =
      ⟨tk, emitX64Endian b k dst⟩ := rfl

theorem emitX64Op_alu64Reg {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks} {b : CodeBuf}
    {pc : Nat} {aop : AluOp} {dst src : Sbpf.Reg} {bmax cuB : Nat} {w0 w1 slow : Bool}
    {redirect : Option (UInt32 × Bool)} (hnt : NoTrap aop) :
    emitX64Op ir plan ⟨tk, b⟩ pc (.alu64Reg aop dst src) bmax cuB w0 w1 slow redirect =
      ⟨tk, emitX64Alu64RegToBuf b aop dst src 0 0 w0 w1⟩ := by
  cases aop <;> first | exact hnt.elim | rfl

theorem emitX64Op_alu64Imm {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks} {b : CodeBuf}
    {pc : Nat} {aop : AluOp} {dst : Sbpf.Reg} {imm : Int32} {bmax cuB : Nat} {w0 w1 slow : Bool}
    {redirect : Option (UInt32 × Bool)} (hnt : NoTrap aop) :
    emitX64Op ir plan ⟨tk, b⟩ pc (.alu64Imm aop dst imm) bmax cuB w0 w1 slow redirect =
      ⟨tk, emitX64Alu64ImmToBuf ir.version b aop dst imm 0 0 w0 w1⟩ := by
  cases aop <;> first | exact hnt.elim | rfl

/-- `ja` through `emitX64Op`: the refund is `blockMaxCu - min blockMaxCu (cuBefore + 1)` and
    the branch form depends on the bound offset of the target; `redirect` is not consulted. -/
theorem emitX64Op_ja {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks} {b : CodeBuf}
    {pc : Nat} {off : Int16} {bmax cuB : Nat} {w0 w1 slow : Bool}
    {redirect : Option (UInt32 × Bool)} :
    ∃ target : UInt32, emitX64Op ir plan ⟨tk, b⟩ pc (.ja off) bmax cuB w0 w1 slow redirect =
      ⟨tk, emitBranchWithOptionalRefund b none
        (resolveJumpTarget tk.targets (jumpTargetPc pc off)) (bmax - min bmax (cuB + 1)) target⟩ :=
  ⟨_, rfl⟩

/-- **Every covered slot is simulated at the bytes `emitX64Op` emits for it**, for any block
    debit, any consumed-debit count, either slow-window mode and any redirect. -/
theorem sim_emitX64Op_covered (a : X64Arch) (base : Addr) (b cb : CodeBuf)
    (offs : Array UInt32) (tid : UInt32) (env : SliceEnv) (tk : EmitTasks) (bmax cuB : Nat)
    (slow : Bool) (redirect : Option (UInt32 × Bool)) (n : Nat) (ir : PackedIrProg)
    (sys : SyscallHandler) (st : PackedIrState) (ms : X64Arch.MachineState)
    (hfrag : Covered ir env (ir.getSlot st.vm.pc))
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir env.plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB
      env.win0Spilled env.win1Spilled slow redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan)
      (x64RemapOff cb offs (emitX64Op ir env.plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB
        env.win0Spilled env.win1Spilled slow redirect).cb.bytes.size) := by
  generalize hop : ir.getSlot st.vm.pc = op at hfrag ext ⊢
  cases hfrag with
  | lddw d imm =>
    rw [emitX64Op_lddw] at ext ⊢
    exact sim_lddw a base hcu hpc hcold hop hrel hw wf ext hat
  | endian k d =>
    rw [emitX64Op_endian] at ext ⊢
    exact sim_endian a base hcu hpc hcold hop hrel hw wf ext hat
  | alu64Reg aop d s hpure hnr =>
    rw [emitX64Op_alu64Reg (pure_noTrap hpure)] at ext ⊢
    exact sim_alu64Reg a base hpure hnr hcu hpc hcold hop hrel hw wf ext hat
  | alu64ImmRi aop xop f d imm hform hswap =>
    rw [emitX64Op_alu64Imm (riForm_noTrap hform)] at ext ⊢
    dsimp only at ext ⊢
    rw [alu64ImmToBuf_ri ir.version b hform hswap d imm] at ext ⊢
    by_cases hz : imm == 0 ∧ aop ≠ .and
    · rw [ite_eq_left hz] at ext ⊢
      have himm : imm = 0 := beq_iff_eq.mp hz.1
      subst himm
      exact sim_alu64Imm_zero a base (riForm_zero hform hz.2) hswap hcu hpc hcold hop hrel hat
    · rw [ite_eq_right hz] at ext ⊢
      exact sim_alu64Imm_ri a base hform hswap hcu hpc hcold hop hrel hw wf ext hat
  | mov64Imm d imm =>
    rw [emitX64Op_alu64Imm (aop := .mov) trivial] at ext ⊢
    dsimp only at ext ⊢
    rw [alu64ImmToBuf_mov] at ext ⊢
    exact sim_alu64Imm_mov a base hcu hpc hcold hop hrel hw wf ext hat
  | mul64Imm d imm =>
    rw [emitX64Op_alu64Imm (aop := .mul) trivial] at ext ⊢
    dsimp only at ext ⊢
    rw [alu64ImmToBuf_mul] at ext ⊢
    exact sim_alu64Imm_mul a base hcu hpc hcold hop hrel hw wf ext hat

/-- For a covered slot `emitX64SliceBody` emits what `emitX64Op` emits. -/
theorem sliceOp_covered {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat} {tk : EmitTasks}
    {b : CodeBuf} (hend : pc < env.endPc) (hc : Covered ir env (ir.getSlot pc)) :
    sliceOp ir env pc cuCur tk b =
      emitX64Op ir env.plan ⟨tk, b⟩ pc (ir.getSlot pc) env.blockMaxCu cuCur env.win0Spilled
        env.win1Spilled env.forceSlowWin none := by
  generalize hop : ir.getSlot pc = op at hc ⊢
  cases hc with
  | lddw d imm => rw [sliceOp_lddw hend hop, emitX64Op_lddw]
  | endian k d => rw [sliceOp_endian hend hop, emitX64Op_endian]
  | alu64Reg aop d s hpure hnr =>
    rw [sliceOp_alu64Reg hend (pure_noTrap hpure) hop, emitX64Op_alu64Reg (pure_noTrap hpure)]
  | alu64ImmRi aop xop f d imm hform hswap =>
    rw [sliceOp_alu64Imm hend (riForm_noTrap hform) hop,
      emitX64Op_alu64Imm (riForm_noTrap hform)]
  | mov64Imm d imm =>
    rw [sliceOp_alu64Imm (aop := .mov) hend trivial hop, emitX64Op_alu64Imm (aop := .mov) trivial]
  | mul64Imm d imm =>
    rw [sliceOp_alu64Imm (aop := .mul) hend trivial hop, emitX64Op_alu64Imm (aop := .mul) trivial]

/-- **Every covered slot is simulated** at the bytes `emitX64SliceBody` emits for it: the
    instance of `sim_emitX64Op_covered` at the slice's own arguments. -/
theorem slotSim_covered (a : X64Arch) (base : Addr) :
    SlotSim a (Quiet a.profile.feat) base covered := by
  intro b cb offs tid env tk cuCur n ir sys st ms hfrag hcu hpc hend hcold hrel hw wf ext hat
  rw [sliceOp_covered hend hfrag] at ext ⊢
  exact sim_emitX64Op_covered a base b cb offs tid env tk env.blockMaxCu cuCur env.forceSlowWin
    none n ir sys st ms hfrag hcu hpc hcold hrel hw wf ext hat

/-! ## A slice -/

theorem opSlotAdvance_eq_slotSpan (op : IrOpView) : opSlotAdvance op = op.slotSpan := by
  cases op <;> rfl

/-- Slots from `pc` up to `pcEnd`, `len` of them, each in the fragment, each emitted by
    `emitX64SliceBody` from a cursor the final buffer extends, each starting at the byte
    offset where the previous one ended. Offsets are those of the buffer before relaxation;
    the host stands at their images under `x64RemapOff`. -/
inductive Laid (frag : Frag) (ir : PackedIrProg) (env : SliceEnv) (cb : CodeBuf) :
    Nat → Nat → Nat → Nat → Nat → Prop where
  | nil (pc off : Nat) : Laid frag ir env cb pc off pc off 0
  | cons {b : CodeBuf} {tk : EmitTasks} {cuCur pc pcEnd offEnd len : Nat} :
      frag ir env pc (ir.getSlot pc) → pc < ir.numSlots → pc < env.endPc →
      CodeBufFixupsWf b →
      X64Ext (sliceOp ir env pc cuCur tk b).cb cb →
      Laid frag ir env cb (pc + (ir.getSlot pc).slotSpan)
        (sliceOp ir env pc cuCur tk b).cb.bytes.size pcEnd offEnd len →
      Laid frag ir env cb pc b.bytes.size pcEnd offEnd (len + 1)

/-- One slot emitted from any well-formed cursor is a layout of length one in any buffer
    extending the result. -/
theorem Laid.single {frag : Frag} {ir : PackedIrProg} {env : SliceEnv} {b cb : CodeBuf}
    {tk : EmitTasks} {cuCur pc : Nat} (hfrag : frag ir env pc (ir.getSlot pc))
    (hlt : pc < ir.numSlots) (hend : pc < env.endPc) (hw : CodeBufFixupsWf b)
    (ext : X64Ext (sliceOp ir env pc cuCur tk b).cb cb) :
    Laid frag ir env cb pc b.bytes.size (pc + (ir.getSlot pc).slotSpan)
      (sliceOp ir env pc cuCur tk b).cb.bytes.size 1 :=
  .cons hfrag hlt hend hw ext (.nil _ _)

/-- Layouts concatenate. -/
theorem Laid.append {frag : Frag} {ir : PackedIrProg} {env : SliceEnv} {cb : CodeBuf}
    {pc off pcMid offMid len₁ : Nat} (h₁ : Laid frag ir env cb pc off pcMid offMid len₁) :
    ∀ {pcEnd offEnd len₂ : Nat}, Laid frag ir env cb pcMid offMid pcEnd offEnd len₂ →
      Laid frag ir env cb pc off pcEnd offEnd (len₂ + len₁) := by
  induction h₁ with
  | nil _ _ => exact fun h₂ => h₂
  | cons hfrag hlt hend hw ext _ ih => exact fun h₂ => .cons hfrag hlt hend hw ext (ih h₂)

/-- A layout survives every later extension of the buffer. -/
theorem Laid.extend {frag : Frag} {ir : PackedIrProg} {env : SliceEnv} {cb cb' : CodeBuf}
    (hcb : X64Ext cb cb') {pc off pcEnd offEnd len : Nat}
    (h : Laid frag ir env cb pc off pcEnd offEnd len) :
    Laid frag ir env cb' pc off pcEnd offEnd len := by
  induction h with
  | nil _ _ => exact .nil _ _
  | cons hfrag hlt hend hw ext _ ih => exact .cons hfrag hlt hend hw (ext.trans hcb) ih

/-- A layout in a larger fragment. -/
theorem Laid.mono {f g : Frag} (hfg : ∀ ir env pc op, f ir env pc op → g ir env pc op)
    {ir : PackedIrProg} {env : SliceEnv} {cb : CodeBuf} {pc off pcEnd offEnd len : Nat}
    (h : Laid f ir env cb pc off pcEnd offEnd len) :
    Laid g ir env cb pc off pcEnd offEnd len := by
  induction h with
  | nil _ _ => exact .nil _ _
  | cons hfrag hlt hend hw ext _ ih => exact .cons (hfg _ _ _ _ hfrag) hlt hend hw ext ih

/-- **Slice induction.** For any fragment with a slot simulation and any contiguous layout
    of `len` slots, a funded boundary with `n + len` units of debit left runs to the
    boundary after the slice with `n` left; the guest takes exactly `len` continuing steps. -/
theorem sim_run (a : X64Arch) {E : Effect} {I : PackedIrState → ZellicX86.State → Prop}
    (hE : ∀ st s st' t, E st s st' t → I st s → I st' t)
    {base : Addr} {frag : Frag} (hsim : SlotSim a E base frag)
    {ir : PackedIrProg} {env : SliceEnv} {cb : CodeBuf} (offs : Array UInt32) (tid : UInt32)
    (wf : X64RelaxFixupsWf cb) (sys : SyscallHandler) {pc off pcEnd offEnd len : Nat}
    (lay : Laid frag ir env cb pc off pcEnd offEnd len) :
    ∀ (n : Nat) (st : PackedIrState) (ms : X64Arch.MachineState),
      st.vm.pc = pc → st.coldMidBlock = false →
      ((n + len : Nat) : Int) ≤ st.vm.cu.toInt →
      X64Boundary ms.1 st (n + len) →
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs off) ms.1 →
      I st ms.1 →
      ∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat),
        ContPath ir sys (fun q => frag ir env q (ir.getSlot q)) len st st' ∧
        st'.vm.pc = pcEnd ∧ st'.coldMidBlock = false ∧
        st'.vm.cu.toInt = st.vm.cu.toInt - len ∧
        StepN a.machine k ms mt ∧ X64Boundary mt.1 st' n ∧
        X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
          (x64RemapOff cb offs offEnd) mt.1 ∧ I st' mt.1 := by
  induction lay with
  | nil pc off =>
    intro n st ms hpc hcold _ hrel hat hI
    exact ⟨st, ms, 0, .refl st, hpc, hcold, by simp, .zero ms, hrel, hat, hI⟩
  | @cons b tk cuCur pc pcEnd offEnd len hfrag hlt hend hw ext _ ih =>
    intro n st ms hpc hcold hfund hrel hat hI
    subst hpc
    have hcu : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := n + len) hfund
    obtain ⟨st1, m1, k1, hstep, hpc1, hcu1, _, hcold1, hrun1, hrel1, hat1, heff⟩ :=
      hsim b cb offs tid env tk cuCur (n + len) ir sys st ms hfrag hcu hlt hend hcold hrel hw wf
        ext hat
    have hcuInt : st1.vm.cu.toInt = st.vm.cu.toInt - 1 := by
      rw [hcu1]; exact cu_pred_toInt (by omega)
    obtain ⟨st', mt, k, hpath, hpcE, hcoldE, hcuE, hrun, hrelE, hatE, hIE⟩ :=
      ih n st1 m1 hpc1 hcold1 (by omega) hrel1 hat1 (hE _ _ _ _ heff hI)
    exact ⟨st', mt, k1 + k, .step hfrag hstep hpath, hpcE, hcoldE, by omega,
      hrun1.trans hrun, hrelE, hatE, hIE⟩

/-! ## Block entry -/

/-- `SUB r64, imm32` with the flags of the subtraction. -/
theorem step_sub64ri32_flags (prof : Profile) (s : ZellicX86.State) (dst : X64Reg) (imm : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64ri32 .sub dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add (alu64ri32 .sub dst imm).length)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst - imm.toBitVec.signExtend 64))
        (fun f' =>
          let x := s.cpu.gpr.get dst
          let y := imm.toBitVec.signExtend 64
          f' = { s.cpu.rflags with rf := false }.arith (x - y)
                 (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64ri32 prof.feat f .sub dst imm) ?_
  have hsext := decode_sext32_64_toNat imm.toUInt32
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩, ?_⟩⟩
  · simp [hsext]
  · simp [hsext]

theorem ofUInt32_sext64 (c : UInt32) (h : c.toNat < 2 ^ 31) :
    (Int32.ofUInt32 c).toBitVec.signExtend 64 = BitVec.ofNat 64 c.toNat := by
  have hc : Int32.ofUInt32 c = Int32.ofInt (c.toNat : Int) := by
    apply Int32.toBitVec_inj.mp
    change c.toBitVec = BitVec.ofInt 32 (c.toNat : Int)
    rw [BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt c.toBitVec.isLt).symm
  rw [hc]
  exact int32_ofNat_lt31_sext64 c.toNat h

theorem ofNat_toInt_of_lt (n : Nat) (h : n < 2 ^ 31) : (BitVec.ofNat 64 n).toInt = (n : Int) := by
  rw [BitVec.toInt_ofNat']
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem hotMask_ne_cu (reg : X64Reg) (h : ((hotMask &&& regBit reg.val) == 0) = true) :
    x64Cu ≠ reg := by
  revert reg; decide

/-- **The block debit.** `sub r15, cost; jl ooc` from the block-entry boundary: the whole
    block is debited and the host continues at the first slot iff the guest can pay; otherwise
    it stands at the image offset `j` of the out-of-compute target. In both cases the meter
    holds the guest's units less `cost`, and no other register moves. The `jl` may have been relaxed to either width. -/
theorem sim_header (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {tid ooc : UInt32} {j : Nat} {st : PackedIrState} {ms : X64Arch.MachineState}
    (cost : UInt32) (hcost : cost.toNat < 2 ^ 31)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)) .l ooc) cb)
    (hsize : cb.bytes.size < 2 ^ 31)
    (site : X64RelaxedJccAt (finalizeX64CodeBuf cb offs tid).1 .l
      (x64RemapOff cb offs (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)).bytes.size)
      (x64RemapOff cb offs
        (emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)) .l ooc).bytes.size)
      j)
    (hj : j < (finalizeX64CodeBuf cb offs tid).1.size)
    (himg : (finalizeX64CodeBuf cb offs tid).1.size < 2 ^ 31)
    (hrel : X64Boundary ms.1 st 0)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ mt, StepN a.machine 2 ms mt ∧ X64Boundary mt.1 st cost.toNat ∧
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
        (if st.vm.cu.toInt < cost.toNat then j
         else x64RemapOff cb offs
           (emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)) .l ooc).bytes.size)
        mt.1 ∧
      (X64Frame a.profile.feat defaultZoneMap hotMask 0 ms.1 mt.1 ∧ ∀ r, r ≠ x64Cu → mt.1.cpu.gpr.get r = ms.1.cpu.gpr.get r) := by
  generalize hb1 : emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost) = b1 at ext site ⊢
  generalize hb2 : emitJccRelaxFixup b1 .l ooc = b2 at ext site ⊢
  have hpure : b1.fixups = b.fixups ∧ b.bytes.size ≤ b1.bytes.size := by
    rw [← hb1]; exact pure_alu64ri32 _ _ _ _
  have hle12 : b1.bytes.size + 2 ≤ b2.bytes.size := by
    rw [← hb2]
    have h1 : ((b1.emitU8 0x0F).emitU8 ((0x80 + X64Cond.l.code).toUInt8)).bytes.size =
        b1.bytes.size + 2 := by
      change ((b1.bytes.push 0x0F).push _).size = _
      rw [ByteArray.size_push, ByteArray.size_push]
    have h2 := (CodeBuf.isPrefix_emitRel32Fixup
      ((b1.emitU8 0x0F).emitU8 ((0x80 + X64Cond.l.code).toUInt8)) ooc fixupKindJccRelax).1
    change _ ≤ (((b1.emitU8 0x0F).emitU8 ((0x80 + X64Cond.l.code).toUInt8)).emitRel32Fixup ooc
      fixupKindJccRelax).bytes.size
    omega
  have hb2le : b2.bytes.size ≤ cb.bytes.size := ext.bytes.1
  have ext1 : X64Ext b1 cb := by
    have h := X64Ext.emitJccRelaxFixup b1 .l ooc (by omega)
    rw [hb2] at h
    exact h.trans ext
  obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw hpure.1 hpure.2 ext1 wf
  have hbytes1 : b1.bytes = CodeBuf.pushBytes b.bytes
      ((alu64ri32 .sub x64Cu (Int32.ofUInt32 cost)).map byteToU8) := by
    rw [← hb1]; exact emitAlu64ri32_bytes b .sub x64Cu (Int32.ofUInt32 cost)
  obtain ⟨hcode, hsz⟩ := hem.to_bytesAt hat.2 hbytes1
  have htf : ms.1.cpu.rflags.tf = false := hrel.1.1
  have hx : ms.1.cpu.gpr.get x64Cu = st.vm.cu.toBitVec := by
    rw [hrel.2]; simp
  have hy : (Int32.ofUInt32 cost).toBitVec.signExtend 64 = BitVec.ofNat 64 cost.toNat :=
    ofUInt32_sext64 cost hcost
  have hfallLt : x64RemapOff cb offs b2.bytes.size < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (x64RemapOff_le_self _ _ _) (by omega)
  have exec : ExecSteps a.profile (1 + 1) ms.1 (fun s' =>
      ∃ s1, StateAtFlags ms.1 s1
          (ms.1.cpu.rip.add (alu64ri32 .sub x64Cu (Int32.ofUInt32 cost)).length)
          (ms.1.cpu.gpr.set x64Cu (ms.1.cpu.gpr.get x64Cu -
            (Int32.ofUInt32 cost).toBitVec.signExtend 64))
          (fun f' => f' = { ms.1.cpu.rflags with rf := false }.arith
            (ms.1.cpu.gpr.get x64Cu - (Int32.ofUInt32 cost).toBitVec.signExtend 64)
            (borrowSub (ms.1.cpu.gpr.get x64Cu) ((Int32.ofUInt32 cost).toBitVec.signExtend 64) false)
            (overflowSub (ms.1.cpu.gpr.get x64Cu) ((Int32.ofUInt32 cost).toBitVec.signExtend 64)
              (ms.1.cpu.gpr.get x64Cu - (Int32.ofUInt32 cost).toBitVec.signExtend 64))
            (auxSub (ms.1.cpu.gpr.get x64Cu) ((Int32.ofUInt32 cost).toBitVec.signExtend 64) false)) ∧
        StateAt s1 s'
          (if { s1.cpu.rflags with rf := false }.cond X64Cond.l.code then base.add j
           else base.add (x64RemapOff cb offs b2.bytes.size)) s1.cpu.gpr) := by
    refine ExecSteps.trans
      (step_sub64ri32_flags a.profile ms.1 x64Cu (Int32.ofUInt32 cost) htf
        (by rw [hat.1]; exact hcode)) (fun s1 h1 => ?_)
    have hload1 : CodeBuf.LoadedX64 a.profile.feat s1 base (finalizeX64CodeBuf cb offs tid).1 :=
      loadedX64_of_same_mem_pkru hat.2 (by rw [h1.base.proc_eq]) h1.base.pkru_eq
    have hrip1 : s1.cpu.rip = base.add (x64RemapOff cb offs b1.bytes.size) := by
      rw [h1.base.rip_eq, hat.1, addr_add_add, hoff, hsz]
    exact (jcc_either_rel8_or_rel32_spec a.profile s1 base _ .l _ _ j hload1 hrip1
      h1.base.tf_false (fun _ => (hload1 j hj).1) hfallLt (by omega) site).mono
      (fun s' h2 => ⟨s1, h1, h2⟩)
  obtain ⟨mt, hstep, s1, h1, h2⟩ := a.of_execSteps exec ms.2
  have htaken : ({ s1.cpu.rflags with rf := false } : Rflags).cond X64Cond.l.code =
      decide (st.vm.cu.toInt < cost.toNat) := by
    rw [rflags_cond_rf_false, h1.flags]
    change (Rflags.arith _ _ _ _ _).cond 12 = _
    rw [rflags_cond_l_sub (by omega), hx, hy, ofNat_toInt_of_lt cost.toNat hcost]
    rfl
  have hgpr : mt.1.cpu.gpr = ms.1.cpu.gpr.set x64Cu (ms.1.cpu.gpr.get x64Cu -
      (Int32.ofUInt32 cost).toBitVec.signExtend 64) := by
    rw [h2.gprs_eq, h1.base.gprs_eq]
  have hproc : mt.1.proc = ms.1.proc := h2.proc_eq.trans h1.base.proc_eq
  have hpk : mt.1.cpu.pkru = ms.1.cpu.pkru := h2.pkru_eq.trans h1.base.pkru_eq
  refine ⟨mt, hstep, ⟨⟨h2.tf_false, hrel.1.2.1, fun i => ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hgpr, gprs_get_set_ne _ (hostReg_ne_x64Cu i).symm]
    exact hrel.1.2.2 i
  · rw [hgpr, gprs_get_set_self, hx, hy]
  · rw [h2.rip_eq, htaken]
    by_cases hlt : st.vm.cu.toInt < cost.toNat <;> simp [hlt]
  · exact loadedX64_of_same_mem_pkru hat.2 (by rw [hproc]) hpk
  · refine ⟨?_, fun r hr => by rw [hgpr, gprs_get_set_ne _ hr.symm]⟩
    refine X64Frame.of_proc_eq h2.tf_false hpk hproc (h2.vec_eq.trans h1.base.vec_eq)
      (h2.thread_eq.trans h1.base.thread_eq) (h2.acdf_eq.trans h1.base.acdf_eq) (fun reg hreg => ?_)
      (fun h0 => absurd h0 (by decide))
    rw [hgpr, gprs_get_set_ne _ (hotMask_ne_cu reg hreg)]

/-- **A funded block prefix.** Debit plus any laid-out slice of a fragment with a slot
    simulation: from the block-entry boundary of a guest that can pay the block's debit
    `n + len`, the host reaches the boundary after `len` slots with `n` left. -/
theorem sim_block (a : X64Arch) {E : Effect} {I : PackedIrState → ZellicX86.State → Prop}
    (hE : ∀ st s st' t, E st s st' t → I st s → I st' t)
    (hQ : ∀ st s t, X64Frame a.profile.feat defaultZoneMap hotMask 0 s t → I st s → I st t)
    {base : Addr} {frag : Frag} (hsim : SlotSim a E base frag)
    {ir : PackedIrProg} {env : SliceEnv} {b cb : CodeBuf} {offs : Array UInt32}
    {tid ooc : UInt32} (sys : SyscallHandler) {j pcEnd offEnd len n : Nat}
    {st : PackedIrState} {ms : X64Arch.MachineState}
    (cost : UInt32) (hcost : cost.toNat = n + len) (hcost31 : cost.toNat < 2 ^ 31)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)) .l ooc) cb)
    (hsize : cb.bytes.size < 2 ^ 31)
    (site : X64RelaxedJccAt (finalizeX64CodeBuf cb offs tid).1 .l
      (x64RemapOff cb offs (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)).bytes.size)
      (x64RemapOff cb offs
        (emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)) .l ooc).bytes.size)
      j)
    (hj : j < (finalizeX64CodeBuf cb offs tid).1.size)
    (himg : (finalizeX64CodeBuf cb offs tid).1.size < 2 ^ 31)
    (lay : Laid frag ir env cb st.vm.pc
      (emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)) .l ooc).bytes.size
      pcEnd offEnd len)
    (hcold : st.coldMidBlock = false)
    (hfund : (cost.toNat : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st 0)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hI : I st ms.1) :
    ∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat),
      ContPath ir sys (fun q => frag ir env q (ir.getSlot q)) len st st' ∧
      st'.vm.pc = pcEnd ∧ st'.coldMidBlock = false ∧
      st'.vm.cu.toInt = st.vm.cu.toInt - len ∧
      StepN a.machine k ms mt ∧ X64Boundary mt.1 st' n ∧
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs offEnd) mt.1 ∧ I st' mt.1 := by
  obtain ⟨m0, hrun0, hrel0, hat0, hq0, -⟩ :=
    sim_header a base cost hcost31 hw wf ext hsize site hj himg hrel hat
  rw [ite_eq_right (by omega)] at hat0
  rw [hcost] at hrel0 hfund
  obtain ⟨st', mt, k, hpath, hpcE, hcoldE, hcuE, hrun, hrelE, hatE, hIE⟩ :=
    sim_run a hE hsim offs tid wf sys lay n st m0 rfl hcold hfund hrel0 hat0 (hQ _ _ _ hq0 hI)
  exact ⟨st', mt, 2 + k, hpath, hpcE, hcoldE, hcuE, hrun0.trans hrun, hrelE, hatE, hIE⟩

/-! ## Block terminators -/

/-- **`ja`.** `emitBranchWithOptionalRefund` first returns the `refund` units of the block
    debit the block did not consume (`add r15, refund`, nothing when `refund = 0`), then
    jumps. The jump stands at the cursor after the refund and reaches image offset `j` in
    either relaxed width. The slot ends its block with no debit outstanding. -/
theorem sim_ja (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32} {tid : UInt32}
    {j fall refund : Nat} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {off : Int16}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .ja off)
    (hrefund : refund < 2 ^ 31)
    (hrel : X64Boundary ms.1 st (refund + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (if refund == 0 then b
      else emitAlu64ri32 b .add x64Cu (Int32.ofInt refund)) cb)
    (site : X64RelaxedJmpAt (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs (if refund == 0 then b
        else emitAlu64ri32 b .add x64Cu (Int32.ofInt refund)).bytes.size) fall j)
    (hj : j < (finalizeX64CodeBuf cb offs tid).1.size)
    (himg : (finalizeX64CodeBuf cb offs tid).1.size < 2 ^ 31) (hfall : fall < 2 ^ 31)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms 0
      (jumpTargetPc st.vm.pc off) j := by
  have guest : stepPackedIr ir sys st = .cont (charged st (jumpTargetPc st.vm.pc off)) :=
    guest_ja hcu hpc hcold hop
  have htf : ms.1.cpu.rflags.tf = false := hrel.1.1
  by_cases hz : refund = 0
  · subst hz
    simp only [beq_self_eq_true, ↓reduceIte] at ext site
    obtain ⟨mt, hstep, h2⟩ := a.of_execSteps
      (jmp_either_rel8_or_rel32_spec a.profile ms.1 base _ _ _ j hat.2 hat.1 htf (hat.2 j hj).1
        hfall (by omega) site) ms.2
    have hsim : X64SimRel st.vm mt.1 :=
      ⟨h2.tf_false, hrel.1.2.1, fun i => by rw [h2.gprs_eq]; exact hrel.1.2.2 i⟩
    exact ⟨_, mt, 1, guest, rfl, rfl, rfl, rfl, hstep,
      boundary_charged hrel hsim (by rw [h2.gprs_eq]),
      ⟨h2.rip_eq, loadedX64_of_same_mem_pkru hat.2 (by rw [h2.proc_eq]) h2.pkru_eq⟩,
      quietFrame (zones := defaultZoneMap) (m := flagsBit)
        (x64Frame_of_stateAt_mask h2 (fun _ _ => rfl) (by decide)) (by decide), rfl, rfl, rfl⟩
  · have hne : (refund == 0) = false := beq_eq_false_iff_ne.mpr hz
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at ext site
    generalize hb1 : emitAlu64ri32 b .add x64Cu (Int32.ofInt refund) = b1 at ext site
    have hpure : b1.fixups = b.fixups ∧ b.bytes.size ≤ b1.bytes.size := by
      rw [← hb1]; exact pure_alu64ri32 _ _ _ _
    obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw hpure.1 hpure.2 ext wf
    have hbytes1 : b1.bytes = CodeBuf.pushBytes b.bytes
        ((alu64ri32 .add x64Cu (Int32.ofInt refund)).map byteToU8) := by
      rw [← hb1]; exact emitAlu64ri32_bytes b .add x64Cu (Int32.ofInt refund)
    obtain ⟨hcode, hsz⟩ := hem.to_bytesAt hat.2 hbytes1
    have exec : ExecSteps a.profile (1 + 1) ms.1 (fun s' =>
        ∃ s1, StateAt ms.1 s1 (ms.1.cpu.rip.add (alu64ri32 .add x64Cu (Int32.ofInt refund)).length)
            (ms.1.cpu.gpr.set x64Cu (evalX64Alu .add (ms.1.cpu.gpr.get x64Cu)
              ((Int32.ofInt refund).toBitVec.signExtend 64))) ∧
          StateAt s1 s' (base.add j) s1.cpu.gpr) := by
      refine ExecSteps.trans
        (step_alu64ri32 a.profile ms.1 .add (by decide) x64Cu (Int32.ofInt refund) htf
          (by rw [hat.1]; exact hcode)) (fun s1 h1 => ?_)
      have hload1 : CodeBuf.LoadedX64 a.profile.feat s1 base (finalizeX64CodeBuf cb offs tid).1 :=
        loadedX64_of_same_mem_pkru hat.2 (by rw [h1.proc_eq]) h1.pkru_eq
      have hrip1 : s1.cpu.rip = base.add (x64RemapOff cb offs b1.bytes.size) := by
        rw [h1.rip_eq, hat.1, addr_add_add, hoff, hsz]
      exact (jmp_either_rel8_or_rel32_spec a.profile s1 base _ _ _ j hload1 hrip1 h1.tf_false
        (hload1 j hj).1 hfall (by omega) site).mono (fun s' h2 => ⟨s1, h1, h2⟩)
    obtain ⟨mt, hstep, s1, h1, h2⟩ := a.of_execSteps exec ms.2
    have hgpr : mt.1.cpu.gpr = ms.1.cpu.gpr.set x64Cu (ms.1.cpu.gpr.get x64Cu +
        (Int32.ofInt refund).toBitVec.signExtend 64) := by
      rw [h2.gprs_eq, h1.gprs_eq]; rfl
    have hproc : mt.1.proc = ms.1.proc := h2.proc_eq.trans h1.proc_eq
    have hpk : mt.1.cpu.pkru = ms.1.cpu.pkru := h2.pkru_eq.trans h1.pkru_eq
    have hsim : X64SimRel st.vm mt.1 :=
      ⟨h2.tf_false, hrel.1.2.1, fun i => by
        rw [hgpr, gprs_get_set_ne _ (hostReg_ne_x64Cu i).symm]; exact hrel.1.2.2 i⟩
    have hmeter : mt.1.cpu.gpr.get x64Cu = (st.vm.cu - 1).toBitVec - BitVec.ofNat 64 0 := by
      rw [hgpr, gprs_get_set_self, hrel.2, int32_ofNat_lt31_sext64 refund hrefund,
        Arm64OpSim.cu_refund_step st.vm.cu refund, BitVec.sub_add_cancel]
      simp
    refine ⟨_, mt, 1 + 1, guest, rfl, rfl, rfl, rfl, hstep,
      ⟨x64SimRel_of_regs hsim rfl, hmeter⟩,
      ⟨h2.rip_eq, loadedX64_of_same_mem_pkru hat.2 (by rw [hproc]) hpk⟩, ?_, rfl, rfl, rfl⟩
    refine X64Frame.of_proc_eq h2.tf_false hpk hproc (h2.vec_eq.trans h1.vec_eq)
      (h2.thread_eq.trans h1.thread_eq) (h2.acdf_eq.trans h1.acdf_eq) (fun reg hreg => ?_)
      (fun h0 => absurd h0 (by decide))
    rw [hgpr, gprs_get_set_ne _ (hotMask_ne_cu reg hreg)]

/-! ## From a funded block to the CFG trace -/

/-- The boundary relation on machine states: a host state and its oracle position. -/
def Bnd : X64Arch.MachineState → PackedIrState → Nat → Prop :=
  fun ms st n => X64Boundary ms.1 st n

/-- **Interior of a block as a trace.** A laid-out slice of slots that do not end an emission
    unit is a run of `step_cont` constructors in front of whatever trace the state after the
    slice has. -/
theorem trace_run (a : X64Arch) {E : Effect} {I : PackedIrState → ZellicX86.State → Prop}
    (hE : ∀ st s st' t, E st s st' t → I st s → I st' t)
    {base : Addr} {frag : Frag} (hsim : SlotSim a E base frag)
    {ir : PackedIrProg} {plan : MachPlan} {env : SliceEnv} {cb : CodeBuf} (offs : Array UInt32)
    (tid : UInt32) (wf : X64RelaxFixupsWf cb) (sys : SyscallHandler)
    {entry : PackedIrState → X64Arch.MachineState → Prop}
    {halt : ExitCode → VmState → X64Arch.MachineState → Prop}
    (hmid : ∀ q, frag ir env q (ir.getSlot q) → machPlanEndsUnit ir plan q = false)
    {pc off pcEnd offEnd len : Nat} (lay : Laid frag ir env cb pc off pcEnd offEnd len) :
    ∀ (n : Nat) (st : PackedIrState) (ms : X64Arch.MachineState),
      st.vm.pc = pc → st.coldMidBlock = false →
      ((n + len : Nat) : Int) ≤ st.vm.cu.toInt →
      X64Boundary ms.1 st (n + len) →
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs off) ms.1 →
      I st ms.1 →
      (∀ (st' : PackedIrState) (mt : X64Arch.MachineState), st'.vm.pc = pcEnd →
        st'.coldMidBlock = false → st'.vm.cu.toInt = st.vm.cu.toInt - len →
        X64Boundary mt.1 st' n →
        X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
          (x64RemapOff cb offs offEnd) mt.1 → I st' mt.1 →
        CfgTrace a.machine Bnd ir plan sys entry halt n st' mt) →
      CfgTrace a.machine Bnd ir plan sys entry halt (n + len) st ms := by
  induction lay with
  | nil pc off =>
    intro n st ms hpc hcold _ hrel hat hI kont
    exact kont st ms hpc hcold (by simp) hrel hat hI
  | @cons b tk cuCur pc pcEnd offEnd len hfrag hlt hend hw ext _ ih =>
    intro n st ms hpc hcold hfund hrel hat hI kont
    subst hpc
    have hcu : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := n + len) hfund
    obtain ⟨st1, m1, k1, hstep, hpc1, hcu1, _, hcold1, hrun1, hrel1, hat1, heff⟩ :=
      hsim b cb offs tid env tk cuCur (n + len) ir sys st ms hfrag hcu hlt hend hcold hrel hw wf
        ext hat
    have hcuInt : st1.vm.cu.toInt = st.vm.cu.toInt - 1 := by
      rw [hcu1]; exact cu_pred_toInt (by omega)
    exact .step_cont (B := Bnd) hrel (hmid _ hfrag) hstep hrun1
      (ih n st1 m1 hpc1 hcold1 (by omega) hrel1 hat1 (hE _ _ _ _ heff hI)
        (fun st' mt h1 h2 h3 h4 h5 h6 => kont st' mt h1 h2 (by omega) h4 h5 h6))

/-- **A terminator as the end of a trace.** A slot that ends its emission unit and leaves no
    debit outstanding hands over to the entry relation. -/
theorem trace_exit (a : X64Arch) {E : Effect} {I : PackedIrState → ZellicX86.State → Prop}
    (hE : ∀ st s st' t, E st s st' t → I st s → I st' t)
    {base : Addr} {img : ByteArray} {ir : PackedIrProg} {plan : MachPlan}
    {sys : SyscallHandler} {entry : PackedIrState → X64Arch.MachineState → Prop}
    {halt : ExitCode → VmState → X64Arch.MachineState → Prop}
    {st : PackedIrState} {ms : X64Arch.MachineState} {n next j : Nat}
    (hrel : X64Boundary ms.1 st n) (hend : machPlanEndsUnit ir plan st.vm.pc = true)
    (hI : I st ms.1) (hstep : SlotStep a E base img ir sys st ms 0 next j)
    (hentry : ∀ (st' : PackedIrState) (mt : X64Arch.MachineState), st'.vm.pc = next →
      st'.vm.cu = st.vm.cu - 1 → st'.vm.regs.size = st.vm.regs.size →
      st'.coldMidBlock = false → X64Boundary mt.1 st' 0 →
      X64At a.profile.feat base img j mt.1 → I st' mt.1 → entry st' mt) :
    CfgTrace a.machine Bnd ir plan sys entry halt n st ms := by
  obtain ⟨st', mt, k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hstep
  exact .exit_cont (B := Bnd) hrel hend h1 h6 (hentry st' mt h2 h3 h4 h5 h7 h8 (hE _ _ _ _ h9 hI))

#trjitt_verify_axioms Pinned.trans
#trjitt_verify_axioms Pinned.spanStart_le
#trjitt_verify_axioms X64Ext.trans
#trjitt_verify_axioms X64Ext.of_pure
#trjitt_verify_axioms X64Ext.of_pushFixup
#trjitt_verify_axioms X64Ext.emitJccRelaxFixup
#trjitt_verify_axioms X64Ext.emitJmpRelaxFixup
#trjitt_verify_axioms X64Ext.pure_span
#trjitt_verify_axioms emittedAt_final
#trjitt_verify_axioms quietFrame
#trjitt_verify_axioms Quiet.vec
#trjitt_verify_axioms inv_quiet
#trjitt_verify_axioms SlotStep.weaken
#trjitt_verify_axioms sim_pureWrite
#trjitt_verify_axioms sliceOp_lddw
#trjitt_verify_axioms sliceOp_endian
#trjitt_verify_axioms sliceOp_alu64Reg
#trjitt_verify_axioms sliceOp_alu64Imm
#trjitt_verify_axioms sliceOp_ja
#trjitt_verify_axioms guest_endian
#trjitt_verify_axioms sim_lddw
#trjitt_verify_axioms sim_endian
#trjitt_verify_axioms alu64RegToBuf_pure
#trjitt_verify_axioms sim_alu64Reg
#trjitt_verify_axioms x64Spec_alu64ri32
#trjitt_verify_axioms sim_alu64Imm_ri
#trjitt_verify_axioms sim_alu64Imm_zero
#trjitt_verify_axioms x64Spec_mov64Imm
#trjitt_verify_axioms sim_alu64Imm_mov
#trjitt_verify_axioms sim_alu64Imm_mul
#trjitt_verify_axioms alu64ImmToBuf_ri
#trjitt_verify_axioms alu64ImmToBuf_mov
#trjitt_verify_axioms alu64ImmToBuf_mul
#trjitt_verify_axioms SlotSim.mono
#trjitt_verify_axioms SlotSim.weaken
#trjitt_verify_axioms SlotSim.union
#trjitt_verify_axioms emitX64Op_alu64Reg
#trjitt_verify_axioms emitX64Op_alu64Imm
#trjitt_verify_axioms emitX64Op_ja
#trjitt_verify_axioms sim_emitX64Op_covered
#trjitt_verify_axioms sliceOp_covered
#trjitt_verify_axioms slotSim_covered
#trjitt_verify_axioms opSlotAdvance_eq_slotSpan
#trjitt_verify_axioms Laid.single
#trjitt_verify_axioms Laid.append
#trjitt_verify_axioms Laid.extend
#trjitt_verify_axioms Laid.mono
#trjitt_verify_axioms sim_run
#trjitt_verify_axioms step_sub64ri32_flags
#trjitt_verify_axioms sim_header
#trjitt_verify_axioms sim_block
#trjitt_verify_axioms sim_ja
#trjitt_verify_axioms trace_run
#trjitt_verify_axioms trace_exit

end Trjitt.Backend.X64SliceSim
