import Trjitt.Backend.X64OpSim

/-!
# Register-only macros of the x86-64 backend

Span simulations for the `macroOp` slots that compute in guest registers `r0..r9`: the
fixed-cost macros (`rot64Imm`, `rot32Imm`, `ubfx64`, `shiftAdd64`, `sextShift64`,
`zextShift64`), constant unsigned division (`constUdiv64`, `constUdiv32`, quotient form), and
the conditional macros whose cost depends on the data (`csel64`, `boolCset64`, `satSub64`,
`uMin64`, `uMax64`, `u128Add`, `u128Sub`). Each is stated over the bytes `emitX64Op` appends
for the slot, for any block debit, consumed-debit count, slow-window mode and redirect.

A conditional macro costs `ct` units on one outcome and `ca` on the other. The block debits
`max ct ca` for it and the emitted code refunds the difference, so its `SpanStep` runs from a
boundary holding `n + max ct ca` units to one holding `n`, with the step's own cost as `c`.

`QuietReload` is `Quiet` together with the fact that a window register the macro clobbered was
reloaded from its XMM spill slot.
-/

namespace Trjitt.Backend.X64OpSimMacro

open ZellicX86
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Emit.ConstDiv
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel
open Trjitt.Backend.CfgTraceSim
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64OpSim
open Trjitt.Backend.Arm64SliceSim (wrote charged stepPackedIr_hot)

/-! ## What `emitX64Op` emits for a register macro -/

/-- The macros `emitX64Op` hands to the straight-line macro emitter in every slow-window
    mode: all but the branch macro and the two window-pair macros. -/
def RegMacro : MacroKind → Prop
  | .pubkeyEqBranch | .winLoadPair64 | .winStorePair64 => False
  | _ => True

/-- For a register macro `emitX64Op` appends the straight-line macro emitter's bytes, for any
    block debit, consumed-debit count, slow-window mode and redirect. -/
theorem emitX64Op_regMacro {kind : MacroKind} (hk : RegMacro kind) {ir : PackedIrProg}
    {plan : MachPlan} {tk : EmitTasks} {b : CodeBuf} {pc : Nat}
    {span cuT cuA r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32} {paid : Int} {cuB : Nat} {w0 w1 slow : Bool}
    {redirect : Option (UInt32 × Bool)} :
    emitX64Op ir plan ⟨tk, b⟩ pc (.macroOp kind span cuT cuA r0 r1 r2 r3 a0 a1) paid cuB w0 w1
        slow redirect =
      ⟨tk, emitX64MacroStraightLineToBuf b kind cuT cuA r0 r1 r2 r3 a0 a1 w0 w1⟩ := by
  cases kind <;> first | exact hk.elim | (cases slow <;> rfl)

/-- For a macro slot `emitX64SliceBody` emits what `emitX64Op` emits without a redirect. -/
theorem sliceOp_macro {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat} {tk : EmitTasks}
    {b : CodeBuf} {kind : MacroKind} {span cuT cuA r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}
    (hlt : pc < env.endPc)
    (hop : ir.getSlot pc = .macroOp kind span cuT cuA r0 r1 r2 r3 a0 a1) :
    sliceOp ir env pc cuCur tk b =
      emitX64Op ir env.plan ⟨tk, b⟩ pc (.macroOp kind span cuT cuA r0 r1 r2 r3 a0 a1)
        env.paid cuCur env.win0Spilled env.win1Spilled env.forceSlowWin none := by
  unfold sliceOp
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hop]
  rfl

/-- With neither window register reported clobbered, the buffer form of the macro emitter is
    its first component. -/
theorem macroToBuf_of_noClob {b : CodeBuf} {kind : MacroKind} {cuT cuA r0 r1 r2 r3 : UInt8}
    {a0 a1 : UInt32} {w0 w1 : Bool}
    (h : (emitX64MacroStraightLine b kind cuT cuA r0 r1 r2 r3 a0 a1).2 = (false, false)) :
    emitX64MacroStraightLineToBuf b kind cuT cuA r0 r1 r2 r3 a0 a1 w0 w1 =
      (emitX64MacroStraightLine b kind cuT cuA r0 r1 r2 r3 a0 a1).1 := by
  unfold emitX64MacroStraightLineToBuf
  generalize emitX64MacroStraightLine b kind cuT cuA r0 r1 r2 r3 a0 a1 = p at h ⊢
  obtain ⟨cb, c0, c1⟩ := p
  cases h
  rfl

syntax "macro_clob" : tactic
macro_rules
  | `(tactic| macro_clob) => `(tactic| first | rfl | (split <;> macro_clob))

/-- The macros that report no clobbered window register on any operands. -/
def NoClob : MacroKind → Prop
  | .u128Add | .u128Sub | .constUdiv64 | .constUdiv32 => False
  | _ => True

theorem macro_noClob {kind : MacroKind} (hk : NoClob kind) (b : CodeBuf)
    (cuT cuA r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) :
    (emitX64MacroStraightLine b kind cuT cuA r0 r1 r2 r3 a0 a1).2 = (false, false) := by
  cases kind <;> first
    | exact hk.elim
    | rfl
    | (dsimp only [emitX64MacroStraightLine]
       macro_clob)

syntax "macro_size" : tactic
macro_rules
  | `(tactic| macro_size) => `(tactic| first
      | omega
      | (simp only [emitAlu32rr_bytes, emitMov32ri_bytes, emitMov64ri32_bytes, emitMov64ri_bytes,
          emitAlu64rr_bytes, emitAlu64ri32_bytes, emitMov64rr_bytes, emitMov32rr_bytes,
          emitShift64imm_bytes, emitShift32imm_bytes, emitMul64_bytes, emitImul64rr_bytes,
          emitImul64rri32_bytes, emitMovzx8_64_bytes, emitMovzx16_64_bytes, emitMovsx8_64_bytes,
          emitMovsx16_64_bytes, emitMovsxd_bytes, emitRor64ri8_bytes, emitRor32ri8_bytes,
          emitLea64Disp_bytes, emitLea64Sib_bytes, emitCmovcc64rr_bytes, emitSetcc8r_bytes,
          emitAdc64rr_bytes, emitSbb64rr_bytes, emitTest64rr_bytes, emitTest64ri32_bytes,
          emitMov64rm_bytes, CodeBuf.pushBytes_size]; omega)
      | (split <;> macro_size))

/-! ## The fixed-cost macros -/

theorem pure_trans {b b1 b2 : CodeBuf}
    (h1 : b1.fixups = b.fixups ∧ b.bytes.size ≤ b1.bytes.size)
    (h2 : b2.fixups = b1.fixups ∧ b1.bytes.size ≤ b2.bytes.size) :
    b2.fixups = b.fixups ∧ b.bytes.size ≤ b2.bytes.size :=
  ⟨h2.1.trans h1.1, Nat.le_trans h1.2 h2.2⟩

theorem pure_loadGuestReg (b : CodeBuf) (dst : X64Reg) (s : Fin 10) :
    (emitLoadGuestReg b dst s.val.toUInt8).fixups = b.fixups ∧
      b.bytes.size ≤ (emitLoadGuestReg b dst s.val.toUInt8).bytes.size := by
  refine ⟨?_, (isPrefix_emitLoadGuestReg_fin10 b dst s).1⟩
  dsimp only [emitLoadGuestReg]
  x64_fix

theorem mask_dst0f_hot (d : Fin 10) :
    (((regBit (hostReg d).val ||| regBit rax.val ||| flagsBit) &&& hotMask) ==
      (regBit (hostReg d).val ||| regBit rax.val ||| flagsBit)) = true := by
  revert d; decide

theorem mask_dst0f_w (d : Fin 10) :
    (((regBit (hostReg d).val ||| regBit rax.val ||| flagsBit) &&& (regBit rdx.val ||| regBit rcx.val)) == 0) = true := by
  revert d; decide

theorem mask_dst0f_cu (d : Fin 10) :
    (((regBit (hostReg d).val ||| regBit rax.val ||| flagsBit) &&& regBit x64Cu.val) == 0) =
      true := by
  revert d; decide

theorem pure_macro_rot64Imm (b : CodeBuf) (cuT cuA : UInt8) (d s : Fin 10) (r2 r3 : UInt8)
    (a0 a1 : UInt32) :
    (emitX64MacroStraightLine b .rot64Imm cuT cuA d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1).1.fixups =
        b.fixups ∧
      b.bytes.size ≤
        (emitX64MacroStraightLine b .rot64Imm cuT cuA d.val.toUInt8 s.val.toUInt8 r2 r3 a0
          a1).1.bytes.size := by
  dsimp only [emitX64MacroStraightLine, emitLoadGuestReg]
  simp only [fin10_not_ge10 d, fin10_lt10 s, ↓reduceIte, hostRegOf_fin10]
  exact ⟨by x64_fix, by macro_size⟩

/-- **`rot64Imm`** (`dst := rotl64 src k`): an optional `MOV` and an optional `ROR`, at the
    bytes `emitX64Op` emits. -/
theorem sim_emitX64Op_rot64Imm (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {span cuT cuA r2 r3 : UInt8} {a0 a1 : UInt32} {d s : Fin 10}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc =
      .macroOp .rot64Imm span cuT cuA d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1)
    (hfund : ((decodeMacroCu cuT : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + decodeMacroCu cuT))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (decodeMacroCu cuT) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) :=
  sim_emitX64Op_macroFixed a base (zones := defaultZoneMap)
    (MacroFixed.rot64Imm s.val.toUInt8 r2 a0 a1) hcu hpc hcold hop hfund hrel
    (mask_dstf_hot d) (mask_dstf_cu d) (mask_dstf_w d) hw wf
    (macroToBuf_of_noClob (macro_noClob (kind := .rot64Imm) trivial _ _ _ _ _ _ _ _ _))
    (pure_macro_rot64Imm b cuT cuA d s r2 r3 a0 a1) ext hat
    (fun hem => x64Spec_macro_rot64Imm a.profile defaultZoneMap b _ base _ st.vm cuT cuA d s
      r2 r3 a0 a1 hem)


theorem pure_macro_rot32Imm (b : CodeBuf) (cuT cuA : UInt8) (d s : Fin 10) (r2 r3 : UInt8) (a0 a1 : UInt32) :
    (emitX64MacroStraightLine b .rot32Imm cuT cuA d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1).1.fixups = b.fixups ∧
      b.bytes.size ≤ (emitX64MacroStraightLine b .rot32Imm cuT cuA d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1).1.bytes.size := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc]
  simp only [fin10_not_ge10 d, fin10_lt10 s, ↓reduceIte, hostRegOf_fin10]
  exact ⟨by x64_fix, by macro_size⟩

/-- **`rot32Imm`** (`dst := zext32 (rotl32 src k)`), at the bytes `emitX64Op` emits. -/
theorem sim_emitX64Op_rot32Imm (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {span cuT cuA : UInt8} {d s : Fin 10} {r2 r3 : UInt8} {a0 a1 : UInt32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .rot32Imm span cuT cuA d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1)
    (hfund : ((decodeMacroCu cuT : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + decodeMacroCu cuT))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (decodeMacroCu cuT) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) :=
  sim_emitX64Op_macroFixed a base (zones := defaultZoneMap)
    (MacroFixed.rot32Imm s.val.toUInt8 r2 a0 a1) hcu hpc hcold hop hfund hrel
    (mask_dstf_hot d) (mask_dstf_cu d) (mask_dstf_w d) hw wf
    (macroToBuf_of_noClob (macro_noClob (kind := .rot32Imm) trivial _ _ _ _ _ _ _ _ _))
    (pure_macro_rot32Imm b cuT cuA _ _ _ _ _ _) ext hat
    (fun hem => x64Spec_macro_rot32Imm a.profile defaultZoneMap b _ base _ st.vm cuT cuA d s r2 r3 a0 a1 hem)

theorem pure_macro_ubfx64 (b : CodeBuf) (cuT cuA : UInt8) (d s : Fin 10) (r2 r3 : UInt8) (a0 a1 : UInt32) :
    (emitX64MacroStraightLine b .ubfx64 cuT cuA d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1).1.fixups = b.fixups ∧
      b.bytes.size ≤ (emitX64MacroStraightLine b .ubfx64 cuT cuA d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1).1.bytes.size := by
  dsimp only [emitX64MacroStraightLine]
  simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10]
  have hA := pure_loadGuestReg b (hostReg d) s
  revert hA
  generalize emitLoadGuestReg b (hostReg d) s.val.toUInt8 = bA
  intro hA
  have hB : (if a0.toNat % 64 == 0 then bA
      else emitShift64imm bA .shr (hostReg d) (a0.toNat % 64).toUInt8).fixups = bA.fixups ∧
      bA.bytes.size ≤ (if a0.toNat % 64 == 0 then bA
        else emitShift64imm bA .shr (hostReg d) (a0.toNat % 64).toUInt8).bytes.size :=
    ⟨by x64_fix, by macro_size⟩
  revert hB
  generalize (if a0.toNat % 64 == 0 then bA
    else emitShift64imm bA .shr (hostReg d) (a0.toNat % 64).toUInt8) = bB
  intro hB
  refine pure_trans (pure_trans hA hB) ?_
  generalize Int32.ofInt ((1 <<< a1.toNat) - 1) = imm
  generalize ((1 : UInt64) <<< a1.toNat.toUInt64) - 1 = m64
  dsimp only [emitImm64Compact]
  exact ⟨by x64_fix, by macro_size⟩

/-- **`ubfx64`** (`dst := (src >>> lsb) &&& (2^width - 1)`), for `lsb < 64` and `0 < width < 64`,
    at the bytes `emitX64Op` emits. -/
theorem sim_emitX64Op_ubfx64 (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {span cuT cuA : UInt8} {d s : Fin 10} {r2 r3 : UInt8} {a0 a1 : UInt32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .ubfx64 span cuT cuA d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1)
    (hlsb : a0.toNat < 64) (hwPos : 0 < a1.toNat) (hwLt : a1.toNat < 64)
    (hfund : ((decodeMacroCu cuT : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + decodeMacroCu cuT))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (decodeMacroCu cuT) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) :=
  sim_emitX64Op_macroFixed a base (zones := defaultZoneMap)
    (MacroFixed.ubfx64 s.val.toUInt8 r2 a0 a1) hcu hpc hcold hop hfund hrel
    (mask_dst0f_hot d) (mask_dst0f_cu d) (mask_dst0f_w d) hw wf
    (macroToBuf_of_noClob (macro_noClob (kind := .ubfx64) trivial _ _ _ _ _ _ _ _ _))
    (pure_macro_ubfx64 b cuT cuA _ _ _ _ _ _) ext hat
    (fun hem => x64Spec_macro_ubfx64 a.profile defaultZoneMap b _ base _ st.vm cuT cuA d s r2 r3 a0 a1 hlsb hwPos hwLt hem)

theorem pure_macro_shiftAdd64 (b : CodeBuf) (cuT cuA : UInt8) (d s i : Fin 10) (r3 : UInt8) (a0 a1 : UInt32) :
    (emitX64MacroStraightLine b .shiftAdd64 cuT cuA d.val.toUInt8 s.val.toUInt8 i.val.toUInt8 r3 a0 a1).1.fixups = b.fixups ∧
      b.bytes.size ≤ (emitX64MacroStraightLine b .shiftAdd64 cuT cuA d.val.toUInt8 s.val.toUInt8 i.val.toUInt8 r3 a0 a1).1.bytes.size := by
  dsimp only [emitX64MacroStraightLine, emitLoadGuestReg]
  simp only [fin10_not_ge10 d, fin10_lt10 s, fin10_lt10 i, decide_true, Bool.and_true, ↓reduceIte, hostRegOf_fin10]
  exact ⟨by x64_fix, by macro_size⟩

/-- **`shiftAdd64`** (`dst := base + (idx <<< sh)`), for `sh < 64`, at the bytes `emitX64Op`
    emits. -/
theorem sim_emitX64Op_shiftAdd64 (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {span cuT cuA : UInt8} {d s i : Fin 10} {r3 : UInt8} {a0 a1 : UInt32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .shiftAdd64 span cuT cuA d.val.toUInt8 s.val.toUInt8 i.val.toUInt8 r3 a0 a1)
    (hsh : a0.toNat < 64)
    (hfund : ((decodeMacroCu cuT : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + decodeMacroCu cuT))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (decodeMacroCu cuT) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) :=
  sim_emitX64Op_macroFixed a base (zones := defaultZoneMap)
    (MacroFixed.shiftAdd64 s.val.toUInt8 i.val.toUInt8 a0 a1) hcu hpc hcold hop hfund hrel
    (mask_dst0f_hot d) (mask_dst0f_cu d) (mask_dst0f_w d) hw wf
    (macroToBuf_of_noClob (macro_noClob (kind := .shiftAdd64) trivial _ _ _ _ _ _ _ _ _))
    (pure_macro_shiftAdd64 b cuT cuA _ _ _ _ _ _) ext hat
    (fun hem => x64Spec_macro_shiftAdd64 a.profile defaultZoneMap b _ base _ st.vm cuT cuA d s i r3 a0 a1 hsh hem)

theorem pure_macro_sextShift64 (b : CodeBuf) (cuT cuA : UInt8) (d s : Fin 10) (r2 r3 : UInt8) (a0 a1 : UInt32) :
    (emitX64MacroStraightLine b .sextShift64 cuT cuA d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1).1.fixups = b.fixups ∧
      b.bytes.size ≤ (emitX64MacroStraightLine b .sextShift64 cuT cuA d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1).1.bytes.size := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc]
  simp only [fin10_not_ge10 d, fin10_lt10 s, ↓reduceIte, hostRegOf_fin10]
  exact ⟨by x64_fix, by macro_size⟩

/-- **`sextShift64`** (`dst := sext_w src` for `w ∈ {8, 16, 32}`), at the bytes `emitX64Op`
    emits. -/
theorem sim_emitX64Op_sextShift64 (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {span cuT cuA : UInt8} {d s : Fin 10} {r2 r3 : UInt8} {a0 a1 : UInt32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .sextShift64 span cuT cuA d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1)
    (hwid : a0 = 8 ∨ a0 = 16 ∨ a0 = 32)
    (hfund : ((decodeMacroCu cuT : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + decodeMacroCu cuT))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (decodeMacroCu cuT) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) :=
  sim_emitX64Op_macroFixed a base (zones := defaultZoneMap)
    (MacroFixed.sextShift64 s.val.toUInt8 r2 a0 a1) hcu hpc hcold hop hfund hrel
    (mask_dstf_hot d) (mask_dstf_cu d) (mask_dstf_w d) hw wf
    (macroToBuf_of_noClob (macro_noClob (kind := .sextShift64) trivial _ _ _ _ _ _ _ _ _))
    (pure_macro_sextShift64 b cuT cuA _ _ _ _ _ _) ext hat
    (fun hem => ⟨_, x64Spec_macro_sextShift64 a.profile defaultZoneMap b _ base _ st.vm cuT cuA d s r2 r3 a0 a1 hwid hem⟩)


/-! ## Span steps with a refund and an optional window reload -/

/-- `Quiet`, and when `reload` holds the window register `win` equals the low quadword of its
    spill slot `xmm x` in the final state. -/
def QuietReload (feat : Features) (win : X64Reg) (x : Fin 16) (reload : Bool) : Effect :=
  fun st s st' t => Quiet feat st s st' t ∧ (reload = true → t.cpu.gpr.get win = xmmLo t x)

theorem QuietReload.quiet {feat : Features} {win : X64Reg} {x : Fin 16} {reload : Bool}
    {st : PackedIrState} {s : ZellicX86.State} {st' : PackedIrState} {t : ZellicX86.State}
    (h : QuietReload feat win x reload st s st' t) : Quiet feat st s st' t := h.1

theorem SpanStep.weaken {a : X64Arch} {E E' : Effect}
    (hE : ∀ st s st' t, E st s st' t → E' st s st' t)
    {base : Addr} {img : ByteArray} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {c : Nat} {n : Int} {next off' : Nat}
    (h : SpanStep a E base img ir sys st ms c n next off') :
    SpanStep a E' base img ir sys st ms c n next off' := by
  obtain ⟨st', mt, k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨st', mt, k, h1, h2, h3, h4, h5, h6, h7, h8, hE _ _ _ _ h9⟩

/-- The guest successor of a register-only step of `c` units: `c` units charged, the register
    file of `vmR`, and memory, call stack, `r10` and the register count of `st`. -/
structure SpanSucc (st st' : PackedIrState) (c : Nat) (vmR : VmState) : Prop where
  cu : st'.vm.cu = st.vm.cu - Int64.ofInt (c : Int)
  regs : st'.vm.regs = vmR.regs
  size : st'.vm.regs.size = st.vm.regs.size
  cold : st'.coldMidBlock = false
  mem : st'.vm.mem = st.vm.mem
  frames : st'.vm.frames = st.vm.frames
  r10 : st'.vm.getReg 10 = st.vm.getReg 10

theorem spanSucc_wroteSpan {st : PackedIrState} {dst : Sbpf.Reg} {v : UInt64} {next c : Nat}
    (h10 : dst.toNat ≠ 10) : SpanSucc st (wroteSpan st dst v next c) c (st.vm.setReg dst v) :=
  ⟨rfl, rfl, by simp [wroteSpan, PackedIrState.setReg, VmState.setReg], rfl, rfl, rfl,
    vmState_getReg_setReg_ne _ dst 10 v (fun h => h10 (by rw [← h]; rfl))⟩

/-- The meter after a step of `c` units out of a debit of `mx` with the difference refunded. -/
theorem cu_refund_span (cu : Int64) (n : Int) (c mx : Nat) (hc : c ≤ mx) :
    cu.toBitVec - BitVec.ofInt 64 (n + mx) + BitVec.ofNat 64 (mx - c) =
      (cu - Int64.ofInt (c : Int)).toBitVec - BitVec.ofInt 64 n := by
  rw [show n + (mx : Int) = (n + ((mx - c : Nat) : Int)) + (c : Int) by omega,
      cu_debit_steps cu (n + ((mx - c : Nat) : Int)) c, BitVec.ofInt_add,
      ← BitVec.sub_sub, ← ofInt_nat (mx - c), BitVec.sub_add_cancel]

theorem hot_ne_win {win : X64Reg} (hwin : win = x64Win0 ∨ win = x64Win1) (r : X64Reg)
    (hr : ((hotMask &&& regBit r.val) == 0) = true) : win ≠ r := by
  rcases hwin with rfl | rfl <;> (revert r; decide)

theorem win_ne_hostReg {win : X64Reg} (hwin : win = x64Win0 ∨ win = x64Win1) (i : Fin 10) :
    win ≠ hostReg i := by
  rcases hwin with rfl | rfl <;> (revert i; decide)

theorem win_ne_cu {win : X64Reg} (hwin : win = x64Win0 ∨ win = x64Win1) : win ≠ x64Cu := by
  rcases hwin with rfl | rfl <;> decide

/-- **A register-only step of `c` units with a refund and an optional window reload.** The
    block holds `n + mx` units of debit before the slot and `n` after; the fixup-free span
    `b → b1` takes `X64SimRel` of the old register file to that of the successor's and adds
    `mx - c` to the meter; when `reload` holds one `MOVQ win, xmm` follows it. -/
theorem sim_spanMacro (a : X64Arch) (base : Addr) {zones : ZoneMap} {m : UInt32}
    {b b1 cb : CodeBuf} {offs : Array UInt32} {tid : UInt32} {n : Int} {c mx : Nat}
    {ir : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState}
    {ms : X64Arch.MachineState} {vmR : VmState} {reload : Bool} {win : X64Reg} {xu : UInt8}
    (hx : xu.toNat < 16) (hwin : win = x64Win0 ∨ win = x64Win1)
    (hrel : X64Boundary ms.1 st (n + mx)) (hc : c ≤ mx)
    (guest : (stepPackedIr ir sys st = .cont st' ∧ c = 1) ∨
      ∃ short, stepPackedIr ir sys st = .contSpan (c - 1) st' short ∧ 1 < c)
    (succ : SpanSucc st st' c vmR)
    (hm : ((m &&& hotMask) == m) = true)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hpure : b1.fixups = b.fixups ∧ b.bytes.size ≤ b1.bytes.size)
    (ext : X64Ext (if reload then emitMovqGprFromXmm b1 win xu else b1) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (spec : EmittedAt b b1 (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) →
      ∃ k, X64StepSpec a.profile zones k m 0
        (fun s => s.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size) ∧
          CodeBuf.LoadedX64 a.profile.feat s base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel st.vm s)
        (fun s s' =>
          s'.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size +
            (b1.bytes.size - b.bytes.size)) ∧
          CodeBuf.LoadedX64 a.profile.feat s' base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel vmR s' ∧
          s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + BitVec.ofNat 64 (mx - c))) :
    SpanStep a (QuietReload a.profile.feat win ⟨xu.toNat, hx⟩ reload) base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms c n st'.vm.pc
      (x64RemapOff cb offs (if reload then emitMovqGprFromXmm b1 win xu else b1).bytes.size) := by
  cases reload with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ext ⊢
    obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw hpure.1 hpure.2 ext wf
    obtain ⟨k, hspec⟩ := spec hem
    obtain ⟨mt, hstep, hf, hrip, hload, hsim, hcuR⟩ :=
      a.of_execSteps (hspec.sound ms.1 hrel.1.1 ⟨hat.1, hat.2, hrel.1⟩) ms.2
    refine ⟨st', mt, k, guest, rfl, succ.cu, succ.size, succ.cold, hstep,
      ⟨x64SimRel_of_regs hsim succ.regs, ?_⟩, ⟨by rw [hoff]; exact hrip, hload⟩,
      ⟨quietFrame hf hm, succ.mem, succ.frames, succ.r10⟩, fun h => by cases h⟩
    rw [hcuR, hrel.2, succ.cu]
    exact cu_refund_span st.vm.cu n c mx hc
  | true =>
    simp only [↓reduceIte] at ext ⊢
    have hmq := emitMovqGprFromXmm_bytes b1 win xu hx
    have hsz2 : (emitMovqGprFromXmm b1 win xu).bytes.size = b1.bytes.size + 5 := by
      rw [hmq, CodeBuf.pushBytes_size]
      rfl
    have hle := hpure.2
    have hfix2 : (emitMovqGprFromXmm b1 win xu).fixups = b.fixups := hpure.1
    obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw hfix2 (by omega) ext wf
    obtain ⟨hem1, hem2⟩ := emittedAt_split hpure.2
      (by rw [hmq]; exact CodeBuf.isPrefix_pushBytes _ _) hem
    obtain ⟨k, hspec⟩ := spec hem1
    have exec : ExecSteps a.profile (k + 1) ms.1 (fun s2 => ∃ s1,
        (X64Frame a.profile.feat zones m 0 ms.1 s1 ∧
          s1.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size +
            (b1.bytes.size - b.bytes.size)) ∧
          CodeBuf.LoadedX64 a.profile.feat s1 base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel vmR s1 ∧
          s1.cpu.gpr.get x64Cu = ms.1.cpu.gpr.get x64Cu + BitVec.ofNat 64 (mx - c)) ∧
        s2 = afterMovqGprFromXmm s1 win ⟨xu.toNat, hx⟩) := by
      refine ExecSteps.trans (hspec.sound ms.1 hrel.1.1 ⟨hat.1, hat.2, hrel.1⟩) (fun s1 h1 => ?_)
      obtain ⟨hf1, hrip1, hload1, hsim1, hcu1⟩ := h1
      have hb := (EmittedAt.to_bytesAt hload1 hem2 hmq).1
      rw [← hrip1] at hb
      exact (step_movqGprFromXmm a.profile s1 win _ hf1.tf hb).mono
        (fun s2 h2 => ⟨s1, ⟨hf1, hrip1, hload1, hsim1, hcu1⟩, h2⟩)
    obtain ⟨mt, hstep, s1, ⟨hf1, hrip1, hload1, hsim1, hcu1⟩, h2⟩ := a.of_execSteps exec ms.2
    have hst : StateAt s1 mt.1 (s1.cpu.rip.add 5)
        (s1.cpu.gpr.set win (xmmLo s1 ⟨xu.toNat, hx⟩)) := by
      rw [h2]
      constructor <;> first | rfl | exact hsim1.1
    have hf2 : X64Frame a.profile.feat defaultZoneMap hotMask 0 s1 mt.1 :=
      x64Frame_of_stateAt_mask hst
        (fun r hr => gprs_get_set_ne _ (hot_ne_win hwin r hr) _) (by decide)
    refine ⟨st', mt, k + 1, guest, rfl, succ.cu, succ.size, succ.cold, hstep,
      ⟨x64SimRel_of_regs ⟨hst.tf_false, hsim1.2.1, fun i => ?_⟩ succ.regs, ?_⟩, ⟨?_, ?_⟩,
      ⟨((quietFrame hf1 hm).trans hf2).weaken (by decide) (by decide), succ.mem, succ.frames,
        succ.r10⟩, fun _ => ?_⟩
    · rw [hst.gprs_eq, gprs_get_set_ne _ (win_ne_hostReg hwin i)]
      exact hsim1.2.2 i
    · rw [hst.gprs_eq, gprs_get_set_ne _ (win_ne_cu hwin), hcu1, hrel.2, succ.cu]
      exact cu_refund_span st.vm.cu n c mx hc
    · rw [hst.rip_eq, hrip1, addr_add_add, hoff, hsz2]
      congr 1
      omega
    · exact loadedX64_of_same_mem_pkru hload1 (by rw [hst.proc_eq]) hst.pkru_eq
    · rw [hst.gprs_eq, gprs_get_set_self, h2]
      rfl

/-- `sim_spanMacro` for a step whose cost is the whole debit: the span leaves the meter
    alone. -/
theorem sim_spanFixed (a : X64Arch) (base : Addr) {zones : ZoneMap} {m : UInt32}
    {b b1 cb : CodeBuf} {offs : Array UInt32} {tid : UInt32} {n : Int} {c : Nat}
    {ir : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState}
    {ms : X64Arch.MachineState} {vmR : VmState} {reload : Bool} {win : X64Reg} {xu : UInt8}
    (hx : xu.toNat < 16) (hwin : win = x64Win0 ∨ win = x64Win1)
    (hrel : X64Boundary ms.1 st (n + c))
    (guest : (stepPackedIr ir sys st = .cont st' ∧ c = 1) ∨
      ∃ short, stepPackedIr ir sys st = .contSpan (c - 1) st' short ∧ 1 < c)
    (succ : SpanSucc st st' c vmR)
    (hm : ((m &&& hotMask) == m) = true) (hmcu : ((m &&& regBit x64Cu.val) == 0) = true)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hpure : b1.fixups = b.fixups ∧ b.bytes.size ≤ b1.bytes.size)
    (ext : X64Ext (if reload then emitMovqGprFromXmm b1 win xu else b1) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (spec : EmittedAt b b1 (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) →
      ∃ k, X64StepSpec a.profile zones k m 0
        (fun s => s.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size) ∧
          CodeBuf.LoadedX64 a.profile.feat s base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel st.vm s)
        (fun _ s' =>
          s'.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size +
            (b1.bytes.size - b.bytes.size)) ∧
          CodeBuf.LoadedX64 a.profile.feat s' base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel vmR s')) :
    SpanStep a (QuietReload a.profile.feat win ⟨xu.toNat, hx⟩ reload) base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms c n st'.vm.pc
      (x64RemapOff cb offs (if reload then emitMovqGprFromXmm b1 win xu else b1).bytes.size) :=
  sim_spanMacro a base hx hwin hrel (Nat.le_refl c) guest succ hm hw wf hpure ext hat
    (fun hem => by
      obtain ⟨k, hs⟩ := spec hem
      refine ⟨k, hs.conseq (fun _ h => h) (fun s s' _ _ hf h => ⟨h.1, h.2.1, h.2.2, ?_⟩)⟩
      rw [hf.gpr x64Cu hmcu, Nat.sub_self]
      exact (BitVec.add_zero _).symm)

/-- The guest step of a fixed-cost macro once it is known to be `stepMacroFixed` of a
    register write. -/
theorem guest_fixed {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {r0 : UInt8} {v : UInt64} {next ct : Nat}
    (h : stepPackedIr ir sys st =
      stepMacroFixed { st with coldMidBlock := false } ct (wroteSpan st r0 v next ct))
    (hct : 1 ≤ ct) (hfund : (ct : Int) ≤ st.vm.cu.toInt) :
    (stepPackedIr ir sys st = .cont (wroteSpan st r0 v next ct) ∧ ct = 1) ∨
    ∃ short, stepPackedIr ir sys st = .contSpan (ct - 1) (wroteSpan st r0 v next ct) short ∧
      1 < ct := by
  rw [h]
  exact stepMacroFixed_funded _ ct hct _ hfund

/-! ## `zextShift64` -/

theorem pure_macro_zextShift64 (b : CodeBuf) (cuT cuA : UInt8) (d s : Fin 10) (r2 r3 : UInt8)
    (a0 a1 : UInt32) :
    (emitX64MacroStraightLine b .zextShift64 cuT cuA d.val.toUInt8 s.val.toUInt8 r2 r3 a0
        a1).1.fixups = b.fixups ∧
      b.bytes.size ≤ (emitX64MacroStraightLine b .zextShift64 cuT cuA d.val.toUInt8
        s.val.toUInt8 r2 r3 a0 a1).1.bytes.size := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc]
  simp only [fin10_not_ge10 d, fin10_lt10 s, ↓reduceIte, hostRegOf_fin10]
  exact ⟨by x64_fix, by macro_size⟩

/-- **`zextShift64`** (`dst := zext_w src` for `w ∈ {8, 16, 32}`): one `MOVZX` or 32-bit
    `MOV`, at the bytes `emitX64Op` emits. -/
theorem sim_emitX64Op_zextShift64 (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {span cuT cuA r2 r3 : UInt8} {a0 a1 : UInt32} {d s : Fin 10}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc =
      .macroOp .zextShift64 span cuT cuA d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1)
    (hwid : a0 = 8 ∨ a0 = 16 ∨ a0 = 32)
    (hfund : ((decodeMacroCu cuT : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + decodeMacroCu cuT))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (decodeMacroCu cuT) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) := by
  rw [hop, emitX64Op_regMacro (kind := .zextShift64) trivial] at ext ⊢
  dsimp only at ext ⊢
  rw [macroToBuf_of_noClob (macro_noClob (kind := .zextShift64) trivial _ _ _ _ _ _ _ _ _)]
    at ext ⊢
  have key : ∀ v : UInt64,
      (∀ hem, X64StepSpec a.profile defaultZoneMap 1 (regBit (hostReg d).val ||| flagsBit) 0
        (fun s => s.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size) ∧
          CodeBuf.LoadedX64 a.profile.feat s base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel st.vm s)
        (fun _ s' =>
          s'.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size +
            ((emitX64MacroStraightLine b .zextShift64 cuT cuA d.val.toUInt8 s.val.toUInt8 r2 r3
              a0 a1).1.bytes.size - b.bytes.size)) ∧
          CodeBuf.LoadedX64 a.profile.feat s' base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel (st.vm.setReg d.val.toUInt8 v) s')) →
      stepPackedIr ir sys st =
        stepMacroFixed { st with coldMidBlock := false } (decodeMacroCu cuT)
          (wroteSpan st d.val.toUInt8 v (st.vm.pc + (if span == 0 then 1 else span.toNat))
            (decodeMacroCu cuT)) →
      SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
        (decodeMacroCu cuT) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
        (x64RemapOff cb offs (emitX64MacroStraightLine b .zextShift64 cuT cuA d.val.toUInt8
          s.val.toUInt8 r2 r3 a0 a1).1.bytes.size) :=
    fun v hspec hg =>
      sim_spanWrite a base (zones := defaultZoneMap) (fin10_ne10 d) hrel
        (guest_fixed hg (decodeMacroCu_pos cuT) hfund) (mask_dstf_hot d) (mask_dstf_cu d) (mask_dstf_w d) hw wf
        (pure_macro_zextShift64 b cuT cuA d s r2 r3 a0 a1) ext hat (fun hem => ⟨1, hspec hem⟩)
  have hstep := stepPackedIr_hot (sys := sys) hcu hpc hcold hop
  rcases hwid with h | h | h <;> subst h
  · exact key (st.vm.getReg s.val.toUInt8 &&& 0xFF)
      (fun hem => x64Spec_macro_zextShift64 a.profile defaultZoneMap b _ base _ st.vm cuT cuA
        d s r2 r3 8 a1 (Or.inl rfl) hem) (by rw [hstep]; rfl)
  · exact key (st.vm.getReg s.val.toUInt8 &&& 0xFFFF)
      (fun hem => x64Spec_macro_zextShift64 a.profile defaultZoneMap b _ base _ st.vm cuT cuA
        d s r2 r3 16 a1 (Or.inr (Or.inl rfl)) hem) (by rw [hstep]; rfl)
  · exact key (zext32 (st.vm.getReg s.val.toUInt8))
      (fun hem => x64Spec_macro_zextShift64 a.profile defaultZoneMap b _ base _ st.vm cuT cuA
        d s r2 r3 32 a1 (Or.inr (Or.inr rfl)) hem) (by rw [hstep]; rfl)

/-! ## Constant unsigned division -/

/-- Whether a 64-bit division plan uses `rdx`. -/
def udiv64Clob : Udiv64Magic → Bool
  | .one | .pow2 _ => false
  | _ => true

/-- Whether a 32-bit division plan uses `rdx`. -/
def udiv32Clob : Udiv32Magic → Bool
  | .one | .pow2 _ => false
  | _ => true

theorem macroToBuf_of_clob0 {b : CodeBuf} {kind : MacroKind} {cuT cuA r0 r1 r2 r3 : UInt8}
    {a0 a1 : UInt32} {w0 w1 c0 : Bool}
    (h : (emitX64MacroStraightLine b kind cuT cuA r0 r1 r2 r3 a0 a1).2 = (c0, false)) :
    emitX64MacroStraightLineToBuf b kind cuT cuA r0 r1 r2 r3 a0 a1 w0 w1 =
      (if c0 && w0 then
        emitMovqGprFromXmm (emitX64MacroStraightLine b kind cuT cuA r0 r1 r2 r3 a0 a1).1 x64Win0 5
       else (emitX64MacroStraightLine b kind cuT cuA r0 r1 r2 r3 a0 a1).1) := by
  unfold emitX64MacroStraightLineToBuf
  generalize emitX64MacroStraightLine b kind cuT cuA r0 r1 r2 r3 a0 a1 = p at h ⊢
  obtain ⟨cb, c0', c1⟩ := p
  cases h
  cases c0 <;> cases w0 <;> rfl

theorem macroToBuf_of_clob1 {b : CodeBuf} {kind : MacroKind} {cuT cuA r0 r1 r2 r3 : UInt8}
    {a0 a1 : UInt32} {w0 w1 c1 : Bool}
    (h : (emitX64MacroStraightLine b kind cuT cuA r0 r1 r2 r3 a0 a1).2 = (false, c1)) :
    emitX64MacroStraightLineToBuf b kind cuT cuA r0 r1 r2 r3 a0 a1 w0 w1 =
      (if c1 && w1 then
        emitMovqGprFromXmm (emitX64MacroStraightLine b kind cuT cuA r0 r1 r2 r3 a0 a1).1 x64Win1 6
       else (emitX64MacroStraightLine b kind cuT cuA r0 r1 r2 r3 a0 a1).1) := by
  unfold emitX64MacroStraightLineToBuf
  generalize emitX64MacroStraightLine b kind cuT cuA r0 r1 r2 r3 a0 a1 = p at h ⊢
  obtain ⟨cb, c0, c1'⟩ := p
  cases h
  cases c1 <;> cases w1 <;> rfl

theorem mask_dst02f_hot (d : Fin 10) :
    (((regBit (hostReg d).val ||| FrameSpec.regBit 0 ||| FrameSpec.regBit 2 ||| flagsBit) &&&
        hotMask) ==
      (regBit (hostReg d).val ||| FrameSpec.regBit 0 ||| FrameSpec.regBit 2 ||| flagsBit)) =
      true := by
  revert d; decide

theorem mask_dst02f_cu (d : Fin 10) :
    (((regBit (hostReg d).val ||| FrameSpec.regBit 0 ||| FrameSpec.regBit 2 ||| flagsBit) &&&
      regBit x64Cu.val) == 0) = true := by
  revert d; decide

theorem u64_div_ofNat (x d : UInt64) : x / d = UInt64.ofNat (x.toNat / d.toNat) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div, UInt64.toNat_ofNat']
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.toBitVec.isLt)).symm

theorem macro_constUdiv64_form (b : CodeBuf) (cuT cuA : UInt8) (d : Fin 10) (r1 r2 r3 : UInt8)
    (a0 a1 : UInt32) (hdiv : (a0 &&& 1) = 0) (pl : Udiv64Magic)
    (hplan : chooseUdiv64Magic (if ((a0 >>> 1) &&& 1) == 1 then a1.toUInt64
      else sext32To64 (Int32.ofUInt32 a1)) = some pl) :
    emitX64MacroStraightLine b .constUdiv64 cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1 =
      (emitX64ConstUdiv64Plan b (hostReg d) pl, udiv64Clob pl, false) := by
  dsimp only [emitX64MacroStraightLine]
  simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, hdiv, hplan,
    show ((0 : UInt32) == 1) = false by decide, Bool.not_false]
  cases pl <;> rfl

theorem macro_constUdiv32_form (b : CodeBuf) (cuT cuA : UInt8) (d : Fin 10) (r1 r2 r3 : UInt8)
    (a0 a1 : UInt32) (hdiv : (a0 &&& 1) = 0) (pl : Udiv32Magic)
    (hplan : chooseUdiv32Magic a1 = some pl) :
    emitX64MacroStraightLine b .constUdiv32 cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1 =
      (emitX64ConstUdiv32Plan b (hostReg d) pl, udiv32Clob pl, false) := by
  dsimp only [emitX64MacroStraightLine]
  simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, hdiv, hplan,
    show ((0 : UInt32) == 1) = false by decide, Bool.not_false]
  cases pl <;> rfl

theorem pure_constUdiv64Plan (b : CodeBuf) (dst : X64Reg) (pl : Udiv64Magic) :
    (emitX64ConstUdiv64Plan b dst pl).fixups = b.fixups ∧
      b.bytes.size ≤ (emitX64ConstUdiv64Plan b dst pl).bytes.size := by
  cases pl with
  | one => exact ⟨rfl, Nat.le_refl _⟩
  | pow2 k =>
    dsimp only [emitX64ConstUdiv64Plan]
    generalize k.toUInt8 = i
    exact ⟨rfl, by macro_size⟩
  | mulShift mm sh =>
    dsimp only [emitX64ConstUdiv64Plan]
    generalize sh.toUInt8 = i
    have h0 := pure_imm64 b rax mm
    revert h0
    generalize emitImm64Compact b rax mm = b0
    intro h0
    exact pure_trans h0 ⟨by x64_fix, by macro_size⟩
  | mulAddShift mm sh =>
    dsimp only [emitX64ConstUdiv64Plan]
    generalize (sh - 1).toUInt8 = i
    have h0 := pure_imm64 b rax mm
    revert h0
    generalize emitImm64Compact b rax mm = b0
    intro h0
    exact pure_trans h0 ⟨by x64_fix, by macro_size⟩

theorem pure_constUdiv32Plan (b : CodeBuf) (dst : X64Reg) (pl : Udiv32Magic) :
    (emitX64ConstUdiv32Plan b dst pl).fixups = b.fixups ∧
      b.bytes.size ≤ (emitX64ConstUdiv32Plan b dst pl).bytes.size := by
  cases pl with
  | one =>
    dsimp only [emitX64ConstUdiv32Plan]
    exact ⟨rfl, by macro_size⟩
  | pow2 k =>
    dsimp only [emitX64ConstUdiv32Plan]
    generalize k.toUInt8 = i
    exact ⟨rfl, by macro_size⟩
  | umulh mm =>
    dsimp only [emitX64ConstUdiv32Plan]
    have h1 : (emitMov32rr b rax dst).fixups = b.fixups ∧
        b.bytes.size ≤ (emitMov32rr b rax dst).bytes.size := ⟨rfl, by macro_size⟩
    have h0 := pure_imm64 (emitMov32rr b rax dst) rdx mm
    revert h0
    generalize emitImm64Compact (emitMov32rr b rax dst) rdx mm = b0
    intro h0
    exact pure_trans (pure_trans h1 h0) ⟨by x64_fix, by macro_size⟩

/-- **`constUdiv64`, quotient form** (`dst := dst / d` for the non-zero constant `d` the macro
    encodes, with the plan `chooseUdiv64Magic` finds for it), at the bytes `emitX64Op` emits.
    A multiply plan uses `rdx`; when window 0 is spilled the emitter reloads it from `xmm5`. -/
theorem sim_emitX64Op_constUdiv64 (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {span cuT cuA r1 r2 r3 : UInt8} {a0 a1 : UInt32} {d : Fin 10} {pl : Udiv64Magic}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .constUdiv64 span cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1)
    (hdiv : (a0 &&& 1) = 0)
    (hplan : chooseUdiv64Magic (if ((a0 >>> 1) &&& 1) == 1 then a1.toUInt64
      else sext32To64 (Int32.ofUInt32 a1)) = some pl)
    (hfund : ((decodeMacroCu cuT : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + decodeMacroCu cuT))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietReload a.profile.feat x64Win0 5 (udiv64Clob pl && w0)) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (decodeMacroCu cuT) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) := by
  have hform := macro_constUdiv64_form b cuT cuA d r1 r2 r3 a0 a1 hdiv pl hplan
  rw [hop, emitX64Op_regMacro (kind := .constUdiv64) trivial] at ext ⊢
  dsimp only at ext ⊢
  rw [macroToBuf_of_clob0 (c0 := udiv64Clob pl) (by rw [hform]), hform] at ext ⊢
  dsimp only at ext ⊢
  have hd0 : (if ((a0 >>> 1) &&& 1) == 1 then a1.toUInt64
      else sext32To64 (Int32.ofUInt32 a1)) ≠ 0 := by
    intro h0
    rw [h0, show chooseUdiv64Magic 0 = none from rfl] at hplan
    cases hplan
  have hg : stepPackedIr ir sys st =
      stepMacroFixed { st with coldMidBlock := false } (decodeMacroCu cuT)
        (wroteSpan st d.val.toUInt8
          (UInt64.ofNat ((st.vm.getReg d.val.toUInt8).toNat /
            (if ((a0 >>> 1) &&& 1) == 1 then a1.toUInt64
             else sext32To64 (Int32.ofUInt32 a1)).toNat))
          (st.vm.pc + (if span == 0 then 1 else span.toNat)) (decodeMacroCu cuT)) := by
    rw [stepPackedIr_hot hcu hpc hcold hop]
    have e : stepOpView ir sys (.macroOp .constUdiv64 span cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1)
        { st with coldMidBlock := false } false =
        if (if ((a0 >>> 1) &&& 1) == 1 then a1.toUInt64
            else sext32To64 (Int32.ofUInt32 a1)) == 0 then
          PackedStepOutcome.halt .divByZeroOrOverflow
            { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO }
        else stepMacroFixed { st with coldMidBlock := false } (decodeMacroCu cuT)
          (wroteSpan st d.val.toUInt8
            (if (a0 &&& 1) == 1 then st.vm.getReg d.val.toUInt8 %
                (if ((a0 >>> 1) &&& 1) == 1 then a1.toUInt64
                 else sext32To64 (Int32.ofUInt32 a1))
             else st.vm.getReg d.val.toUInt8 /
                (if ((a0 >>> 1) &&& 1) == 1 then a1.toUInt64
                 else sext32To64 (Int32.ofUInt32 a1)))
            (st.vm.pc + (if span == 0 then 1 else span.toNat)) (decodeMacroCu cuT)) := rfl
    rw [e, ite_eq_right (by simpa using hd0), hdiv, u64_div_ofNat]
    rfl
  exact sim_spanFixed a base (xu := 5) (by decide) (Or.inl rfl) hrel
    (guest_fixed hg (decodeMacroCu_pos cuT) hfund) (spanSucc_wroteSpan (fin10_ne10 d))
    (mask_dst02f_hot d) (mask_dst02f_cu d) hw wf (pure_constUdiv64Plan b (hostReg d) pl) ext hat
    (fun hem => ⟨_, x64Spec_emitX64ConstUdiv64Plan a.profile defaultZoneMap b _ base _ st.vm d _
      pl (chooseUdiv64Magic_valid _ pl hplan) hem⟩)

/-- **`constUdiv32`, quotient form** (`dst := zext32 (dst32 / d)` for the non-zero constant
    `d`, with the plan `chooseUdiv32Magic` finds for it), at the bytes `emitX64Op` emits. The
    multiply plan uses `rdx`; when window 0 is spilled the emitter reloads it from `xmm5`. -/
theorem sim_emitX64Op_constUdiv32 (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {span cuT cuA r1 r2 r3 : UInt8} {a0 a1 : UInt32} {d : Fin 10} {pl : Udiv32Magic}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .constUdiv32 span cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1)
    (hdiv : (a0 &&& 1) = 0) (hplan : chooseUdiv32Magic a1 = some pl)
    (hfund : ((decodeMacroCu cuT : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + decodeMacroCu cuT))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietReload a.profile.feat x64Win0 5 (udiv32Clob pl && w0)) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (decodeMacroCu cuT) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) := by
  have hform := macro_constUdiv32_form b cuT cuA d r1 r2 r3 a0 a1 hdiv pl hplan
  rw [hop, emitX64Op_regMacro (kind := .constUdiv32) trivial] at ext ⊢
  dsimp only at ext ⊢
  rw [macroToBuf_of_clob0 (c0 := udiv32Clob pl) (by rw [hform]), hform] at ext ⊢
  dsimp only at ext ⊢
  have hd0 : a1 ≠ 0 := by
    intro h0
    rw [h0, show chooseUdiv32Magic 0 = none from rfl] at hplan
    cases hplan
  have hg : stepPackedIr ir sys st =
      stepMacroFixed { st with coldMidBlock := false } (decodeMacroCu cuT)
        (wroteSpan st d.val.toUInt8 ((st.vm.getReg d.val.toUInt8).toUInt32 / a1).toUInt64
          (st.vm.pc + (if span == 0 then 1 else span.toNat)) (decodeMacroCu cuT)) := by
    rw [stepPackedIr_hot hcu hpc hcold hop]
    have e : stepOpView ir sys (.macroOp .constUdiv32 span cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1)
        { st with coldMidBlock := false } false =
        if a1 == 0 then
          PackedStepOutcome.halt .divByZeroOrOverflow
            { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO }
        else stepMacroFixed { st with coldMidBlock := false } (decodeMacroCu cuT)
          (wroteSpan st d.val.toUInt8
            (if (a0 &&& 1) == 1 then (st.vm.getReg d.val.toUInt8).toUInt32 % a1
             else (st.vm.getReg d.val.toUInt8).toUInt32 / a1).toUInt64
            (st.vm.pc + (if span == 0 then 1 else span.toNat)) (decodeMacroCu cuT)) := rfl
    rw [e, ite_eq_right (by simpa using hd0), hdiv]
    rfl
  exact sim_spanFixed a base (xu := 5) (by decide) (Or.inl rfl) hrel
    (guest_fixed hg (decodeMacroCu_pos cuT) hfund) (spanSucc_wroteSpan (fin10_ne10 d))
    (mask_dst02f_hot d) (mask_dst02f_cu d) hw wf (pure_constUdiv32Plan b (hostReg d) pl) ext hat
    (fun hem => ⟨_, x64Spec_emitX64ConstUdiv32Plan a.profile defaultZoneMap b _ base _ st.vm d a1
      pl (chooseUdiv32Magic_valid a1 pl hplan) hem⟩)


/-! ## Fixup-free emission, compositionally -/

/-- `b'` is `b` with bytes appended and no fixup recorded. -/
def Pure (b b' : CodeBuf) : Prop := b'.fixups = b.fixups ∧ b.bytes.size ≤ b'.bytes.size

theorem Pure.refl (b : CodeBuf) : Pure b b := ⟨rfl, Nat.le_refl _⟩

theorem Pure.trans {b b1 b2 : CodeBuf} (h1 : Pure b b1) (h2 : Pure b1 b2) : Pure b b2 :=
  pure_trans h1 h2

theorem Pure.push {b b1 b2 : CodeBuf} {bs : List UInt8}
    (hb : b2.bytes = CodeBuf.pushBytes b1.bytes bs) (hf : b2.fixups = b1.fixups)
    (h : Pure b b1) : Pure b b2 :=
  ⟨hf.trans h.1, by rw [hb, CodeBuf.pushBytes_size]; exact Nat.le_trans h.2 (Nat.le_add_right _ _)⟩

theorem Pure.ite {b x y : CodeBuf} {c : Prop} [Decidable c] (hx : Pure b x) (hy : Pure b y) :
    Pure b (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem Pure.cmpImm {b b1 : CodeBuf} (cond : JmpCond) (lhs : Sbpf.Reg) (imm : Int32)
    (h : Pure b b1) : Pure b (emitX64Cmp64Imm b1 cond lhs imm) :=
  h.trans (by
    dsimp only [emitX64Cmp64Imm, resolveGuestSrc]
    exact ⟨by x64_fix, by macro_size⟩)

theorem Pure.cmpReg {b b1 : CodeBuf} (cond : JmpCond) (lhs rhs : Sbpf.Reg) (h : Pure b b1) :
    Pure b (emitX64Cmp64Reg b1 cond lhs rhs) :=
  h.trans (by
    dsimp only [emitX64Cmp64Reg]
    exact ⟨by x64_fix, by macro_size⟩)

theorem Pure.cuRefund {b b1 : CodeBuf} (tmp : X64Reg) (cc : X64Cond) (cuT cuA : UInt8)
    (h : Pure b b1) : Pure b (emitX64MacroCuRefund b1 tmp cc cuT cuA) :=
  h.trans (by
    dsimp only [emitX64MacroCuRefund]
    exact ⟨by x64_fix, by macro_size⟩)

theorem Pure.loadGuestReg {b b1 : CodeBuf} (dst : X64Reg) (r : Sbpf.Reg) (h : Pure b b1) :
    Pure b (emitLoadGuestReg b1 dst r) :=
  h.trans (by
    dsimp only [emitLoadGuestReg]
    exact ⟨by x64_fix, by macro_size⟩)

syntax "macro_pure" : tactic
macro_rules
  | `(tactic| macro_pure) => `(tactic| repeat' (first
      | with_reducible exact Pure.refl _
      | with_reducible refine Pure.cmpImm _ _ _ ?_
      | with_reducible refine Pure.cmpReg _ _ _ ?_
      | with_reducible refine Pure.cuRefund _ _ _ _ ?_
      | with_reducible refine Pure.loadGuestReg _ _ ?_
      | ((with_reducible refine Pure.push (emitCmovcc64rr_bytes _ _ _ _) ?_ ?_) <;> first | rfl | skip)
      | ((with_reducible refine Pure.push (emitSetcc8r_bytes _ _ _) ?_ ?_) <;> first | rfl | skip)
      | ((with_reducible refine Pure.push (emitMovzx8_64_bytes _ _ _) ?_ ?_) <;> first | rfl | skip)
      | ((with_reducible refine Pure.push (emitAlu64rr_bytes _ _ _ _) ?_ ?_) <;> first | rfl | skip)
      | ((with_reducible refine Pure.push (emitAlu32rr_bytes _ _ _ _) ?_ ?_) <;> first | rfl | skip)
      | ((with_reducible refine Pure.push (emitMov32ri_bytes _ _ _) ?_ ?_) <;> first | rfl | skip)
      | ((with_reducible refine Pure.push (emitLea64Disp_bytes _ _ _ _) ?_ ?_) <;> first | rfl | skip)
      | ((with_reducible refine Pure.push (emitAdc64rr_bytes _ _ _) ?_ ?_) <;> first | rfl | skip)
      | ((with_reducible refine Pure.push (emitSbb64rr_bytes _ _ _) ?_ ?_) <;> first | rfl | skip)
      | ((with_reducible refine Pure.push (emitMov64rm_bytes _ _ _ _) ?_ ?_) <;> first | rfl | skip)
      | with_reducible refine Pure.ite ?_ ?_))

/-! ## Conditional macros -/

theorem stepMacroCond_pos (st0 : PackedIrState) (cost : Nat) (hpos : 1 ≤ cost)
    (oocPc : Nat → Nat) (nextSt : PackedIrState) (hfund : (cost : Int) ≤ st0.vm.cu.toInt) :
    (stepMacroCond st0 cost oocPc nextSt = .cont nextSt ∧ cost = 1) ∨
    ∃ short, stepMacroCond st0 cost oocPc nextSt = .contSpan (cost - 1) nextSt short ∧
      1 < cost := by
  have hmax : Nat.max 1 cost = cost := Nat.max_eq_right hpos
  have h := stepMacroCond_funded st0 cost oocPc nextSt (by rw [hmax]; exact hfund)
  rw [hmax] at h
  exact h

/-- The guest step once it is known to be `stepMacroCond` at a cost the guest holds. -/
theorem guest_cond_of_eq {ir : PackedIrProg} {sys : SyscallHandler} {st st0 : PackedIrState}
    {cost : Nat} {oocPc : Nat → Nat} {nextSt : PackedIrState}
    (h : stepPackedIr ir sys st = stepMacroCond st0 cost oocPc nextSt) (hpos : 1 ≤ cost)
    (hfund : (cost : Int) ≤ st0.vm.cu.toInt) :
    (stepPackedIr ir sys st = .cont nextSt ∧ cost = 1) ∨
    ∃ short, stepPackedIr ir sys st = .contSpan (cost - 1) nextSt short ∧ 1 < cost := by
  rw [h]
  exact stepMacroCond_pos st0 cost hpos oocPc nextSt hfund

theorem ite_decide {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if decide p then x else y) = if p then x else y := by
  by_cases h : p <;> simp [h]

theorem macroCost_pos (cuT cuA : UInt8) (t : Bool) :
    1 ≤ (if t then decodeMacroCu cuT else decodeMacroCu cuA) := by
  cases t
  · exact decodeMacroCu_pos cuA
  · exact decodeMacroCu_pos cuT

theorem macroCost_le (cuT cuA : UInt8) (t : Bool) :
    (if t then decodeMacroCu cuT else decodeMacroCu cuA) ≤
      max (decodeMacroCu cuT) (decodeMacroCu cuA) := by
  cases t
  · exact Nat.le_max_right _ _
  · exact Nat.le_max_left _ _

/-- The refund the emitted code adds to the meter is the block's debit for the macro less the
    cost of the outcome that occurred. -/
theorem macroCuRefundVal_eq (cuT cuA : UInt8) (t : Bool) :
    macroCuRefundVal cuT cuA t =
      max (decodeMacroCu cuT) (decodeMacroCu cuA) -
        (if t then decodeMacroCu cuT else decodeMacroCu cuA) := by
  cases t <;> rfl

theorem u32_and_ff_toUInt8 (x : UInt32) : (x &&& 0xFF).toUInt8 = x.toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, UInt32.toNat_toUInt8, UInt32.toNat_and]
  have h : x.toNat &&& (0xFF : UInt32).toNat = x.toNat % 2 ^ 8 :=
    Nat.and_two_pow_sub_one_eq_mod _ 8
  rw [h]
  omega

/-- The guest's verdict on the compare of a `csel64` macro. -/
def cselTaken (vm : VmState) (r1 : UInt8) (a0 a1 : UInt32) : Bool :=
  evalJcc64 (jmpCondOfU8 (a0 &&& 0xFF).toUInt8) (vm.getReg r1)
    (if ((a0 >>> 8) &&& 1) == 1 then sext32To64 (Int32.ofUInt32 a1)
     else vm.getReg ((a0 >>> 16) &&& 0xFF).toUInt8)

/-- The guest's verdict on the compare of a `boolCset64` macro. -/
def csetTaken (vm : VmState) (r1 r2 : UInt8) (a0 a1 : UInt32) : Bool :=
  evalJcc64 (jmpCondOfU8 (a0 &&& 0xFF).toUInt8) (vm.getReg r1)
    (if ((a0 >>> 8) &&& 1) == 1 then sext32To64 (Int32.ofUInt32 a1) else vm.getReg r2)

theorem cselTaken_eq (vm : VmState) (r1 : UInt8) (a0 a1 : UInt32) :
    cselTaken vm r1 a0 a1 =
      evalJcc64 (jmpCondOfU8 a0.toUInt8) (vm.getReg r1)
        (if ((a0 >>> 8) &&& 1) == 1 then sext32To64 (Int32.ofUInt32 a1)
         else vm.getReg (a0 >>> 16).toUInt8) := by
  unfold cselTaken
  rw [u32_and_ff_toUInt8, u32_and_ff_toUInt8]

theorem csetTaken_eq (vm : VmState) (r1 r2 : UInt8) (a0 a1 : UInt32) :
    csetTaken vm r1 r2 a0 a1 =
      evalJcc64 (jmpCondOfU8 a0.toUInt8) (vm.getReg r1)
        (if ((a0 >>> 8) &&& 1) == 1 then sext32To64 (Int32.ofUInt32 a1) else vm.getReg r2) := by
  unfold csetTaken
  rw [u32_and_ff_toUInt8]

/-- The conditional macros that write one register: kind, operands `r1 r2 r3 arg0 arg1`, the
    value the guest writes, and whether the outcome charged `cuTaken` occurs. -/
inductive MacroCond (vm : VmState) :
    MacroKind → UInt8 → UInt8 → UInt8 → UInt32 → UInt32 → UInt64 → Bool → Prop
  | csel64 (r1 r2 r3 : UInt8) (a0 a1 : UInt32) :
      MacroCond vm .csel64 r1 r2 r3 a0 a1
        (if cselTaken vm r1 a0 a1 then vm.getReg r2 else vm.getReg r3) (cselTaken vm r1 a0 a1)
  | boolCset64 (r1 r2 r3 : UInt8) (a0 a1 : UInt32) :
      MacroCond vm .boolCset64 r1 r2 r3 a0 a1
        (if (csetTaken vm r1 r2 a0 a1 != (((a0 >>> 16) &&& 1) == 1)) then 1 else 0)
        (csetTaken vm r1 r2 a0 a1)
  | satSub64 (r1 r2 r3 : UInt8) (a0 a1 : UInt32) :
      MacroCond vm .satSub64 r1 r2 r3 a0 a1 (evalSatSub64 (vm.getReg r1) (vm.getReg r2))
        (decide (vm.getReg r1 ≥ vm.getReg r2))
  | uMin64 (r1 r2 r3 : UInt8) (a0 a1 : UInt32) :
      MacroCond vm .uMin64 r1 r2 r3 a0 a1
        (if vm.getReg r1 < vm.getReg r2 then vm.getReg r1 else vm.getReg r2)
        (decide (vm.getReg r1 < vm.getReg r2))
  | uMax64 (r1 r2 r3 : UInt8) (a0 a1 : UInt32) :
      MacroCond vm .uMax64 r1 r2 r3 a0 a1
        (if vm.getReg r1 > vm.getReg r2 then vm.getReg r1 else vm.getReg r2)
        (decide (vm.getReg r1 > vm.getReg r2))

/-- The guest step of a conditional one-register macro whose cost on the outcome that occurs
    the guest holds: the internal out-of-compute edge is not taken, the register is written
    and that cost is charged in one step. -/
theorem guest_macroCond {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {kind : MacroKind} {span cuT cuA r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32} {v : UInt64}
    {taken : Bool} (hmc : MacroCond st.vm kind r1 r2 r3 a0 a1 v taken)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp kind span cuT cuA r0 r1 r2 r3 a0 a1)
    (hfund : (((if taken then decodeMacroCu cuT else decodeMacroCu cuA : Nat)) : Int) ≤
      st.vm.cu.toInt) :
    (stepPackedIr ir sys st = .cont (wroteSpan st r0 v
        (st.vm.pc + (if span == 0 then 1 else span.toNat))
        (if taken then decodeMacroCu cuT else decodeMacroCu cuA)) ∧
      (if taken then decodeMacroCu cuT else decodeMacroCu cuA) = 1) ∨
    ∃ short, stepPackedIr ir sys st = .contSpan
        ((if taken then decodeMacroCu cuT else decodeMacroCu cuA) - 1)
        (wroteSpan st r0 v (st.vm.pc + (if span == 0 then 1 else span.toNat))
          (if taken then decodeMacroCu cuT else decodeMacroCu cuA)) short ∧
      1 < (if taken then decodeMacroCu cuT else decodeMacroCu cuA) := by
  have hstep := stepPackedIr_hot (sys := sys) hcu hpc hcold hop
  have hpos := macroCost_pos cuT cuA taken
  cases hmc with
  | csel64 r1 r2 r3 a0 a1 =>
    exact guest_cond_of_eq (st0 := { st with coldMidBlock := false }) (hstep.trans rfl) hpos hfund
  | boolCset64 r1 r2 r3 a0 a1 =>
    exact guest_cond_of_eq (st0 := { st with coldMidBlock := false }) (hstep.trans rfl) hpos hfund
  | satSub64 r1 r2 r3 a0 a1 =>
    rw [ite_decide] at hfund hpos ⊢
    exact guest_cond_of_eq (st0 := { st with coldMidBlock := false }) (hstep.trans rfl) hpos hfund
  | uMin64 r1 r2 r3 a0 a1 =>
    rw [ite_decide] at hfund hpos ⊢
    exact guest_cond_of_eq (st0 := { st with coldMidBlock := false }) (hstep.trans rfl) hpos hfund
  | uMax64 r1 r2 r3 a0 a1 =>
    rw [ite_decide] at hfund hpos ⊢
    exact guest_cond_of_eq (st0 := { st with coldMidBlock := false }) (hstep.trans rfl) hpos hfund

theorem condMask_hot (d : Fin 10) :
    ((condMacroMask d &&& hotMask) == condMacroMask d) = true := by
  revert d; decide

/-- Such a macro computes in `rax` and its target; the window registers are not in its footprint. -/
theorem condMask_w (d : Fin 10) : ((condMacroMask d &&& (regBit rdx.val ||| regBit rcx.val)) == 0) = true := by
  revert d; decide

/-- **A conditional one-register macro at the bytes `emitX64Op` emits for it.** The block
    holds `n + max ct ca` units of debit before the slot and `n` after; the guest is charged
    `ct` or `ca` by the outcome, and the host spec of the macro's bytes refunds the rest. -/
theorem sim_emitX64Op_macroCond (a : X64Arch) (base : Addr) {zones : ZoneMap} {m : UInt32}
    {b cb : CodeBuf} {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks}
    {plan : MachPlan} {paid : Int} {cuB : Nat} {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)}
    {n : Int} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {kind : MacroKind} {span cuT cuA r1 r2 r3 : UInt8}
    {a0 a1 : UInt32} {v : UInt64} {taken : Bool} {d : Fin 10}
    (hmc : MacroCond st.vm kind r1 r2 r3 a0 a1 v taken)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp kind span cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1)
    (hfund : (((if taken then decodeMacroCu cuT else decodeMacroCu cuA : Nat)) : Int) ≤
      st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + max (decodeMacroCu cuT) (decodeMacroCu cuA)))
    (hm : ((m &&& hotMask) == m) = true) (hmw : ((m &&& (regBit rdx.val ||| regBit rcx.val)) == 0) = true)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hpure : Pure b (emitX64MacroStraightLine b kind cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1).1)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (spec : EmittedAt b (emitX64MacroStraightLine b kind cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1).1
        (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) →
      ∃ k, X64StepSpec a.profile zones k m 0
        (fun s => s.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size) ∧
          CodeBuf.LoadedX64 a.profile.feat s base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel st.vm s)
        (fun s s' =>
          s'.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size +
            ((emitX64MacroStraightLine b kind cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1).1.bytes.size -
              b.bytes.size)) ∧
          CodeBuf.LoadedX64 a.profile.feat s' base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel (st.vm.setReg d.val.toUInt8 v) s' ∧
          s'.cpu.gpr.get x64Cu =
            s.cpu.gpr.get x64Cu + BitVec.ofNat 64 (macroCuRefundVal cuT cuA taken))) :
    SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (if taken then decodeMacroCu cuT else decodeMacroCu cuA) n
      (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) := by
  have hk : RegMacro kind ∧ NoClob kind := by cases hmc <;> exact ⟨trivial, trivial⟩
  rw [hop, emitX64Op_regMacro hk.1] at ext ⊢
  dsimp only at ext ⊢
  rw [macroToBuf_of_noClob (macro_noClob hk.2 _ _ _ _ _ _ _ _ _)] at ext ⊢
  have succ := spanSucc_wroteSpan (st := st) (v := v) (next := st.vm.pc + (if span == 0 then 1 else span.toNat))
    (c := if taken then decodeMacroCu cuT else decodeMacroCu cuA) (fin10_ne10 d)
  obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw hpure.1 hpure.2 ext wf
  obtain ⟨k, hspec⟩ := spec hem
  obtain ⟨mt, hstep, hf, hrip, hload, hsim, hcuR⟩ :=
    a.of_execSteps (hspec.sound ms.1 hrel.1.1 ⟨hat.1, hat.2, hrel.1⟩) ms.2
  refine ⟨_, mt, k, guest_macroCond hmc hcu hpc hcold hop hfund, rfl, succ.cu, succ.size, succ.cold, hstep,
    ⟨x64SimRel_of_regs hsim succ.regs, ?_⟩, ⟨by rw [hoff]; exact hrip, hload⟩,
    ⟨quietFrame hf hm, succ.mem, succ.frames, succ.r10⟩, hf.gpr rdx (mask_part hmw).1, hf.gpr rcx (mask_part hmw).2⟩
  rw [hcuR, macroCuRefundVal_eq, hrel.2, succ.cu]
  exact cu_refund_span st.vm.cu n _ _ (macroCost_le cuT cuA taken)

theorem pure_macro_csel64 (b : CodeBuf) (cuT cuA : UInt8) (d l t f : Fin 10) (a0 a1 : UInt32) :
    Pure b (emitX64MacroStraightLine b .csel64 cuT cuA d.val.toUInt8 l.val.toUInt8 t.val.toUInt8 f.val.toUInt8 a0 a1).1 := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc]
  simp only [fin10_not_ge10 d, fin10_lt10 t, fin10_lt10 f, ↓reduceIte, hostRegOf_fin10]
  macro_pure

/-- **`csel64`** (`dst := if lhs ⋈ rhs then tReg else fReg`): compare, optional `MOV`, `CMOVcc`
    and the cost refund, at the bytes `emitX64Op` emits. A register right-hand side must be one
    of `r0..r9`. -/
theorem sim_emitX64Op_csel64 (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {span cuT cuA : UInt8} {d l t f : Fin 10} {a0 a1 : UInt32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .csel64 span cuT cuA d.val.toUInt8 l.val.toUInt8 t.val.toUInt8 f.val.toUInt8 a0 a1)
    (hrhs : ((a0 >>> 8) &&& 1) = 1 ∨ (a0 >>> 16).toUInt8.toNat < 10)
    (hfund : (((if cselTaken st.vm l.val.toUInt8 a0 a1 then decodeMacroCu cuT else decodeMacroCu cuA : Nat)) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + max (decodeMacroCu cuT) (decodeMacroCu cuA)))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (if cselTaken st.vm l.val.toUInt8 a0 a1 then decodeMacroCu cuT else decodeMacroCu cuA) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) :=
  sim_emitX64Op_macroCond a base (zones := defaultZoneMap)
    (MacroCond.csel64 l.val.toUInt8 t.val.toUInt8 f.val.toUInt8 a0 a1) hcu hpc hcold hop hfund hrel (condMask_hot d) (condMask_w d) hw wf
    (pure_macro_csel64 b cuT cuA _ _ _ _ _ _) ext hat
    (fun hem => by
      rw [cselTaken_eq]
      exact x64Spec_macro_csel64 a.profile defaultZoneMap b _ base _ st.vm cuT cuA d l t f a0 a1
        hrhs hem)

theorem pure_macro_boolCset64 (b : CodeBuf) (cuT cuA : UInt8) (d l r : Fin 10) (r3 : UInt8) (a0 a1 : UInt32) :
    Pure b (emitX64MacroStraightLine b .boolCset64 cuT cuA d.val.toUInt8 l.val.toUInt8 r.val.toUInt8 r3 a0 a1).1 := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc]
  simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10]
  macro_pure

/-- **`boolCset64`** (`dst := (lhs ⋈ rhs) != invert`): compare, `SETcc`, `MOVZX` and the cost
    refund, at the bytes `emitX64Op` emits. -/
theorem sim_emitX64Op_boolCset64 (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {span cuT cuA : UInt8} {d l r : Fin 10} {r3 : UInt8} {a0 a1 : UInt32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .boolCset64 span cuT cuA d.val.toUInt8 l.val.toUInt8 r.val.toUInt8 r3 a0 a1)
    (hfund : (((if csetTaken st.vm l.val.toUInt8 r.val.toUInt8 a0 a1 then decodeMacroCu cuT else decodeMacroCu cuA : Nat)) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + max (decodeMacroCu cuT) (decodeMacroCu cuA)))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (if csetTaken st.vm l.val.toUInt8 r.val.toUInt8 a0 a1 then decodeMacroCu cuT else decodeMacroCu cuA) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) :=
  sim_emitX64Op_macroCond a base (zones := defaultZoneMap)
    (MacroCond.boolCset64 l.val.toUInt8 r.val.toUInt8 r3 a0 a1) hcu hpc hcold hop hfund hrel (condMask_hot d) (condMask_w d) hw wf
    (pure_macro_boolCset64 b cuT cuA _ _ _ _ _ _) ext hat
    (fun hem => by
      rw [csetTaken_eq]
      exact ⟨_, x64Spec_macro_boolCset64 a.profile defaultZoneMap b _ base _ st.vm cuT cuA d l r
        r3 a0 a1 hem⟩)

theorem pure_macro_satSub64 (b : CodeBuf) (cuT cuA : UInt8) (d l r : Fin 10) (r3 : UInt8) (a0 a1 : UInt32) :
    Pure b (emitX64MacroStraightLine b .satSub64 cuT cuA d.val.toUInt8 l.val.toUInt8 r.val.toUInt8 r3 a0 a1).1 := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc]
  simp only [fin10_not_ge10 d, fin10_lt10 r, ↓reduceIte, hostRegOf_fin10]
  macro_pure

/-- **`satSub64`** (`dst := if lhs ≥ rhs then lhs - rhs else 0`), in every aliasing pattern, at
    the bytes `emitX64Op` emits. -/
theorem sim_emitX64Op_satSub64 (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {span cuT cuA : UInt8} {d l r : Fin 10} {r3 : UInt8} {a0 a1 : UInt32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .satSub64 span cuT cuA d.val.toUInt8 l.val.toUInt8 r.val.toUInt8 r3 a0 a1)
    (hfund : (((if decide (st.vm.getReg l.val.toUInt8 ≥ st.vm.getReg r.val.toUInt8) then decodeMacroCu cuT else decodeMacroCu cuA : Nat)) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + max (decodeMacroCu cuT) (decodeMacroCu cuA)))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (if decide (st.vm.getReg l.val.toUInt8 ≥ st.vm.getReg r.val.toUInt8) then decodeMacroCu cuT else decodeMacroCu cuA) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) :=
  sim_emitX64Op_macroCond a base (zones := defaultZoneMap)
    (MacroCond.satSub64 l.val.toUInt8 r.val.toUInt8 r3 a0 a1) hcu hpc hcold hop hfund hrel (condMask_hot d) (condMask_w d) hw wf
    (pure_macro_satSub64 b cuT cuA _ _ _ _ _ _) ext hat
    (fun hem => by
      exact x64Spec_macro_satSub64 a.profile defaultZoneMap b _ base _ st.vm cuT cuA d l r r3 a0 a1
        hem)

theorem pure_macro_uMin64 (b : CodeBuf) (cuT cuA : UInt8) (d l r : Fin 10) (r3 : UInt8) (a0 a1 : UInt32) :
    Pure b (emitX64MacroStraightLine b .uMin64 cuT cuA d.val.toUInt8 l.val.toUInt8 r.val.toUInt8 r3 a0 a1).1 := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc]
  simp only [fin10_not_ge10 d, fin10_lt10 l, fin10_lt10 r, ↓reduceIte, hostRegOf_fin10]
  macro_pure

/-- **`uMin64`** (`dst := min lhs rhs`, unsigned), at the bytes `emitX64Op` emits. -/
theorem sim_emitX64Op_uMin64 (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {span cuT cuA : UInt8} {d l r : Fin 10} {r3 : UInt8} {a0 a1 : UInt32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .uMin64 span cuT cuA d.val.toUInt8 l.val.toUInt8 r.val.toUInt8 r3 a0 a1)
    (hfund : (((if decide (st.vm.getReg l.val.toUInt8 < st.vm.getReg r.val.toUInt8) then decodeMacroCu cuT else decodeMacroCu cuA : Nat)) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + max (decodeMacroCu cuT) (decodeMacroCu cuA)))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (if decide (st.vm.getReg l.val.toUInt8 < st.vm.getReg r.val.toUInt8) then decodeMacroCu cuT else decodeMacroCu cuA) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) :=
  sim_emitX64Op_macroCond a base (zones := defaultZoneMap)
    (MacroCond.uMin64 l.val.toUInt8 r.val.toUInt8 r3 a0 a1) hcu hpc hcold hop hfund hrel (condMask_hot d) (condMask_w d) hw wf
    (pure_macro_uMin64 b cuT cuA _ _ _ _ _ _) ext hat
    (fun hem => by
      exact x64Spec_macro_uMin64 a.profile defaultZoneMap b _ base _ st.vm cuT cuA d l r r3 a0 a1
        hem)

theorem pure_macro_uMax64 (b : CodeBuf) (cuT cuA : UInt8) (d l r : Fin 10) (r3 : UInt8) (a0 a1 : UInt32) :
    Pure b (emitX64MacroStraightLine b .uMax64 cuT cuA d.val.toUInt8 l.val.toUInt8 r.val.toUInt8 r3 a0 a1).1 := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc]
  simp only [fin10_not_ge10 d, fin10_lt10 l, fin10_lt10 r, ↓reduceIte, hostRegOf_fin10]
  macro_pure

/-- **`uMax64`** (`dst := max lhs rhs`, unsigned), at the bytes `emitX64Op` emits. -/
theorem sim_emitX64Op_uMax64 (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {span cuT cuA : UInt8} {d l r : Fin 10} {r3 : UInt8} {a0 a1 : UInt32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .uMax64 span cuT cuA d.val.toUInt8 l.val.toUInt8 r.val.toUInt8 r3 a0 a1)
    (hfund : (((if decide (st.vm.getReg l.val.toUInt8 > st.vm.getReg r.val.toUInt8) then decodeMacroCu cuT else decodeMacroCu cuA : Nat)) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + max (decodeMacroCu cuT) (decodeMacroCu cuA)))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (if decide (st.vm.getReg l.val.toUInt8 > st.vm.getReg r.val.toUInt8) then decodeMacroCu cuT else decodeMacroCu cuA) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) :=
  sim_emitX64Op_macroCond a base (zones := defaultZoneMap)
    (MacroCond.uMax64 l.val.toUInt8 r.val.toUInt8 r3 a0 a1) hcu hpc hcold hop hfund hrel (condMask_hot d) (condMask_w d) hw wf
    (pure_macro_uMax64 b cuT cuA _ _ _ _ _ _) ext hat
    (fun hem => by
      exact x64Spec_macro_uMax64 a.profile defaultZoneMap b _ base _ st.vm cuT cuA d l r r3 a0 a1
        hem)


/-! ## 128-bit add and subtract -/

theorem u128Mask_hot (lo hi : Fin 10) :
    ((u128MacroMask lo hi &&& hotMask) == u128MacroMask lo hi) = true := by
  revert lo hi; decide

theorem spanSucc_setReg2 {st : PackedIrState} {d1 d2 : Sbpf.Reg} {v1 v2 : UInt64}
    {next c : Nat} (h1 : d1.toNat ≠ 10) (h2 : d2.toNat ≠ 10) :
    SpanSucc st
      (PackedIrState.setReg2
        { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt (c : Int) },
                  coldMidBlock := false } d1 v1 d2 v2 next)
      c ((st.vm.setReg d1 v1).setReg d2 v2) :=
  ⟨rfl, rfl, by simp [PackedIrState.setReg2, VmState.setReg], rfl, rfl, rfl,
    (vmState_getReg_setReg_ne _ d2 10 v2 (fun h => h2 (by rw [← h]; rfl))).trans
      (vmState_getReg_setReg_ne _ d1 10 v1 (fun h => h1 (by rw [← h]; rfl)))⟩

theorem macro_u128Add_clob (b : CodeBuf) (cuT cuA : UInt8) (lo hi ls hs : Fin 10) (a0 a1 : UInt32) :
    (emitX64MacroStraightLine b .u128Add cuT cuA lo.val.toUInt8 hi.val.toUInt8 ls.val.toUInt8 hs.val.toUInt8 a0 a1).2 =
      (false, lo.val.toUInt8 == hs.val.toUInt8 && (decodeMacroCu cuT != decodeMacroCu cuA)) := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc]
  simp only [fin10_not_ge10 lo, fin10_not_ge10 hi, fin10_not_ge10 hs, fin10_lt10 ls,
    fin10_not_ge10 ls, decide_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte]
  split <;> simp_all [decodeMacroCu, decodeMacroCuX64]

theorem pure_macro_u128Add (b : CodeBuf) (cuT cuA : UInt8) (lo hi ls hs : Fin 10)
    (a0 a1 : UInt32) :
    Pure b (emitX64MacroStraightLine b .u128Add cuT cuA lo.val.toUInt8 hi.val.toUInt8 ls.val.toUInt8 hs.val.toUInt8 a0 a1).1 := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc]
  simp only [fin10_not_ge10 lo, fin10_not_ge10 hi, fin10_not_ge10 hs, fin10_lt10 ls,
    decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hostRegOf_fin10]
  split <;> dsimp only <;> macro_pure

theorem macro_u128Sub_clob (b : CodeBuf) (cuT cuA : UInt8) (lo hi ls hs : Fin 10) (a0 a1 : UInt32) :
    (emitX64MacroStraightLine b .u128Sub cuT cuA lo.val.toUInt8 hi.val.toUInt8 ls.val.toUInt8 hs.val.toUInt8 a0 a1).2 =
      (false, lo.val.toUInt8 == hs.val.toUInt8 && (decodeMacroCu cuT != decodeMacroCu cuA)) := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc]
  simp only [fin10_not_ge10 lo, fin10_not_ge10 hi, fin10_not_ge10 hs, fin10_lt10 ls,
    fin10_not_ge10 ls, decide_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte]
  split <;> simp_all [decodeMacroCu, decodeMacroCuX64]

theorem pure_macro_u128Sub (b : CodeBuf) (cuT cuA : UInt8) (lo hi ls hs : Fin 10)
    (a0 a1 : UInt32) :
    Pure b (emitX64MacroStraightLine b .u128Sub cuT cuA lo.val.toUInt8 hi.val.toUInt8 ls.val.toUInt8 hs.val.toUInt8 a0 a1).1 := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc]
  simp only [fin10_not_ge10 lo, fin10_not_ge10 hi, fin10_not_ge10 hs, fin10_lt10 ls,
    decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hostRegOf_fin10]
  split <;> dsimp only <;> macro_pure

/-- **`u128Add`** (`(hi, lo) := (hi, lo) + (hiSrc, loSrc)` with the carry out of the low half),
    for `lo ≠ hi`, at the bytes `emitX64Op` emits. When `lo` is also the high source the cost
    refund uses `rcx`; if window 1 is spilled the emitter then reloads it from `xmm6`. -/
theorem sim_emitX64Op_u128Add (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {span cuT cuA : UInt8} {lo hi ls hs : Fin 10} {a0 a1 : UInt32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .u128Add span cuT cuA lo.val.toUInt8 hi.val.toUInt8 ls.val.toUInt8 hs.val.toUInt8 a0 a1)
    (hne : lo ≠ hi)
    (hfund : (((if decide (st.vm.getReg lo.val.toUInt8 + st.vm.getReg ls.val.toUInt8 ≥ st.vm.getReg ls.val.toUInt8)
        then decodeMacroCu cuT else decodeMacroCu cuA : Nat)) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + max (decodeMacroCu cuT) (decodeMacroCu cuA)))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietReload a.profile.feat x64Win1 6
        ((lo.val.toUInt8 == hs.val.toUInt8 && (decodeMacroCu cuT != decodeMacroCu cuA)) && w1)) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (if decide (st.vm.getReg lo.val.toUInt8 + st.vm.getReg ls.val.toUInt8 ≥ st.vm.getReg ls.val.toUInt8)
        then decodeMacroCu cuT else decodeMacroCu cuA) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) := by
  have hclob := macro_u128Add_clob b cuT cuA lo hi ls hs a0 a1
  rw [hop, emitX64Op_regMacro (kind := .u128Add) trivial] at ext ⊢
  dsimp only at ext ⊢
  rw [macroToBuf_of_clob1 hclob] at ext ⊢
  have hstep := stepPackedIr_hot (sys := sys) hcu hpc hcold hop
  rw [ite_decide] at hfund ⊢
  have hpos : 1 ≤ (if st.vm.getReg lo.val.toUInt8 + st.vm.getReg ls.val.toUInt8 ≥ st.vm.getReg ls.val.toUInt8
      then decodeMacroCu cuT else decodeMacroCu cuA) := by
    split
    · exact decodeMacroCu_pos cuT
    · exact decodeMacroCu_pos cuA
  have hle : (if st.vm.getReg lo.val.toUInt8 + st.vm.getReg ls.val.toUInt8 ≥ st.vm.getReg ls.val.toUInt8
      then decodeMacroCu cuT else decodeMacroCu cuA) ≤ max (decodeMacroCu cuT) (decodeMacroCu cuA) := by
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  have hg := guest_cond_of_eq (st0 := { st with coldMidBlock := false })
    (nextSt := PackedIrState.setReg2
      { st with
          vm := { st.vm with cu := st.vm.cu - Int64.ofInt (
            (if st.vm.getReg lo.val.toUInt8 + st.vm.getReg ls.val.toUInt8 ≥ st.vm.getReg ls.val.toUInt8
              then decodeMacroCu cuT else decodeMacroCu cuA : Nat) : Int) },
          coldMidBlock := false }
      lo.val.toUInt8 (st.vm.getReg lo.val.toUInt8 + st.vm.getReg ls.val.toUInt8)
      hi.val.toUInt8 (st.vm.getReg hi.val.toUInt8 + st.vm.getReg hs.val.toUInt8 +
        (if st.vm.getReg lo.val.toUInt8 + st.vm.getReg ls.val.toUInt8 ≥ st.vm.getReg ls.val.toUInt8 then 0 else 1))
      (st.vm.pc + (if span == 0 then 1 else span.toNat)))
    (hstep.trans rfl) hpos hfund
  refine sim_spanMacro a base (zones := defaultZoneMap) (xu := 6) (by decide) (Or.inr rfl) hrel
    hle hg (spanSucc_setReg2 (fin10_ne10 lo) (fin10_ne10 hi)) (u128Mask_hot lo hi) hw wf
    (pure_macro_u128Add b cuT cuA lo hi ls hs a0 a1) ext hat (fun hem => ?_)
  obtain ⟨k, hsp⟩ := x64Spec_macro_u128Add a.profile defaultZoneMap b _ base _ st.vm cuT cuA
    lo hi ls hs a0 a1 hne hem
  refine ⟨k, hsp.conseq (fun _ h => h) (fun s s' _ _ _ h => ⟨h.1, h.2.1, ?_, ?_⟩)⟩
  · simpa only [ite_decide] using h.2.2.1
  · rw [h.2.2.2, macroCuRefundVal_eq, ite_decide]

/-- **`u128Sub`** (`(hi, lo) := (hi, lo) - (hiSrc, loSrc)` with the borrow out of the low
    half), for `lo ≠ hi`, at the bytes `emitX64Op` emits. When `lo` is also the high source the
    cost refund uses `rcx`; if window 1 is spilled the emitter then reloads it from `xmm6`. -/
theorem sim_emitX64Op_u128Sub (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {span cuT cuA : UInt8} {lo hi ls hs : Fin 10} {a0 a1 : UInt32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .u128Sub span cuT cuA lo.val.toUInt8 hi.val.toUInt8 ls.val.toUInt8 hs.val.toUInt8 a0 a1)
    (hne : lo ≠ hi)
    (hfund : (((if decide (st.vm.getReg lo.val.toUInt8 ≥ st.vm.getReg ls.val.toUInt8)
        then decodeMacroCu cuT else decodeMacroCu cuA : Nat)) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + max (decodeMacroCu cuT) (decodeMacroCu cuA)))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietReload a.profile.feat x64Win1 6
        ((lo.val.toUInt8 == hs.val.toUInt8 && (decodeMacroCu cuT != decodeMacroCu cuA)) && w1)) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (if decide (st.vm.getReg lo.val.toUInt8 ≥ st.vm.getReg ls.val.toUInt8)
        then decodeMacroCu cuT else decodeMacroCu cuA) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) := by
  have hclob := macro_u128Sub_clob b cuT cuA lo hi ls hs a0 a1
  rw [hop, emitX64Op_regMacro (kind := .u128Sub) trivial] at ext ⊢
  dsimp only at ext ⊢
  rw [macroToBuf_of_clob1 hclob] at ext ⊢
  have hstep := stepPackedIr_hot (sys := sys) hcu hpc hcold hop
  have hg := guest_cond_of_eq (st0 := { st with coldMidBlock := false })
    (nextSt := PackedIrState.setReg2
      { st with
          vm := { st.vm with cu := st.vm.cu - Int64.ofInt (
            (if decide (st.vm.getReg lo.val.toUInt8 ≥ st.vm.getReg ls.val.toUInt8)
              then decodeMacroCu cuT else decodeMacroCu cuA : Nat) : Int) },
          coldMidBlock := false }
      lo.val.toUInt8 (st.vm.getReg lo.val.toUInt8 - st.vm.getReg ls.val.toUInt8)
      hi.val.toUInt8 (st.vm.getReg hi.val.toUInt8 - st.vm.getReg hs.val.toUInt8 -
        (if decide (st.vm.getReg lo.val.toUInt8 ≥ st.vm.getReg ls.val.toUInt8) then 0 else 1))
      (st.vm.pc + (if span == 0 then 1 else span.toNat)))
    (hstep.trans rfl) (macroCost_pos cuT cuA _) hfund
  refine sim_spanMacro a base (zones := defaultZoneMap) (xu := 6) (by decide) (Or.inr rfl) hrel
    (macroCost_le cuT cuA _) hg (spanSucc_setReg2 (fin10_ne10 lo) (fin10_ne10 hi))
    (u128Mask_hot lo hi) hw wf (pure_macro_u128Sub b cuT cuA lo hi ls hs a0 a1) ext hat
    (fun hem => ?_)
  obtain ⟨k, hsp⟩ := x64Spec_macro_u128Sub a.profile defaultZoneMap b _ base _ st.vm cuT cuA
    lo hi ls hs a0 a1 hne hem
  refine ⟨k, hsp.conseq (fun _ h => h) (fun s s' _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, ?_⟩)⟩
  rw [h.2.2.2, macroCuRefundVal_eq]

/-! ## The zero divisor -/

/-- For the divisor zero the macro emitter appends no bytes. -/
theorem macroToBuf_constUdiv64_zero (b : CodeBuf) (cuT cuA : UInt8) (d : Fin 10)
    (r1 r2 r3 : UInt8) (a0 a1 : UInt32) (w0 w1 : Bool)
    (hz : (if ((a0 >>> 1) &&& 1) == 1 then a1.toUInt64
      else sext32To64 (Int32.ofUInt32 a1)) = 0) :
    emitX64MacroStraightLineToBuf b .constUdiv64 cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1 w0 w1 =
      b := by
  have h : emitX64MacroStraightLine b .constUdiv64 cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1 =
      (b, false, false) := by
    dsimp only [emitX64MacroStraightLine]
    simp only [fin10_not_ge10 d, ↓reduceIte, hz, show chooseUdiv64Magic 0 = none from rfl]
  rw [macroToBuf_of_noClob (by rw [h]), h]

/-- For the divisor zero the guest halts with a division fault after charging one unit. -/
theorem guest_constUdiv64_zero {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {span cuT cuA r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .constUdiv64 span cuT cuA r0 r1 r2 r3 a0 a1)
    (hz : (if ((a0 >>> 1) &&& 1) == 1 then a1.toUInt64
      else sext32To64 (Int32.ofUInt32 a1)) = 0) :
    stepPackedIr ir sys st = .halt .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO } := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, stepMacroOp, hz, beq_self_eq_true, ↓reduceIte]

/-- For the divisor zero the 32-bit macro emitter appends no bytes. -/
theorem macroToBuf_constUdiv32_zero (b : CodeBuf) (cuT cuA : UInt8) (d : Fin 10)
    (r1 r2 r3 : UInt8) (a0 : UInt32) (w0 w1 : Bool) :
    emitX64MacroStraightLineToBuf b .constUdiv32 cuT cuA d.val.toUInt8 r1 r2 r3 a0 0 w0 w1 =
      b := by
  have h : emitX64MacroStraightLine b .constUdiv32 cuT cuA d.val.toUInt8 r1 r2 r3 a0 0 =
      (b, false, false) := by
    dsimp only [emitX64MacroStraightLine]
    simp only [fin10_not_ge10 d, ↓reduceIte, show chooseUdiv32Magic 0 = none from rfl]
  rw [macroToBuf_of_noClob (by rw [h]), h]

/-- For the divisor zero the guest halts with a division fault after charging one unit. -/
theorem guest_constUdiv32_zero {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {span cuT cuA r0 r1 r2 r3 : UInt8} {a0 : UInt32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .constUdiv32 span cuT cuA r0 r1 r2 r3 a0 0) :
    stepPackedIr ir sys st = .halt .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO } := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, stepMacroOp, beq_self_eq_true, ↓reduceIte]

/-! ## One-unit span steps, and plans that exist -/

/-- A span step of one unit is a slot step. -/
theorem SpanStep.toSlot {a : X64Arch} {E : Effect} {base : Addr} {img : ByteArray}
    {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {n : Int} {next off' : Nat}
    (h : SpanStep a E base img ir sys st ms 1 n next off') :
    SlotStep a E base img ir sys st ms n next off' := by
  obtain ⟨st', mt, k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rcases h1 with ⟨h1, _⟩ | ⟨_, _, hlt⟩
  · exact ⟨st', mt, k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · exact absurd hlt (by decide)

/-- The division plans the quotient lemmas ask for exist for an ordinary divisor. -/
theorem chooseUdiv64Magic_ten : (chooseUdiv64Magic 10).isSome = true := by decide +kernel

theorem chooseUdiv32Magic_ten : (chooseUdiv32Magic 10).isSome = true := by decide +kernel

#trjitt_verify_axioms emitX64Op_regMacro
#trjitt_verify_axioms sliceOp_macro
#trjitt_verify_axioms macro_noClob
#trjitt_verify_axioms sim_emitX64Op_rot64Imm
#trjitt_verify_axioms sim_emitX64Op_rot32Imm
#trjitt_verify_axioms sim_emitX64Op_ubfx64
#trjitt_verify_axioms sim_emitX64Op_shiftAdd64
#trjitt_verify_axioms sim_emitX64Op_sextShift64
#trjitt_verify_axioms SpanStep.weaken
#trjitt_verify_axioms cu_refund_span
#trjitt_verify_axioms sim_spanMacro
#trjitt_verify_axioms sim_spanFixed
#trjitt_verify_axioms sim_emitX64Op_zextShift64
#trjitt_verify_axioms macro_constUdiv64_form
#trjitt_verify_axioms macro_constUdiv32_form
#trjitt_verify_axioms sim_emitX64Op_constUdiv64
#trjitt_verify_axioms sim_emitX64Op_constUdiv32
#trjitt_verify_axioms guest_macroCond
#trjitt_verify_axioms sim_emitX64Op_macroCond
#trjitt_verify_axioms sim_emitX64Op_csel64
#trjitt_verify_axioms sim_emitX64Op_boolCset64
#trjitt_verify_axioms sim_emitX64Op_satSub64
#trjitt_verify_axioms sim_emitX64Op_uMin64
#trjitt_verify_axioms sim_emitX64Op_uMax64
#trjitt_verify_axioms sim_emitX64Op_u128Add
#trjitt_verify_axioms sim_emitX64Op_u128Sub
#trjitt_verify_axioms macroToBuf_constUdiv64_zero
#trjitt_verify_axioms guest_constUdiv64_zero
#trjitt_verify_axioms macroToBuf_constUdiv32_zero
#trjitt_verify_axioms guest_constUdiv32_zero
#trjitt_verify_axioms SpanStep.toSlot
#trjitt_verify_axioms chooseUdiv64Magic_ten
#trjitt_verify_axioms chooseUdiv32Magic_ten
#trjitt_verify_axioms macroToBuf_of_noClob
#trjitt_verify_axioms macroToBuf_of_clob0
#trjitt_verify_axioms macroToBuf_of_clob1
#trjitt_verify_axioms guest_fixed
#trjitt_verify_axioms guest_cond_of_eq
#trjitt_verify_axioms macroCuRefundVal_eq
#trjitt_verify_axioms cselTaken_eq
#trjitt_verify_axioms csetTaken_eq
#trjitt_verify_axioms macro_u128Add_clob
#trjitt_verify_axioms macro_u128Sub_clob

end Trjitt.Backend.X64OpSimMacro
