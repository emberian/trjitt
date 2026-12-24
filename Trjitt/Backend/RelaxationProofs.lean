import Trjitt.Backend.X64CodeSep
import Trjitt.Backend.X64Fixups
import Trjitt.Backend.TargetCfgSim
import Trjitt.Backend.CodeSep
import Trjitt.Emit.X64Stepper
import Trjitt.Emit.X64Step

/-! # Executing relocated branches from the x64 code buffer -/

namespace Trjitt.Backend.RelaxationProofs

open ZellicX86 Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.X64Step
open Trjitt.Tactics.FrameSpec Trjitt.Tactics.ZellicX86Sim
open TargetCfgSim X64Emit CodeSep

/-- A rel32 relocation to a PC uses the same byte offset as the PC map.
No branch can be truncated since both offsets fit in the signed range. -/
theorem jmp_pc {b cb : CodeBuf} {offs : Array UInt32} {tid pc : UInt32}
    (hw : CodeBufFixupsWf b) (hfinal : CodeBufFixupsWf cb)
    (he : CodeBufExtends (emitJmpRelaxFixup b pc) cb)
    (hfrom : b.bytes.size + 5 < 2^31)
    (hi : pc.toNat < offs.size) (hp : pc.toNat < cb.pcOffs.size)
    (hpc : offs[pc.toNat]! = cb.pcOffs[pc.toNat])
    (ht : cb.pcOffs[pc.toNat].toNat < 2^31)
    (prof : Profile) (s : State) (base : Addr)
    (hl : CodeBuf.LoadedX64 prof.feat s base (applyX64Rel32Fixups cb offs tid))
    (hr : s.cpu.rip = base.add b.bytes.size) (htf : s.cpu.rflags.tf = false)
    (hc : Addr.canonical prof.feat.la57 (base.add cb.pcOffs[pc.toNat].toNat) = true) :
    ExecSteps prof 1 s (fun t => StateAt s t (base.add cb.pcOffs[pc.toNat].toNat) s.cpu.gpr) := by
  have hs : (b.emitU8 0xE9).bytes.size = b.bytes.size + 1 := ByteArray.size_push
  have bytes := applyX64Rel32Fixups_bytesAt_opcode_plus_rel32
    (b₁ := b.emitU8 0xE9) (opcBytes := [0xE9]) (kind := fixupKindJmpRelax) hl hw rfl hs
    (CodeBuf.sliceAt_emitU8 b 0xE9) (by omega) he hfinal (by decide) hi
  rw [hpc, hs, ← hr] at bytes
  let d := rel32Disp (b.bytes.size + 5) cb.pcOffs[pc.toNat].toNat
  have target : s.cpu.rip.add 5 + d.toBitVec.signExtend 64 =
      base.add cb.pcOffs[pc.toNat].toNat := by
    rw [hr, addr_add_add]
    exact rel32_target_exact _ _ _ hfrom ht
  have step := step_jmpRel32 prof s d htf (by rw [target]; exact hc) bytes
  rwa [target] at step


theorem jcc_pc (cc : X64Cond) {b cb : CodeBuf} {offs : Array UInt32} {tid pc : UInt32}
    (hw : CodeBufFixupsWf b) (hfinal : CodeBufFixupsWf cb)
    (he : CodeBufExtends (emitJccRelaxFixup b cc pc) cb)
    (hfrom : b.bytes.size + 6 < 2^31)
    (hi : pc.toNat < offs.size) (hp : pc.toNat < cb.pcOffs.size)
    (hpc : offs[pc.toNat]! = cb.pcOffs[pc.toNat])
    (ht : cb.pcOffs[pc.toNat].toNat < 2^31)
    (prof : Profile) (s : State) (base : Addr)
    (hl : CodeBuf.LoadedX64 prof.feat s base (applyX64Rel32Fixups cb offs tid))
    (hr : s.cpu.rip = base.add b.bytes.size) (htf : s.cpu.rflags.tf = false)
    (hc : Addr.canonical prof.feat.la57 (base.add cb.pcOffs[pc.toNat].toNat) = true) :
    ExecSteps prof 1 s (fun t => StateAt s t
      (if { s.cpu.rflags with rf := false }.cond cc.code then base.add cb.pcOffs[pc.toNat].toNat
       else base.add (b.bytes.size + 6)) s.cpu.gpr) := by
  let op := byteToU8 (BitVec.ofNat 8 (0x80 + cc.code))
  let b₁ := (b.emitU8 0x0F).emitU8 op
  have hs : b₁.bytes.size = b.bytes.size + 2 := by
    change ((b.bytes.push 0x0F).push op).size = _
    rw [ByteArray.size_push, ByteArray.size_push]
  have bytes := applyX64Rel32Fixups_bytesAt_opcode_plus_rel32
    (b₁ := b₁) (opcBytes := [0x0F,op]) (kind := fixupKindJccRelax) hl hw rfl hs
    (CodeBuf.sliceAt_emitBytes b [0x0F,op]) (by omega) he hfinal (by decide) hi
  rw [hpc, hs, ← hr] at bytes
  let d := rel32Disp (b.bytes.size + 6) cb.pcOffs[pc.toNat].toNat
  have target : s.cpu.rip.add 6 + d.toBitVec.signExtend 64 =
      base.add cb.pcOffs[pc.toNat].toNat := by
    rw [hr, addr_add_add]
    exact rel32_target_exact _ _ _ hfrom ht
  have step := step_jccRel32 prof s cc d htf (fun _ => by rw [target]; exact hc) bytes
  simp only [target] at step
  rwa [hr, addr_add_add] at step

#trjitt_verify_axioms jmp_pc
#trjitt_verify_axioms jcc_pc

/-- The public map is indexed by guest PC, not by relocation number.
    Every entry denotes the same remapped offset used by the linker. -/
theorem finalize_pc {cb : CodeBuf} (wf : X64RelaxFixupsWf cb) (offs : Array UInt32)
    (tid : UInt32) (pc : Nat) (hp : pc < cb.pcOffs.size) :
    let pcs := (finalizeX64CodeBuf cb offs tid).2
    pcs.size = cb.pcOffs.size ∧ pcs[pc]!.toNat = x64RemapOff cb offs cb.pcOffs[pc].toNat ∧
    pcs[pc]!.toNat ≤ cb.pcOffs[pc].toNat := by
  dsimp only
  rw [finalizeX64CodeBuf_pcOffs_eq wf, getElem!_pos _ pc (by simpa using hp),
      Array.getElem_map]
  have lt : x64RemapOff cb offs cb.pcOffs[pc].toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (x64RemapOff_le_self _ _ _) cb.pcOffs[pc].toBitVec.isLt
  have eq : (x64RemapOff cb offs cb.pcOffs[pc].toNat).toUInt32.toNat =
      x64RemapOff cb offs cb.pcOffs[pc].toNat := Nat.mod_eq_of_lt lt
  rw [eq]
  exact ⟨Array.size_map, rfl, x64RemapOff_le_self _ _ _⟩

/-- The two branch forms both transfer control to the *published*
    offset, even if another instruction between source and target shrinks. -/
theorem relaxed_jmp_pc {cb : CodeBuf} {offs : Array UInt32} {tid pos pc : UInt32}
    {k : Nat} (wf : X64RelaxFixupsWf cb) (hk : k < cb.fixups.size)
    (hf : cb.fixups[k]! = (pos,pc,fixupKindJmpRelax))
    (hop : cb.bytes.get! (pos.toNat - 1) = 0xE9)
    (hi : pc.toNat < offs.size) (hp : pc.toNat < cb.pcOffs.size)
    (he : offs[pc.toNat]! = cb.pcOffs[pc.toNat])
    (hv : ValidX64TargetOff cb offs[pc.toNat]!.toNat)
    (size : cb.bytes.size < 2^31)
    (prof : Profile) (s : State) (base : Addr)
    (hl : CodeBuf.LoadedX64 prof.feat s base (finalizeX64CodeBuf cb offs tid).1)
    (hr : s.cpu.rip = base.add (x64RemapOff cb offs (pos.toNat - 1)))
    (htf : s.cpu.rflags.tf = false)
    (hc : Addr.canonical prof.feat.la57 (base.add (finalizeX64CodeBuf cb offs tid).2[pc.toNat]!.toNat) = true) :
    ExecSteps prof 1 s (fun t => StateAt s t
      (base.add (finalizeX64CodeBuf cb offs tid).2[pc.toNat]!.toNat) s.cpu.gpr) := by
  rw [(finalize_pc wf offs tid _ hp).2.1, ← he] at hc ⊢
  have hb := (wf.inBounds k hk).1
  rw [← getElem!_pos _ k hk, hf] at hb
  exact jmp_either_rel8_or_rel32_spec prof s base _ _ _ _ hl hr htf hc
    (Nat.lt_of_le_of_lt (x64RemapOff_le_self _ _ _) (Nat.lt_of_le_of_lt hb size))
    (Nat.lt_of_le_of_lt (x64RemapOff_le_self _ _ _) (Nat.lt_of_le_of_lt hv.1 size))
    (finalizeX64CodeBuf_relaxJmp_x64BytesAt wf hk hf hop hi hv)

theorem relaxed_jcc_pc (cc : X64Cond) {cb : CodeBuf} {offs : Array UInt32} {tid pos pc : UInt32}
    {k : Nat} (wf : X64RelaxFixupsWf cb) (hk : k < cb.fixups.size)
    (hf : cb.fixups[k]! = (pos,pc,fixupKindJccRelax))
    (hop : cb.bytes.get! (pos.toNat - 2) = 0x0F)
    (hcc : cb.bytes.get! (pos.toNat - 1) = byteToU8 (BitVec.ofNat 8 (0x80 + cc.code)))
    (hi : pc.toNat < offs.size) (hp : pc.toNat < cb.pcOffs.size)
    (he : offs[pc.toNat]! = cb.pcOffs[pc.toNat])
    (hv : ValidX64TargetOff cb offs[pc.toNat]!.toNat)
    (size : cb.bytes.size < 2^31)
    (prof : Profile) (s : State) (base : Addr)
    (hl : CodeBuf.LoadedX64 prof.feat s base (finalizeX64CodeBuf cb offs tid).1)
    (hr : s.cpu.rip = base.add (x64RemapOff cb offs (pos.toNat - 2)))
    (htf : s.cpu.rflags.tf = false)
    (hc : Addr.canonical prof.feat.la57 (base.add (finalizeX64CodeBuf cb offs tid).2[pc.toNat]!.toNat) = true) :
    ExecSteps prof 1 s (fun t => StateAt s t
      (if { s.cpu.rflags with rf := false }.cond cc.code then
        base.add (finalizeX64CodeBuf cb offs tid).2[pc.toNat]!.toNat
       else base.add (x64RemapOff cb offs (pos.toNat + 4))) s.cpu.gpr) := by
  rw [(finalize_pc wf offs tid _ hp).2.1, ← he] at hc ⊢
  have hb := (wf.inBounds k hk).1
  rw [← getElem!_pos _ k hk, hf] at hb
  exact jcc_either_rel8_or_rel32_spec prof s base _ cc _ _ _ hl hr htf (fun _ => hc)
    (Nat.lt_of_le_of_lt (x64RemapOff_le_self _ _ _) (Nat.lt_of_le_of_lt hb size))
    (Nat.lt_of_le_of_lt (x64RemapOff_le_self _ _ _) (Nat.lt_of_le_of_lt hv.1 size))
    (finalizeX64CodeBuf_relaxJcc_x64BytesAt wf hk hf hop hcc hi hv)

#trjitt_verify_axioms finalize_pc
#trjitt_verify_axioms relaxed_jmp_pc
#trjitt_verify_axioms relaxed_jcc_pc

/-- Forward and backward branches that both cross a shrink site.
    The third PC is the RET immediately after the conditional branch. -/
def twoBranches : ByteArray × Array UInt32 :=
  let pcs := #[0,5,11]
  let b : CodeBuf := { pcOffs := pcs }
  let b := emitJccRelaxFixup (emitJmpRelaxFixup b 2) .ne 0
  finalizeX64CodeBuf (b.emitU8 0xc3) pcs 0

theorem twoBranches_layout :
    twoBranches.2 = #[0,2,4] ∧ twoBranches.1.data = #[0xeb,2,0x75,0xfc,0xc3] := by
  decide +kernel

theorem twoBranches_slices :
    CodeBuf.SliceAt twoBranches.1 0 ((jmpRel8 2).map byteToU8) ∧
    CodeBuf.SliceAt twoBranches.1 2 ((jccRel8 .ne (-4)).map byteToU8) := by
  constructor <;> constructor
  all_goals try decide +kernel
  all_goals
    intro i hi
    change i < 2 at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl <;> decide +kernel

theorem twoBranches_exec (prof : Profile) (s : State) (base : Addr)
    (hl : CodeBuf.LoadedX64 prof.feat s base twoBranches.1) (htf : s.cpu.rflags.tf = false)
    (hc : Addr.canonical prof.feat.la57 base = true)
    (he : Addr.canonical prof.feat.la57 (base.add 4) = true) :
    (s.cpu.rip = base.add 0 →
      ExecSteps prof 1 s (fun t => StateAt s t (base.add 4) s.cpu.gpr)) ∧
    (s.cpu.rip = base.add 2 →
      ExecSteps prof 1 s (fun t => StateAt s t
        (if { s.cpu.rflags with rf := false }.cond X64Cond.ne.code then base else base.add 4)
        s.cpu.gpr)) := by
  constructor
  · intro hr
    have h := X64CodeBuf.bytesAt_of_sliceAt_x64 hl twoBranches_slices.1
    rw [← hr] at h
    have tgt : s.cpu.rip.add 2 + (2 : Int8).toBitVec.signExtend 64 = base.add 4 := by
      rw [hr, addr_add_add]
      unfold Addr.add
      rw [BitVec.add_assoc]
      rfl
    have step := step_jmpRel8 prof s 2 htf (by rw [tgt]; exact he) h
    rwa [tgt] at step
  · intro hr
    have h := X64CodeBuf.bytesAt_of_sliceAt_x64 hl twoBranches_slices.2
    rw [← hr] at h
    have tgt : s.cpu.rip.add 2 + (-4 : Int8).toBitVec.signExtend 64 = base := by
      rw [hr, addr_add_add]
      unfold Addr.add
      rw [BitVec.add_assoc, show BitVec.ofNat 64 (2+2) + (-4 : Int8).toBitVec.signExtend 64 =
        0#64 by decide, BitVec.add_zero]
    have step := step_jccRel8 prof s .ne (-4) htf (fun _ => by rw [tgt]; exact hc) h
    simp only [tgt] at step
    rwa [hr, addr_add_add] at step

#trjitt_verify_axioms twoBranches_layout
#trjitt_verify_axioms twoBranches_slices
#trjitt_verify_axioms twoBranches_exec

end Trjitt.Backend.RelaxationProofs
